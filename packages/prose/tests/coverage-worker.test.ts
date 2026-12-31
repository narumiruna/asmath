import assert from "node:assert/strict"
import { readFile } from "node:fs/promises"
import { join } from "node:path"
import test from "node:test"
import { LeanClient } from "../src/lean.ts"
import type { Observation } from "../src/reading-uses.ts"
import { coverageFixture, coverageLedger } from "./coverage-fixture.ts"

function verifySites(coverage: Observation, file: keyof typeof coverageLedger) {
  assert.equal(coverage.unattributed, 0)
  assert.deepEqual(
    coverage.sites.map(({ application, ...site }) => ({
      ...site,
      supported: application !== undefined,
    })),
    coverageLedger[file],
  )
  for (const { application, ...site } of coverage.sites) {
    if (!application) continue
    const { owner, role, range, target } = application
    assert.deepEqual({ owner, role, range, target }, site)
  }
}

const supported = { skip: process.platform === "win32" }

test(
  "observe direct imported uses only on request, independently of production readings",
  supported,
  async (t) => {
    const { root, env, path, code, extraPath, extraCode, alpha, beta } = await coverageFixture(t)
    const previous = process.env
    process.env = env
    const client = new LeanClient(root, true)
    t.after(() => {
      client.close()
      process.env = previous
    })

    async function check(
      file: string,
      source: string,
      version: number,
      targets: string[] = [],
      reviewed?: string[],
    ) {
      const diagnostics = await client.check(file, source, version, targets, reviewed)
      assert.deepEqual(
        diagnostics.filter((d) => d.severity === 1),
        [],
      )
      return client.readings(version)
    }

    const normal = await check(path, code, 1, ["Alpha.Good"])
    assert.ok(normal)
    assert.equal(normal.coverage, undefined)
    assert.deepEqual(
      normal.imports?.map((d) => d.name),
      ["Alpha.Good"],
    )
    assert.deepEqual(
      normal.applications.flatMap(({ target }) => (typeof target === "string" ? [target] : [])),
      Array(8).fill("Alpha.Good"),
    )

    const observed = await check(path, code, 2, ["Alpha.Good"], ["Alpha.Above"])
    assert.equal(client.readings(1), undefined)
    assert.ok(observed?.coverage)
    const { coverage, ...production } = observed
    assert.deepEqual(production, normal)
    verifySites(coverage, "Example.lean")
    assert.ok(coverage.toolchain)
    assert.equal(coverage.toolchain, normal.imports?.[0].toolchain)
    assert.deepEqual(coverage.targets.map((d) => [d.name, d.module, d.package]).sort(), [
      ["Alpha.Above", "Alpha.Basic", "alpha"],
      ["Alpha.AtMost", "Alpha.Basic", "alpha"],
      ["Alpha.Defaulted", "Alpha.Basic", "alpha"],
      ["Alpha.Good", "Alpha.Basic", "alpha"],
      ["Alpha.Twice", "Alpha.Basic", "alpha"],
      ["Beta.Good", "Beta.Basic", "beta"],
    ])
    for (const target of coverage.targets) {
      assert.equal(!!target.signature, target.name === "Alpha.Above")
      assert.equal(!!target.definition, target.name === "Alpha.Above")
    }
    const partial = coverage.sites.find((s) => s.owner.line === 29)
    assert.deepEqual(partial?.application?.missing, { name: "x", domain: "Nat" })
    await assert.rejects(check(path, code, 2, [], []), /Stale Lean document version/)

    // Even when the new URI reuses a version, the old observation must disappear immediately.
    const reopened = check(extraPath, extraCode, 2)
    assert.equal(client.readings(2), undefined)
    assert.equal(await reopened, undefined)

    // Only the explicit empty coverage request triggers discovery in this file.
    const unlisted = await check(extraPath, extraCode, 3, [], [])
    assert.ok(unlisted?.coverage)
    assert.deepEqual(unlisted.imports, [])
    assert.deepEqual(unlisted.applications, [])
    verifySites(unlisted.coverage, "Unlisted.lean")
    assert.deepEqual(
      unlisted.coverage.targets.map((d) => d.name),
      ["Beta.Good"],
    )
    assert.deepEqual(unlisted.coverage.sites[0].application?.binders, ["h", "g"])

    const bridge = join(root, "Bridge.lean")
    const source = await readFile(bridge, "utf8")
    const empty = await check(bridge, source, 4, [], [])
    assert.equal(client.readings(3), undefined)
    assert.ok(empty?.coverage)
    assert.deepEqual(empty.coverage.artifacts.slice().sort(), [
      join(alpha.dir, ".lake/build/lib/lean/Alpha/Basic.olean"),
      join(beta.dir, ".lake/build/lib/lean/Beta/Basic.olean"),
    ])
    assert(coverage.artifacts.includes(join(root, ".lake/build/lib/lean/Bridge.olean")))
    assert.deepEqual(empty.coverage, {
      artifacts: empty.coverage.artifacts,
      toolchain: coverage.toolchain,
      sites: coverageLedger["Bridge.lean"],
      targets: [],
      unattributed: 0,
    })
    // Maintenance can inspect an unused target, but observation only resolves encountered heads.
    const lookup = await check(bridge, source, 5, ["Alpha.Twice"], ["Beta.Good"])
    assert.deepEqual(
      lookup?.imports?.map((d) => d.name),
      ["Alpha.Twice"],
    )
    assert.deepEqual(lookup?.coverage, empty?.coverage)
  },
)

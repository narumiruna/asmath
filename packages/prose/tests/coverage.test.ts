import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import {
  mkdir,
  mkdtemp,
  readdir,
  readFile,
  realpath,
  rename,
  rm,
  writeFile,
} from "node:fs/promises"
import { tmpdir } from "node:os"
import { delimiter, dirname, join } from "node:path"
import test, { type TestContext } from "node:test"
import { coverage, coverageText } from "@narumitw/prose/coverage"
import { report } from "../src/coverage-report.ts"
import { scanCoverage } from "../src/coverage-run.ts"
import { classifySites, provenance, type Site } from "../src/coverage-sites.ts"
import { LeanClient } from "../src/lean.ts"
import { decodeLexicon, type Lexicon } from "../src/lexicon-data.ts"
import { parseSource } from "../src/source.ts"
import { inspect } from "../tools/lexicon.ts"
import { coverageEnv, coverageFixture, coverageLedger } from "./coverage-fixture.ts"
import { commitFixture } from "./lexicon-fixture.ts"

const supported = { skip: process.platform === "win32" }

async function project(t: TestContext) {
  const fixture = await coverageFixture(t)
  const previous = process.env
  process.env = await coverageEnv(fixture.root, fixture.env)
  t.after(() => {
    process.env = previous
  })
  return fixture
}

async function review(root: string, pkg: string, module: string, words: Record<string, string>) {
  const requests = Object.keys(words)
    .sort()
    .map((name) => ({ name, module }))
  const baseline = await inspect(root, pkg, requests)
  const declarations = baseline.declarations.map((d) => ({ ...d, reading: words[d.name] }))
  return decodeLexicon(JSON.stringify([{ ...baseline, declarations }]))[0]
}

const alpha = {
  "Alpha.Above": "$`x` is strictly greater than $`lo`.",
  "Alpha.AtMost": "$`a` is at most $`b`.",
  "Alpha.Good": "$`n` is positive.",
  "Alpha.Twice": "twice $`k`",
}

test(
  "a new reading affects exactly the predicted positions, not every mention",
  supported,
  async (t) => {
    const { root, path } = await project(t)
    const pkg = await review(root, "alpha", "Alpha.Basic", alpha)
    const checks = t.mock.method(LeanClient.prototype, "check")
    const proofs = t.mock.method(LeanClient.prototype, "goals")
    const prior = { ...pkg, declarations: pkg.declarations.slice(1) }
    const before = await scanCoverage(root, () => [prior])
    assert.equal(checks.mock.callCount(), 3)
    assert.equal(proofs.mock.callCount(), 0)
    assert.deepEqual(before.errors, [])
    assert.equal(before.complete, true)
    assert.equal(before.unattributed, 0)
    assert.deepEqual(before.totals, {
      observed: 21,
      rendered: 11,
      missing: 7,
      incompatible: 0,
      unsupported: 3,
      unverified: 0,
    })
    assert.deepEqual(
      before.files.map((f) => [f.path, f.observed]),
      Object.entries(coverageLedger).map(([file, sites]) => [file, sites.length]),
    )
    assert.deepEqual(
      before.candidates.map((c) => [c.target, c.statements, c.files, c.sites]),
      [["Alpha.Above", 3, 1, 3]],
    )
    assert.deepEqual(
      before.onboarding.map((c) => [c.target, c.statements, c.files, c.sites]),
      [["Beta.Good", 3, 2, 4]],
    )
    assert.match(
      coverageText(before),
      /Alpha\.Above: 3 statements, 1 file, 3 sites — Example\.lean:28/,
    )
    assert.doesNotMatch(
      JSON.stringify(before),
      /\.olean|\/tmp\/|\.lake\/|Expr\.|strictly greater|theorem|:=/,
    )

    const after = await scanCoverage(root, () => [pkg])
    assert.equal(checks.mock.callCount(), 6)
    assert.deepEqual(after.files, before.files)
    assert.equal(after.totals.rendered, 14)
    assert.deepEqual(after.candidates, [])
    assert.deepEqual(after.onboarding, before.onboarding)
    assert.deepEqual(
      after.sites
        .map((s, i) => {
          const old = before.sites[i]
          if (s.target === "Alpha.Above") {
            assert.equal(old.status, "missing")
            assert.deepEqual(s, { ...old, status: "rendered", reason: "paragraph", entry: true })
            return s.range.start.line
          }
          assert.deepEqual(s, old)
          return null
        })
        .filter((x) => x !== null),
      [27, 28, 29],
    )
    const edited = structuredClone(pkg)
    edited.declarations[0].reading = "$`lo` is strictly less than $`x`."
    const sample = await scanCoverage(path, () => [edited])
    assert.notEqual(sample.lexicon, after.lexicon)
    assert.deepEqual(
      sample.sites,
      after.sites.filter((s) => s.path === "Example.lean"),
    )
    assert.equal(
      execFileSync("git", ["--no-optional-locks", "status", "--porcelain"], {
        cwd: root,
        encoding: "utf8",
      }),
      "",
    )
  },
)

test(
  "provenance, compatibility, argument and final statement decisions stay separate",
  supported,
  async (t) => {
    const { root, path, alpha: first, beta: second } = await project(t)
    const a = await review(root, "alpha", "Alpha.Basic", alpha)
    const b = await review(root, "beta", "Beta.Basic", { "Beta.Good": "$`n` equals zero." })
    const code = `import Bridge
/-- Prose: $\`x\` is small. -/
def Small (x : Nat) : Prop := x ≤ 9
#check Alpha.Good 1
#check Beta.Good 0
#check Alpha.AtMost 1 2
#check Alpha.Defaulted 0
theorem large (n : Nat) (h : Small n) (g : Alpha.Good n) : Alpha.Good n := g
def skipped (n : Nat) (h : Alpha.Good n) : Nat := let m := n; m
theorem pair (n : Nat) (h : Alpha.Good (n := n)) (z : Beta.Good n) : n = n := rfl
`
    const entries = parseSource(code)
    const client = new LeanClient(root, true)
    t.after(() => client.close())
    const names = [a, b].flatMap((p) => p.declarations.map((d) => d.name))
    assert.deepEqual(
      (await client.check(path, code, 1, names, names)).filter((d) => d.severity === 1),
      [],
    )
    const snapshot = client.readings(1)
    assert.ok(snapshot?.coverage)
    async function classify(index: Lexicon, facts = snapshot) {
      assert.ok(facts)
      return classifySites(
        root,
        "Example.lean",
        code,
        entries,
        index,
        index,
        facts,
        provenance(root, [root, first.dir, second.dir]),
        client,
        1,
      )
    }
    const current = await classify([a, b])
    assert.deepEqual(
      current.map((s) => s.reason),
      [
        "paragraph",
        "paragraph",
        "paragraph",
        "declaration",
        "paragraph",
        "paragraph",
        "statement",
        "paragraph",
        "paragraph",
      ],
    )
    for (const [field, value] of [
      ["source", "https://github.com/example/fork"],
      ["revision", "f".repeat(40)],
      ["toolchain", "4.0.0"],
    ] as const) {
      const rows = await classify([{ ...a, [field]: value }, b])
      assert.equal(rows[0].status, "incompatible")
      assert.deepEqual(rows[0].mismatch, { field, expected: value, actual: a[field] })
      assert.deepEqual(rows[1], current[1])
      assert(!rows.some((s) => s.status === "missing"))
    }
    for (const [field, value] of [
      ["definition", "0".repeat(64)],
      ["signature", "1".repeat(64)],
      ["module", "Alpha.Moved"],
    ] as const) {
      const altered = structuredClone(a)
      altered.declarations[2][field] = value
      const rows = await classify([altered, b])
      assert.equal(rows[0].reason, field)
      assert.equal(rows[0].status, "incompatible")
      assert.deepEqual(rows.slice(1, 3), current.slice(1, 3))
    }
    // A checked named premise without an entry must neither suppress another
    // candidate nor contribute a real reading. Both hypotheses share one owner.
    const trial = await classify([])
    assert.deepEqual(
      trial.map((s) => s.status),
      [
        "missing",
        "missing",
        "missing",
        "unsupported",
        "missing",
        "missing",
        "unsupported",
        "missing",
        "missing",
      ],
    )
    assert.deepEqual(trial.at(-1)?.owner, trial.at(-2)?.owner)
    const observation = snapshot.coverage
    const good = observation.targets.find((x) => x.name === "Alpha.Good")
    assert.ok(good)
    for (const targets of [
      [...observation.targets, good],
      observation.targets.map((x) =>
        x === good ? { ...x, artifact: "/not-the-loaded-module.olean" } : x,
      ),
    ]) {
      const rows = await classify([a, b], { ...snapshot, coverage: { ...observation, targets } })
      assert.equal(rows[0].status, "unverified")
      assert.deepEqual(rows[1], current[1])
    }
    // Make an emitted phrase provisional: the last premise cannot be typeset.
    const bad = structuredClone(snapshot)
    const premise = bad.applications.find(
      (app) => app.role === "hypothesis" && app.target === "Alpha.Good",
    )
    assert.ok(premise)
    premise.dependencies.push({ key: "absent" })
    const fallback = await classify([a, b], bad)
    assert.deepEqual(
      fallback.slice(4, 6).map((s) => s.reason),
      ["statement", "statement"],
    )
    assert.equal(client.hadQueryFailure, false)
  },
)

test(
  "a refused setup never checks that source; other files still contribute to a partial report",
  supported,
  async (t) => {
    const { root, path } = await project(t)
    const bin = join(root, ".lake/bin/lake")
    const stub = await readFile(bin, "utf8")
    await writeFile(
      bin,
      stub.replace(
        "printf",
        `case "$4" in
  */Example.lean) echo '{"name":"bad","options":{},"plugins":["unexpected"],"dynlibs":[]}'; exit 0;;
esac
printf`,
      ),
    )
    const checks = t.mock.method(LeanClient.prototype, "check")
    const result = await coverage(root)
    assert.equal(result.complete, false)
    assert.deepEqual(result.errors, [{ path: "Example.lean", reason: "setup-rejected" }])
    assert.deepEqual(
      result.sites.map((s) => s.path),
      ["Unlisted.lean", "Unlisted.lean"],
    )
    assert.doesNotMatch(coverageText(result), /%/)
    assert.equal(checks.mock.callCount(), 2)
    assert.ok(checks.mock.calls.every((c) => c.arguments[0] !== path))
    await writeFile(bin, stub)
    // Lake may otherwise change the remote or check out a different commit
    // during setup-file, even with --no-build.
    const lock = join(root, "lake-manifest.json")
    const initial = await readFile(lock, "utf8")
    const manifest = JSON.parse(initial)
    const dep = manifest.packages[0]
    await writeFile(bin, "#!/bin/sh\ntouch setup-started\nexit 1\n")
    for (const field of ["rev", "url"]) {
      await writeFile(
        lock,
        JSON.stringify({ ...manifest, packages: [{ ...dep, [field]: "wrong" }] }),
      )
      assert.equal((await coverage(path)).errors[0].reason, "setup-rejected")
      await assert.rejects(readFile(join(root, "setup-started")), /ENOENT/)
    }
    for (const local of [
      { dir: "../elsewhere" },
      { dir: join(root, ".lake/packages/alpha") },
      { dir: ".lake/packages/alpha", copy: true },
    ]) {
      await writeFile(
        lock,
        JSON.stringify({ ...manifest, packages: [{ name: "local", type: "path", ...local }] }),
      )
      assert.equal((await coverage(path)).errors[0].reason, "setup-rejected")
      await assert.rejects(readFile(join(root, "setup-started")), /ENOENT/)
    }
    await writeFile(lock, initial)
    process.env.LEAN_WORKER_PATH = "override"
    assert.equal((await coverage(path)).errors[0].reason, "worker-unavailable")
    assert.equal(checks.mock.callCount(), 2)
  },
)

test(
  "failed queries, missing snapshots and drift must not count as successful collection",
  supported,
  async (t) => {
    const { root, path, code } = await project(t)
    const hover = LeanClient.prototype.hover
    const slow = t.mock.method(
      LeanClient.prototype,
      "hover",
      function (this: LeanClient, ...args: Parameters<typeof hover>) {
        t.mock.timers.enable({ apis: ["setTimeout"] })
        const pending = hover.apply(this, args)
        t.mock.timers.tick(60_000)
        t.mock.timers.reset()
        return pending
      },
      { times: 1 },
    )
    const result = await coverage(path)
    assert.equal(result.complete, false)
    assert.deepEqual(result.sites, [])
    assert.equal(result.errors[0].reason, "query-failed")
    slow.mock.restore()
    const unavailable = t.mock.method(LeanClient.prototype, "readings", () => undefined)
    assert.equal((await coverage(path)).errors[0].reason, "worker-snapshot-unavailable")
    unavailable.mock.restore()
    let calls = 0
    const pkg = await review(root, "alpha", "Alpha.Basic", alpha)
    await assert.rejects(
      scanCoverage(path, () => [calls++ ? { ...pkg, revision: "a".repeat(40) } : pkg]),
      /inputs changed/,
    )
    const check = LeanClient.prototype.check
    t.mock.method(
      LeanClient.prototype,
      "check",
      async function (this: LeanClient, ...args: Parameters<typeof check>) {
        await writeFile(path, `${code}\n-- drift`)
        return check.apply(this, args)
      },
    )
    await assert.rejects(coverage(path), /inputs changed/)
  },
)

test(
  "reject a build replaced after its first load but before classification",
  supported,
  async (t) => {
    const { alpha: pkg, root, path, extraPath, env } = await project(t)
    const index = await review(root, "alpha", "Alpha.Basic", alpha)
    const source = join(pkg.dir, "Alpha/Basic.lean")
    const artifact = join(pkg.dir, ".lake/build/lib/lean/Alpha/Basic.olean")
    const replacement = join(pkg.dir, ".lake/build/next.olean")
    const original = await readFile(source, "utf8")
    await writeFile(source, original.replace("0 < n", "n = 0"))
    execFileSync(
      "lean",
      ["--setup", ".lake/build/Alpha.Basic.setup.json", "-o", replacement, "Alpha/Basic.lean"],
      { cwd: pkg.dir, env },
    )
    await writeFile(source, original)
    await writeFile(extraPath, "import Alpha.Basic\n#check Alpha.Good 0\n")

    const check = LeanClient.prototype.check
    let replaced = false
    t.mock.method(
      LeanClient.prototype,
      "check",
      async function (this: LeanClient, ...args: Parameters<typeof check>) {
        const result = await check.apply(this, args)
        if (args[0] === path) {
          await rename(replacement, artifact)
          replaced = true
        }
        return result
      },
    )
    await assert.rejects(
      scanCoverage(root, () => [index]),
      /inputs changed/,
    )
    assert(replaced)
  },
)

async function rejectReexportChange(
  t: TestContext,
  root: string,
  path: string,
  replacement: string,
  artifact: string,
) {
  const check = LeanClient.prototype.check
  const origins: string[] = []
  t.mock.method(
    LeanClient.prototype,
    "check",
    async function (this: LeanClient, ...args: Parameters<typeof check>) {
      const result = await check.apply(this, args)
      for (const site of this.readings(1)?.coverage?.sites ?? []) origins.push(site.target)
      if (args[0] === path) await rename(replacement, artifact)
      return result
    },
  )
  await assert.rejects(coverage(root), /inputs changed/)
  // The first consumer's loaded build already changed. Do not start the next one.
  assert.deepEqual(origins, ["Alpha.Good"])
}

async function bridgeBuilds(t: TestContext) {
  const { root, path, extraPath, env } = await project(t)
  const bridge = join(root, "Bridge.lean")
  const artifact = join(root, ".lake/build/lib/lean/Bridge.olean")
  const replacement = join(root, ".lake/build/next/Bridge.olean")
  await mkdir(dirname(replacement))
  const original = await readFile(bridge, "utf8")
  await writeFile(bridge, original.replace("export Alpha", "export Beta"))
  execFileSync(
    "lean",
    ["--setup", ".lake/build/Bridge.setup.json", "-o", replacement, "Bridge.lean"],
    { cwd: root, env },
  )
  await writeFile(bridge, original)
  for (const file of [path, extraPath])
    await writeFile(file, "import Bridge\n#check Bridge.Good 7\n")
  return { root, path, extraPath, artifact, replacement }
}

test(
  "reject a rebuilt re-export even if both defining modules are unchanged",
  supported,
  async (t) => {
    const { root, path, replacement, artifact } = await bridgeBuilds(t)
    await rejectReexportChange(t, root, path, replacement, artifact)
  },
)

test("reject a swapped build directory restored before classification", supported, async (t) => {
  const { root, extraPath, artifact, replacement } = await bridgeBuilds(t)
  const lib = dirname(artifact)
  const saved = join(root, ".lake/build/saved")
  const next = dirname(replacement)
  const check = LeanClient.prototype.check
  const origins: string[] = []
  t.mock.method(
    LeanClient.prototype,
    "check",
    async function (this: LeanClient, ...args: Parameters<typeof check>) {
      if (args[0] === extraPath) {
        await rename(lib, saved)
        await rename(next, lib)
      }
      try {
        const result = await check.apply(this, args)
        for (const site of this.readings(1)?.coverage?.sites ?? []) origins.push(site.target)
        return result
      } finally {
        // Restore every original file before coverage can stat any of them.
        if (args[0] === extraPath) {
          await rename(lib, next)
          await rename(saved, lib)
        }
      }
    },
  )
  await assert.rejects(coverage(root), /inputs changed/)
  assert.deepEqual(origins, ["Alpha.Good", "Beta.Good"])
})

test(
  "a local Lake path dependency cannot change the meaning of a re-export",
  supported,
  async (t) => {
    const { root, env, path, extraPath } = await project(t)
    const dir = join(root, "vendor/relay")
    const lib = join(dir, ".lake/build/lib/lean")
    await mkdir(lib, { recursive: true })
    await writeFile(join(dir, "lakefile.toml"), 'name = "relay"\n[[lean_lib]]\nname = "Relay"\n')
    const lock = join(root, "lake-manifest.json")
    const originalLock = await readFile(lock, "utf8")
    const manifest = JSON.parse(originalLock)
    manifest.packages.push({
      name: "relay",
      type: "path",
      dir: "vendor/relay",
      copy: false,
      inherited: false,
      configFile: "lakefile.toml",
    })
    await writeFile(
      join(root, "lakefile.toml"),
      '\n[[require]]\nname = "relay"\npath = "vendor/relay"\n',
      { flag: "a" },
    )
    const setup = JSON.parse(await readFile(join(root, ".lake/build/Bridge.setup.json"), "utf8"))
    await writeFile(
      join(dir, "setup.json"),
      JSON.stringify({ ...setup, name: "Relay", package: "relay" }),
    )
    const artifact = join(lib, "Relay.olean")
    const replacement = join(dir, "replacement.olean")
    const original = `import Alpha.Basic
import Beta.Basic
namespace Relay
export Alpha (Good)
def Local (n : Nat) : Prop := n = 0
end Relay
`
    const source = join(dir, "Relay.lean")
    for (const output of [replacement, artifact]) {
      await writeFile(
        source,
        output === artifact ? original : original.replace("export Alpha", "export Beta"),
      )
      execFileSync("lean", ["--setup", "setup.json", "-o", output, "Relay.lean"], { cwd: dir, env })
    }
    process.env.LEAN_PATH += delimiter + lib
    await writeFile(path, "import Relay\n#check Relay.Local 0\n#check Relay.Good 7\n")
    // A build on LEAN_PATH is not necessarily part of the prepared project.
    const untracked = await coverage(path)
    assert.equal(untracked.complete, false)
    assert.deepEqual(untracked.errors, [{ path: "Example.lean", reason: "untracked-build" }])
    assert.deepEqual(untracked.sites, [])
    assert(!JSON.stringify(untracked).includes(root))
    await writeFile(lock, JSON.stringify(manifest))
    const stable = await coverage(path)
    assert.equal(stable.complete, true)
    assert.deepEqual(
      stable.sites.map((s) => [s.target, s.status]),
      [
        ["Relay.Local", "unverified"],
        ["Alpha.Good", "missing"],
      ],
    )
    for (const file of [path, extraPath])
      await writeFile(file, "import Relay\n#check Relay.Good 7\n")
    await rejectReexportChange(t, root, path, replacement, artifact)
  },
)

test(
  "reject a temporarily replaced source during setup before Lean checks it",
  supported,
  async (t) => {
    const { root, path, code } = await project(t)
    const bin = join(root, ".lake/bin/lake")
    const setup = await readFile(bin, "utf8")
    await writeFile(
      bin,
      setup.replace(
        "printf",
        `cp "$4" "$4.saved"
printf '#check Nat\\n' > "$4"
head -n 1 "$4" > setup-header
mv "$4.saved" "$4"
printf`,
      ),
    )
    const checks = t.mock.method(LeanClient.prototype, "check")
    await assert.rejects(coverage(path), /inputs changed/)
    assert.equal(await readFile(join(root, "setup-header"), "utf8"), "#check Nat\n")
    assert.equal(await readFile(path, "utf8"), code)
    assert.equal(checks.mock.callCount(), 0)
  },
)

test("reject a transient Lake configuration change between files", supported, async (t) => {
  const root = await realpath(await mkdtemp(join(tmpdir(), "prose-options-")))
  t.after(() => rm(root, { recursive: true, force: true }))
  const config = join(root, "lakefile.toml")
  const options =
    'name = "demo"\n[[lean_lib]]\nname = "Demo"\n[lean_lib.leanOptions]\nautoImplicit = false\n'
  await writeFile(config, options)
  await writeFile(join(root, ".gitignore"), "/.lake/\n")
  await writeFile(
    join(root, "lake-manifest.json"),
    '{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"demo","lakeDir":".lake","fixedToolchain":false}',
  )
  await mkdir(join(root, "Demo"))
  await writeFile(join(root, "Demo/A.lean"), "#check Nat\n")
  await writeFile(join(root, "Demo/B.lean"), "theorem automatic (x : α) : x = x := rfl\n")
  commitFixture(root, ["Demo", "lake-manifest.json"], "https://github.com/example/demo")
  const check = LeanClient.prototype.check
  const checks = t.mock.method(
    LeanClient.prototype,
    "check",
    async function (this: LeanClient, ...args: Parameters<typeof check>) {
      if (args[0].endsWith("/B.lean")) await writeFile(config, options)
      const result = await check.apply(this, args)
      if (args[0].endsWith("/A.lean")) await writeFile(config, options.replace("false", "true"))
      return result
    },
  )
  await assert.rejects(coverage(root), /inputs changed/)
  assert.equal(checks.mock.callCount(), 1)
})

test(
  "restoring a rejected import during statement inspection invalidates the run",
  supported,
  async (t) => {
    const { root, path, beta } = await project(t)
    const a = await review(root, "alpha", "Alpha.Basic", alpha)
    const b = await review(root, "beta", "Beta.Basic", { "Beta.Good": "$`n` equals zero." })
    const source = join(beta.dir, "Beta/Basic.lean")
    const committed = await readFile(source)
    await writeFile(source, "-- uncommitted dependency edit")
    const hover = LeanClient.prototype.hover
    t.mock.method(
      LeanClient.prototype,
      "hover",
      async function (this: LeanClient, ...args: Parameters<typeof hover>) {
        await writeFile(source, committed)
        return hover.apply(this, args)
      },
      { times: 1 },
    )
    await assert.rejects(
      scanCoverage(path, () => [a, b]),
      /inputs changed/,
    )
    assert.deepEqual(await readFile(source), committed)
  },
)

test("a LAKE override cannot bypass the checked server options", supported, async (t) => {
  const { root, path } = await project(t)
  const bin = join(root, ".lake/bin/lake")
  // Only the saved-file lookup may run. The worker must receive its result.
  const setup = (await readFile(bin, "utf8"))
    .replace('"options":{}', '"options":{"autoImplicit":false}')
    .replace("setup-file) ", "setup-file) exit 1; ")
  process.env.TMPDIR = join(root, ".lake/bin")
  await writeFile(bin, setup)
  await writeFile(
    path,
    "import Bridge\ntheorem automatic (x : α) : x = x := rfl\n#check Beta.Good 0\n",
  )
  process.env.LAKE = join(root, "no-lake")
  const checks = t.mock.method(LeanClient.prototype, "check")
  const rejected = await coverage(path)
  assert.deepEqual(rejected.errors, [{ path: "Example.lean", reason: "setup-rejected" }])
  assert.equal(checks.mock.callCount(), 0)
  delete process.env.LAKE
  const configured = await coverage(path)
  assert.deepEqual(configured.errors, [{ path: "Example.lean", reason: "lean-error:L2" }])
  assert.deepEqual(configured.sites, [])
  assert.equal(checks.mock.callCount(), 1)
  assert.deepEqual(await readdir(process.env.TMPDIR), ["lake"])
})

test(
  "restoring unverified module evidence between consumers invalidates the run",
  supported,
  async (t) => {
    const { root, beta, extraPath } = await project(t)
    const source = join(beta.dir, "Beta/Basic.lean")
    const committed = await readFile(source)
    await writeFile(source, "-- uncommitted dependency edit")
    const check = LeanClient.prototype.check
    t.mock.method(
      LeanClient.prototype,
      "check",
      async function (this: LeanClient, ...args: Parameters<typeof check>) {
        if (args[0] === extraPath) await writeFile(source, committed)
        return check.apply(this, args)
      },
    )
    await assert.rejects(coverage(root), /inputs changed/)
    assert.deepEqual(await readFile(source), committed)
  },
)

test(
  "local named premises support trials without adding production readings",
  supported,
  async (t) => {
    const { root, extraPath } = await project(t)
    const code = `import Beta.Basic
def LocalZero (n : Nat) : Prop := n = 0
theorem keep (n : Nat) (h : LocalZero (n := n)) : Beta.Good n := h
`
    await writeFile(extraPath, code)
    const observed = t.mock.method(LeanClient.prototype, "readings")
    const pending = await coverage(extraPath)
    const facts = observed.mock.calls[0].result
    assert.deepEqual(facts?.applications, [])
    assert.deepEqual(facts?.declarations, [])
    assert.equal(facts?.coverage?.support?.applications.length, 1)
    observed.mock.restore()
    const b = await review(root, "beta", "Beta.Basic", { "Beta.Good": "$`n` equals zero." })
    const applied = await scanCoverage(extraPath, () => [b])
    assert.deepEqual(
      applied.sites.map((s) => s.status),
      ["rendered"],
    )
    assert.deepEqual(
      pending.sites.map((s) => s.status),
      ["missing"],
    )
    assert.deepEqual(
      pending.onboarding.map((s) => s.target),
      ["Beta.Good"],
    )
  },
)

test(
  "ineligible binders preserve imported sites, but cannot authorize a reading",
  supported,
  async (t) => {
    const { root, path } = await project(t)
    const code = `import Alpha.Basic
theorem anonymousBinder (n : Nat) (_ : Alpha.Good n) : True := trivial
theorem repeated (n : Nat) (n : Nat) : Alpha.Good 7 := Nat.zero_lt_succ 6
theorem automatic (h : Alpha.Good 7 := Nat.zero_lt_succ 6) : True := trivial
`
    await writeFile(path, code)
    const a = await review(root, "alpha", "Alpha.Basic", alpha)
    for (const result of [await coverage(path), await scanCoverage(path, () => [a])]) {
      assert.deepEqual(result.errors, [])
      assert.deepEqual(
        result.sites.map((s) => [s.owner.line, s.role, s.target, s.status]),
        [
          [1, "hypothesis", "Alpha.Good", "unsupported"],
          [2, "conclusion", "Alpha.Good", "unsupported"],
          [3, "hypothesis", "Alpha.Good", "unsupported"],
        ],
      )
      assert.deepEqual(result.onboarding, [])
      assert.equal(result.unattributed, 0)
    }
  },
)

test("rank by statements before files, sites and exact identity; never pool the onboarding queue", () => {
  const sites: Site[] = []
  function add(target: string, file: number, line: number, role: Site["role"] = "conclusion") {
    const start = { line, character: sites.length + 1 }
    sites.push({
      path: `${file}.lean`,
      owner: { line, character: 0 },
      role,
      range: { start, end: { ...start, character: start.character + 1 } },
      target,
      package: "alpha",
      module: "Alpha.Basic",
      parameters: ["n"],
      entry: false,
      status: "missing",
      reason: "no-entry",
    })
  }
  for (const line of [1, 2]) {
    add("Frequent", 1, line)
    add("Frequent", 1, line, "hypothesis")
    add("B", 1, line)
    add("A", 1, line, "hypothesis")
    add("Wide", line, 1)
    add("First", 1, line)
  }
  add("First", 1, 3)
  add("New", 2, 1)
  sites[sites.length - 1].reason = "new-package"
  const result = report({
    scope: "project",
    config: "",
    files: [],
    excluded: [],
    lexicon: "",
    sites,
  })
  assert.deepEqual(
    result.candidates.map((s) => s.target),
    ["First", "Wide", "Frequent", "A", "B"],
  )
  assert.equal(result.onboarding[0].target, "New")
  assert.equal(result.totals.missing, sites.length)
  assert.equal(result.packages[0].observed, sites.length)
})

import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { mkdtemp, rm, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join } from "node:path"
import test, { after } from "node:test"
import { fileURLToPath } from "node:url"
import pkg from "../package.json" with { type: "json" }

const entry = fileURLToPath(new URL(`../${pkg.bin.asmath}`, import.meta.url))
const cwd = await mkdtemp(join(tmpdir(), "asmath-cli-"))
after(() => rm(cwd, { recursive: true, force: true }))

function run(...args: string[]) {
  const result = spawnSync(process.execPath, [entry, ...args], {
    cwd,
    encoding: "utf8",
    timeout: 30_000,
  })
  assert.ifError(result.error)
  return result
}

test("the asmath command prints a checked article in source order and exits", async () => {
  await writeFile(
    join(cwd, "Example.lean"),
    `def twice (n : Nat) : Nat := n + n
theorem same (n : Nat) : twice n = n + n := by rfl
example : 1 = 1 := by rfl`,
  )
  const { stdout, stderr, status } = run("Example.lean")
  assert.equal(status, 0, stderr)
  assert.equal(stderr, "")
  assert.match(stdout, /^## Definition `twice`.*## Theorem `same`.*## Example/s)
  assert.ok(stdout.includes("Let $n \\in \\mathbb{N}$."))
  assert.ok(stdout.includes("$$\n1 = 1.\n$$"))
  assert.equal(stdout.match(/The two sides agree by definition\./g)?.length, 2)
  assert.doesNotMatch(stdout, /:= by|https?:\/\/|<html/)
})

test("usage and file errors go to stderr without contaminating the article", () => {
  for (const args of [[], ["a.lean", "b.lean"]]) {
    const result = run(...args)
    assert.equal(result.status, 2)
    assert.equal(result.stdout, "")
    assert.match(result.stderr, /Usage: asmath <file\.lean>/)
  }
  for (const name of ["missing.lean", "other.txt"]) {
    const result = run(name)
    assert.equal(result.status, 1)
    assert.equal(result.stdout, "")
    assert.match(result.stderr, /missing\.lean|Specify a \.lean file/)
  }
})

test("a Lean error identifies the source line and returns a failure", async () => {
  await writeFile(join(cwd, "Broken.lean"), "\nexample : 1 = 2 := by rfl")
  const result = run("Broken.lean")
  assert.equal(result.status, 1)
  assert.equal(result.stdout, "")
  assert.match(result.stderr, /Broken\.lean:2:/)
})

import assert from "node:assert/strict"
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join } from "node:path"
import test, { after } from "node:test"
import { fileURLToPath } from "node:url"
import { extractorPath } from "../../asmath/src/extractor.ts"
import pkg from "../package.json" with { type: "json" }

const entry = fileURLToPath(new URL(`../${pkg.bin.asmath}`, import.meta.url))
const cwd = await mkdtemp(join(tmpdir(), "asmath-cli-"))
after(() => rm(cwd, { recursive: true, force: true }))

function run(...args: string[]) {
  return runWithEnv(process.env, ...args)
}

function runWithEnv(env: NodeJS.ProcessEnv, ...args: string[]) {
  const result = spawnSync(process.execPath, [entry, ...args], {
    cwd,
    env,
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

test("--lean requires exactly one path and unknown options are rejected", () => {
  for (const args of [
    ["--lean"],
    ["--unknown"],
    ["--unknown", "a.lean"],
    ["--lean", "a.lean", "b.lean"],
  ]) {
    const result = run(...args)
    assert.equal(result.status, 2)
    assert.equal(result.stdout, "")
    assert.match(result.stderr, /asmath --lean <file\.lean>/)
  }
})

test("--lean checks the input file before looking for the extractor", async () => {
  await writeFile(join(cwd, "other.txt"), "")
  for (const [name, message] of [
    ["missing.lean", /missing\.lean/],
    ["other.txt", /Specify a \.lean file/],
  ] as const) {
    const result = run("--lean", name)
    assert.equal(result.status, 1)
    assert.equal(result.stdout, "")
    assert.match(result.stderr, message)
  }
})

const leanDir = fileURLToPath(new URL("../../asmath-lean/", import.meta.url))
const hasExtractor = existsSync(extractorPath(leanDir))

test("--lean explains how to build a missing extractor", { skip: hasExtractor }, async () => {
  await writeFile(join(cwd, "Valid.lean"), "theorem valid : True := trivial")
  const result = run("--lean", "Valid.lean")
  assert.equal(result.status, 1)
  assert.equal(result.stdout, "")
  assert.match(result.stderr, /lake build/)
})

test("--lean checks standalone files", { skip: !hasExtractor }, async () => {
  const toolchain = await readFile(join(leanDir, "lean-toolchain"), "utf8")
  const env = { ...process.env, ELAN_TOOLCHAIN: toolchain.trim() }
  async function check(name: string, source: string) {
    await writeFile(join(cwd, name), source)
    return runWithEnv(env, "--lean", name)
  }

  const article = await check(
    "Article.lean",
    `theorem demo (a b : Nat) (h : a ≤ b) : a ≤ b := h
theorem unfinished (a : Nat) : a ≤ a := by sorry
theorem unsupported : True := trivial
theorem refl (a : Nat) : a ≤ a := Nat.le_refl a
def draft : { n : Nat // False } := by sorry
theorem usesDraft (a b : Nat) : a ≤ b := False.elim draft.property
private theorem «tick\`name» («a*b» b : Nat) (h : «a*b» ≤ b) : «a*b» ≤ b := h
structure Witness where
  evidence : True`,
  )
  assert.equal(article.status, 0, article.stderr)
  assert.match(article.stdout, /## Theorem `demo`/)
  assert.match(article.stdout, /Conclusion only/)
  assert.ok(article.stdout.includes("**Proof.** The inequality a ≤ b is a hypothesis."))
  assert.match(article.stdout, /`unfinished`[^#]*Incomplete/)
  assert.match(article.stdout, /`usesDraft`[^#]*Incomplete/)
  assert.match(article.stdout, /`refl`[^#]*Proof not translated/)
  assert.match(article.stdout, /## Theorem ``_private\.Article\.\d+\.«tick`name»``/)
  assert.ok(article.stdout.includes("«a\\*b» ≤ b"))
  assert.match(article.stdout, /## Untranslated theorems.*unsupported/s)
  assert.doesNotMatch(article.stdout, /Witness|evidence|_proof/)

  const empty = await check("Empty.lean", "-- No declarations\n")
  assert.equal(empty.status, 0, empty.stderr)
  assert.match(empty.stdout, /No theorems/)

  const broken = await check("Broken.lean", "\ntheorem broken : True := 42")
  assert.equal(broken.status, 1)
  assert.equal(broken.stdout, "")
  assert.match(broken.stderr, /Broken\.lean:2:/)
})

import assert from "node:assert/strict"
import { mkdir, mkdtemp, rm, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join } from "node:path"
import test from "node:test"
import { fileToMarkdown } from "@narumitw/prose/markdown"
import { projectRoot } from "../src/project.ts"

test("files use the nearest Lake project, or their own directory outside a project", async (t) => {
  const root = await mkdtemp(join(tmpdir(), "lean-prose-root-"))
  t.after(() => rm(root, { recursive: true, force: true }))
  const sub = join(root, "Nested")
  const dir = join(sub, "Lib")
  await mkdir(dir, { recursive: true })
  const path = join(dir, "Example.lean")
  assert.equal(projectRoot(path), dir)
  await writeFile(join(root, "lakefile.toml"), "")
  assert.equal(projectRoot(path), root)
  await writeFile(join(sub, "lakefile.lean"), "")
  assert.equal(projectRoot(path), sub)

  const dep = join(root, ".lake", "packages", "mathlib")
  await mkdir(dep, { recursive: true })
  await writeFile(join(dep, "lakefile.lean"), "")
  assert.equal(projectRoot(join(dep, "Mathlib", "Example.lean")), root)
})

test("a quoted declaration name stays in one Markdown code span", async (t) => {
  const dir = await mkdtemp(join(tmpdir(), "prose-markdown-"))
  t.after(() => rm(dir, { recursive: true, force: true }))
  const path = join(dir, "Names.lean")
  await writeFile(path, "def «a`b» : Nat := 1\ndef «a``b`c» : Nat := 2")
  const article = await fileToMarkdown(path)
  assert.deepEqual(article.match(/^## .+$/gm), [
    "## Definition ``«a`b»``",
    "## Definition ```«a``b`c»```",
  ])
})

test("Markdown retains fallback formulas and marks unsupported and incomplete proofs", async (t) => {
  const dir = await mkdtemp(join(tmpdir(), "prose-markdown-"))
  t.after(() => rm(dir, { recursive: true, force: true }))
  const path = join(dir, "Example.lean")
  await writeFile(
    path,
    `def next (n : Nat) : Nat :=
  let m := n
  m + 1

example : True := by decide
example : 1 = 2 := by sorry`,
  )
  const article = await fileToMarkdown(path)
  assert.match(article, /m := n.*m \+ 1/s)
  assert.match(article, /Translation gap at line 5\./)
  assert.match(article, /This proof is incomplete\./)
  assert.doesNotMatch(article, /□|:= by/)
})

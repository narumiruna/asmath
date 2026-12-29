import assert from "node:assert/strict"
import { randomUUID } from "node:crypto"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { extractFile, renderConclusion, renderProof } from "../src/ir.ts"
import { inventory } from "../tools/inventory.ts"
import { alignTheorems } from "../tools/lean-pilot.ts"

const project = process.cwd()
const disjoint = resolve(project, "Mathlib/Order/Disjoint.lean")
const skip = !existsSync(disjoint) && "Run from a trusted Mathlib checkout"

test("file IR uses the real module for private names and UTF-16 for selections", { skip }, () => {
  const prefix = "private theorem /- 🐈 -/ "
  const input = `namespace Demo
${prefix}bound (a b : Nat) (h : a ≤ b) : a ≤ b := h
end Demo`
  const independent = inventory(input, disjoint, project)
  assert.deepEqual(independent.errors, [])
  assert.equal(independent.module, "Mathlib.Order.Disjoint")
  const { module, rows } = extractFile(input, disjoint, project, independent.module)
  assert.equal(module, "Mathlib.Order.Disjoint")
  assert.equal(rows.length, 1)
  const [row] = rows
  assert.match(row.conclusion.name, /^_private\.Mathlib\.Order\.Disjoint\.\d+\.Demo\.bound$/)
  assert.equal(row.conclusion.kind, "le")
  assert.deepEqual(row.selection, {
    start: { line: 1, character: prefix.length },
    end: { line: 1, character: prefix.length + "bound".length },
  })
  assert.throws(
    () => extractFile(input, disjoint, project, "Mathlib.Order.Wrong"),
    /Wrong source module/,
  )
})

test("file IR distinguishes namespaces and rechecks edits to an unsaved file", { skip }, () => {
  const name = `AsMathDraft${randomUUID().replaceAll("-", "")}`
  const file = resolve(project, `${name}.lean`)
  assert.equal(existsSync(file), false)
  const input = `namespace A
theorem bound (a b : Nat) (h : a ≤ b) : a ≤ b := h
end A
namespace B
theorem bound : True := True.intro
end B`
  const { module, rows } = extractFile(input, file, project)
  assert.equal(module, name)
  assert.deepEqual(
    rows.map(({ selection, conclusion: c }) => [selection.start.line, c.name, c.kind]),
    [
      [1, "A.bound", "le"],
      [4, "B.bound", "unsupported"],
    ],
  )
  const edited = "theorem edited : True := True.intro"
  const updated = extractFile(edited, file, project)
  assert.equal(updated.rows.length, 1)
  assert.equal(updated.rows[0].conclusion.name, "edited")
  const broken = `${edited}\ntheorem broken : True := False.intro`
  assert.throws(() => extractFile(broken, file, project), { status: 1 })
  assert.equal(existsSync(file), false)
})

test("file IR keeps later proofs when Real is absent or locally defined", { skip }, () => {
  for (const [prelude, target] of [
    ["import Init", "Nat"],
    ["import Init\ninductive Real where\n  | zero", "Real"],
    ["import Mathlib.Basic.Real.Basic", "Real"],
  ]) {
    const input = `${prelude}
theorem arbitrary {X : Type} (f : X → ${target}) (x y : X) (p q : Nat) (h : f x = f y) : f x = f y := h
theorem bound (a b : Nat) (h : a ≤ b) : a ≤ b := h`
    const { rows } = extractFile(input, disjoint, project)
    assert.deepEqual(
      rows.map(({ conclusion }) => [conclusion.name, conclusion.kind]),
      [
        ["arbitrary", "unsupported"],
        ["bound", "le"],
      ],
    )
    assert.equal(renderProof(rows[1].conclusion), "The inequality a ≤ b is a hypothesis.")
  }
})

test("file IR does not erase an incomplete argument during substitution", { skip }, () => {
  const input = `import Init
private theorem gap : True := by sorry
private theorem keep (a b : Nat) (h : a ≤ b) (_ : True) : a ≤ b := h
private theorem bound (a b : Nat) (h : a ≤ b) : a ≤ b := keep a b h gap
`
  const { rows } = extractFile(input, disjoint, project)
  const [, keep, bound] = rows
  const explanation = "The inequality a ≤ b is a hypothesis."
  assert.equal(renderProof(keep.conclusion), explanation)
  assert.equal(bound.incomplete, true)
  assert.equal(renderConclusion(bound.conclusion), "a ≤ b")
  assert.equal(renderProof(bound.conclusion), undefined)

  const updated = extractFile(input.replace("by sorry", "by trivial"), disjoint, project)
  assert.equal(updated.rows[2].incomplete, false)
  assert.equal(renderProof(updated.rows[2].conclusion), `Expanding keep: ${explanation}`)
})

test("file IR flags only the theorem that depends on an incomplete definition", { skip }, () => {
  const file = resolve(project, `AsMathDraft${randomUUID().replaceAll("-", "")}.lean`)
  assert.equal(existsSync(file), false)
  const input = `def draft : { n : Nat // False } := by sorry
theorem bad (a b : Nat) : a ≤ b := False.elim draft.property
theorem clean (a b : Nat) (h : a ≤ b) : a ≤ b := h`
  const independent = inventory(input, file, project)
  assert.deepEqual(independent.errors, [])
  const { rows } = extractFile(input, file, project, independent.module)
  assert.equal(rows.length, 2)
  const [bad, clean] = rows
  assert.equal(bad.conclusion.name, "bad")
  assert.equal(bad.incomplete, true)
  assert.equal(renderConclusion(bad.conclusion), "a ≤ b")
  assert.ok(!("proof" in bad.conclusion))
  assert.equal(clean.conclusion.name, "clean")
  assert.equal(clean.incomplete, false)
  assert.equal(renderProof(clean.conclusion), "The inequality a ≤ b is a hypothesis.")

  const { issues, theorems } = alignTheorems(independent.commands, rows)
  assert.equal(issues.length, 1)
  assert.match(issues[0], /\bbad\b/)
  assert.match(issues[0], /\bincomplete\b/i)
  assert.equal(theorems.length, 2)
  const [rejected, accepted] = theorems
  assert.equal(rejected.id.fullName, "bad")
  assert.ok(!("ir" in rejected))
  assert.equal(accepted.id.fullName, "clean")
  assert.ok("ir" in accepted)
  assert.deepEqual(accepted.ir, clean.conclusion)
})

test("a wrapped Mathlib lemma keeps its own name and selection", { skip }, () => {
  const input = `import Mathlib.Basic.Real.Basic
open Classical in
lemma wrapped : True := True.intro`
  const file = resolve(project, "AsMathWrapped.lean")
  const { rows } = extractFile(input, file, project)
  const { commands, errors } = inventory(input, file, project)
  assert.deepEqual(errors, [])
  const report = alignTheorems(commands, rows)
  assert.deepEqual(report.issues, [])
  assert.equal(report.theorems.length, 1)
  assert.deepEqual(report.theorems[0].id, {
    commandIndex: 1,
    fullName: "wrapped",
    selection: { start: { line: 2, character: 6 }, end: { line: 2, character: 13 } },
  })
})

test("the same minimum equality can have different proofs or no supported explanation", {
  skip,
}, () => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/Minimum.lean")
  const input = readFileSync(fixture, "utf8")
  const file = resolve(project, "AsMathMinimum.lean")
  const { rows } = extractFile(input, file, project)
  const independent = inventory(input, file, project)
  assert.deepEqual(independent.errors, [])
  const aligned = alignTheorems(independent.commands, rows)
  assert.deepEqual(aligned.issues, [])
  assert.deepEqual(aligned.other, [])
  assert.deepEqual(
    aligned.theorems.map((t) => t.id.fullName),
    [
      "minimumValue",
      "renamedMinimum",
      "swappedMinimum",
      "givenMinimum",
      "sameGoal",
      "byReference",
      "maximumValue",
      "dualMinimum",
    ],
  )
  const [base, renamed, swapped, given, same, reference, maximum, dual] = rows.map(
    (r) => r.conclusion,
  )
  assert.match(renderProof(base) ?? "", /y ∈ S, f\(x\) ≤ f\(y\).*x ∈ S, f\(y\) ≤ f\(x\)/)
  assert.match(renderProof(renamed) ?? "", /g\(p\) ≤ g\(q\).*g\(q\) ≤ g\(p\)/)
  assert.match(renderProof(swapped) ?? "", /f\(y\) ≤ f\(x\).*f\(x\) ≤ f\(y\)/)
  assert.equal(renderConclusion(given), renderConclusion(same))
  assert.equal(renderProof(given), "The equality f(x) = f(y) is a hypothesis.")
  assert.equal(renderProof(same), renderProof(base))
  assert.equal(renderConclusion(reference), renderConclusion(base))
  assert.equal(renderProof(reference), undefined)
  assert.equal(maximum.kind, "unsupported")
  assert.equal(dual.kind, "unsupported")
})

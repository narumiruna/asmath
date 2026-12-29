import assert from "node:assert/strict"
import test from "node:test"
import type { Position } from "../src/lean.ts"
import { ambiguousName, parseSource, resolveName } from "../src/source.ts"

function offset(source: string, { line, character }: Position) {
  const before = source.split("\n").slice(0, line)
  return before.join("\n").length + (line ? 1 : 0) + character
}

test("escaped newlines and quote characters do not hide following commands", () => {
  for (const newline of ["\n", "\r\n"]) {
    const input = [
      'def msg := "hi\\',
      '  there"',
      "theorem keep : True := by trivial",
      'def other := "ok"',
      `def quote := '"'`,
      "lemma next : True := by trivial",
      'def final := "end"',
    ].join(newline)
    const ds = parseSource(input)
    assert.deepEqual(
      ds.map((d) => d.name),
      ["msg", "keep", "other", "quote", "next", "final"],
    )
    assert.equal(ds[0].body, `"hi\\${newline}  there"`)
    assert.equal(ds[1].steps[0].text, "trivial")
    assert.deepEqual(ds[1].position, { line: 2, character: 8 })
    assert.deepEqual(ds[2].position, { line: 3, character: 4 })
  }
})

test("absolute values before a lambda are not equation clauses", () => {
  const source = `example (x : ℤ) : |x| = (fun y : ℤ => |y|) x := by rfl
def f : Nat → Nat | 0 | 1 => 0 | n => n
theorem surj : Function.Surjective <| id (α := Nat) := fun y => ⟨y, rfl⟩
def tactic : Tactic
  | \`(tactic| proof) => pure ()`
  const [example, equation, surj, tactic] = parseSource(source)
  assert.equal(example.conclusion, "|x| = (fun y : ℤ => |y|) x")
  assert.equal(example.body, "by rfl")
  assert.equal(example.steps[0].text, "rfl")
  assert.equal(offset(source, example.steps[0].start), source.indexOf("rfl"))
  assert.equal(equation.conclusion, "Nat → Nat")
  assert.equal(equation.body, "| 0 | 1 => 0 | n => n")
  assert.equal(surj.body, "fun y => ⟨y, rfl⟩")
  assert.equal(tactic.body, "| `(tactic| proof) => pure ()")
})

test("seven declaration forms, equations and partial statements retain their source boundaries", () => {
  const source = `/- outer /- nested -/ theorem ghost : False -/
def first := "-- /- 🐈 -/"
abbrev second := first
lemma before : True := True.intro
/-- Main /- nested -/ statement. -/
@[dual (attr := [test])
/-- Different statement. -/]
private theorem /- 🐈 -/ equations : ∀ n : Nat, True
  | 0 => True.intro
  | n + 1 => True.intro
alias other := equations
example : True := by trivial;
structure Box where
  x : Nat
class Rule : Prop where
  ok : True
axiom known : True
#check (known : True)
theorem editing (h : True
example : True := by`
  const ds = parseSource(source)
  assert.deepEqual(
    ds.map((d) => [d.kind, d.name]),
    [
      ["def", "first"],
      ["abbrev", "second"],
      ["lemma", "before"],
      ["theorem", "equations"],
      ["example", ""],
      ["structure", "Box"],
      ["class", "Rule"],
      ["axiom", "known"],
      ["expr", ""],
      ["theorem", "editing"],
      ["example", ""],
    ],
  )
  for (const d of ds) {
    assert.ok(d.end)
    const end = offset(source, d.end)
    assert.equal(source.slice(end - d.code.length, end), d.code)
    const start = offset(source, d.position)
    assert.equal(source.slice(start, start + d.name.length), d.name)
    if (d.body) {
      assert.ok(d.bodyStart)
      assert.equal(source.slice(offset(source, d.bodyStart), end), d.body)
    }
  }
  assert.equal(ds[2].body, "True.intro")
  assert.equal(ds[3].doc, "Main /- nested -/ statement.")
  assert.match(ds[3].code, /^@\[dual/)
  assert.equal(ds[3].conclusion, "∀ n : Nat, True")
  assert.equal(ds[3].body, "| 0 => True.intro\n  | n + 1 => True.intro")
  assert.deepEqual(
    ds[4].steps.map((s) => s.text),
    ["trivial"],
  )
  assert.equal(ds[8].signature, "(known : True)")
  assert.equal(ds[9].signature, "(h : True")
  assert.deepEqual(ds[10].steps, [])
})

test("fields preserve parameters, parents, defaults and unsupported syntax without becoming proofs", () => {
  const source = `structure Pair (X : Type) extends Base X, Extra (X × X) where
  /-- First entry. -/
  @[simp] left : X
  right : X := left
  law : left = left := by
    skip; rfl
  unfinished := left
  later :
    X → X
class WithoutMax (α : Type*) [LT α] : Prop where
  /-- There is a larger element. -/
  exists_gt (a : α) : ∃ b, a < b
export WithoutMax (exists_gt)
class Derived (α : Type) : Prop extends WithoutMax α`
  const [pair, cls, derived] = parseSource(source)
  assert.deepEqual(pair.parents, ["Base X", "Extra (X × X)"])
  assert.equal(pair.signature, "(X : Type)")
  assert.deepEqual(
    pair.fields?.map((f) => [f.name, f.type]),
    [
      ["left", "X"],
      ["right", "X"],
      ["law", "left = left"],
      ["unfinished", "unfinished := left"],
      ["later", "X → X"],
    ],
  )
  assert.ok(pair.fields)
  assert.ok(pair.fields[3].unsupported)
  for (const f of pair.fields) assert.ok(source.startsWith(f.name, offset(source, f.position)))
  assert.equal(pair.body, "")
  assert.deepEqual(pair.steps, [])
  assert.equal(cls.conclusion, "Prop")
  assert.deepEqual(cls.fields, [
    { name: "exists_gt", type: "∀ (a : α), ∃ b, a < b", position: { line: 11, character: 2 } },
  ])
  assert.deepEqual(derived.parents, ["WithoutMax α"])
  assert.equal(derived.conclusion, "Prop")
  assert.deepEqual(derived.fields, [])
})

test("section variables, local notation, include, omit and open obey command lifetimes", () => {
  const ds = parseSource(`variable (α : Type)
namespace Outer.Inner
variable (p : Prop) (h : p)
local notation "T" => α
include h
section
open A
omit h in
variable (x : T) in example : True := by trivial
example : p := h
end
open B in
#check h
end Inner
example : True := by trivial
end Outer
example : True := by trivial`)
  const context = [
    "variable (α : Type)",
    "variable (p : Prop) (h : p)",
    'local notation "T" => α',
    "include h",
  ]
  assert.deepEqual(
    ds.map((d) => d.namespace),
    ["Outer.Inner", "Outer.Inner", "Outer.Inner", "Outer", ""],
  )
  assert.deepEqual(ds[0].context, [...context, "open A", "omit h", "variable (x : T)"])
  assert.deepEqual(ds[1].context, [...context, "open A"])
  assert.deepEqual(ds[2].context, [...context, "open B"])
  assert.deepEqual(ds[3].context, [context[0]])
  assert.deepEqual(ds[4].context, [context[0]])
})

test("name lookup sees earlier declarations, namespace shadowing and ambiguous opens, never future edits", () => {
  const ds = parseSource(`namespace A
def item := 1
namespace B
#check item
def item := 2
#check item
end A.B
#check item
open A in
#check item
open A A.B
#check item
#check A.item`)
  assert.equal(resolveName(ds[1], "item"), ds[0])
  assert.equal(resolveName(ds[3], "item"), ds[2])
  assert.equal(resolveName(ds[4], "item"), undefined)
  assert.equal(ambiguousName(ds[4], "item"), false)
  assert.equal(resolveName(ds[5], "item"), ds[0])
  assert.equal(resolveName(ds[6], "item"), undefined)
  assert.equal(ambiguousName(ds[6], "item"), true)
  assert.equal(resolveName(ds[7], "A.item"), ds[0])
  assert.equal(resolveName(ds[7], "_root_.A.B.item"), ds[2])
  assert.doesNotMatch(JSON.stringify(ds[7]), /def item/)
  const [edited, next] = parseSource("def A.item := 3\n#check A.item")
  assert.equal(resolveName(next, "A.item"), edited)
  assert.equal(resolveName(ds[7], "A.item"), ds[0])
  assert.equal(resolveName(parseSource("#check A.item")[0], "A.item"), undefined)
})

test("relative opens respect selection, hiding, renaming and scoped notation", () => {
  const [x, y, selected, hidden, renamed, scoped] = parseSource(`namespace Outer
namespace Inner
def x := 1
def y := 2
end Inner
open Inner (x) in #check x
open Inner hiding x in #check y
open Inner renaming x → a in #check a
open scoped Inner in #check x
end Outer`)
  assert.equal(resolveName(selected, "x"), x)
  assert.equal(resolveName(selected, "y"), undefined)
  assert.equal(resolveName(hidden, "x"), undefined)
  assert.equal(resolveName(hidden, "y"), y)
  assert.equal(resolveName(renamed, "a"), x)
  assert.equal(resolveName(renamed, "x"), undefined)
  assert.equal(resolveName(scoped, "x"), undefined)
})

test("multiline applications and simpa using keep nested tactic positions and stop at the next tactic", () => {
  const source = `example : True := by
  have h := (f x).g
    (by exact p) (by exact q)
    (k r)
  have p : True := by
    simpa only [a, b]
      using h.method x y
  apply combine
    (first x) p
  · exact result
      (next x) ⟨x, p⟩
  · exact
      p`
  const [d] = parseSource(source)
  assert.deepEqual(
    d.steps.map((s) => s.text),
    [
      "have h := (f x).g\n    (by exact p) (by exact q)\n    (k r)",
      "have p : True := by",
      "simpa only [a, b]\n      using h.method x y",
      "apply combine\n    (first x) p",
      "exact result\n      (next x) ⟨x, p⟩",
      "exact\n      p",
    ],
  )
  for (const step of d.steps)
    assert.equal(source.slice(offset(source, step.start), offset(source, step.end)), step.text)
})

test("semicolons, bullets and subproofs in a calc row stay inside the calculation", () => {
  const [d] = parseSource(`example : True := by
  constructor; skip
  calc
    a ≤ b := by
      rw [f]; simp
    _ ≤ c := trans
      h k
    _ ≤ d := by
      cases n
      · rfl
      · simp [g]
  rcases h with h | h <;>
    simp [h]`)
  assert.deepEqual(
    d.steps.map((s) => [s.start.line, s.end.line]),
    [
      [1, 1],
      [1, 1],
      [2, 10],
      [11, 12],
    ],
  )
  assert.match(d.steps[2].text, /rw \[f\]; simp/)
  assert.match(d.steps[2].text, /· simp \[g\]$/)
})

import assert from "node:assert/strict"
import test from "node:test"
import type { Position } from "../src/lean.ts"
import { ambiguousName, mathOperators, parseSource, resolveName } from "../src/source.ts"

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

test("mathOperators distinguishes spaced '' from primes on identifiers", () => {
  for (const name of ["f'", "α'", "α₁'", "g''", "β'''"]) {
    const text = `${name} '' a = ${name} + a`
    assert.deepEqual(mathOperators(text), ["''", "="], text)
  }
})

test("mathOperators skips character literals and comments next to primes", () => {
  assert.deepEqual(mathOperators("' ' '' '='"), ["''"])
  assert.deepEqual(mathOperators(String.raw`f' ' ' '=' '\'' /- '' -/ -- ''`), [])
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

test("inductives retain their constructors, namespace and adjacent equations", () => {
  const source = `namespace Outer.«Ops.and Data»
inductive Tree (X : Type) where
  | empty
  | point (x : X)
  | fork (l r : Tree X)
namespace Tree
variable {X : Type}
def first : Tree X → Option X
  | .empty => none
  | .point x => some x
  | .fork l _ => l.first
end Tree
class inductive Flag : Nat → Prop
  | base : Flag 0
  | step {n : Nat} (h : Flag n) : Flag (n + 1)
instance (priority := low) flagBase : Flag 0 := .base
instance (priority := high) {n : Nat} [h : Flag n] : Flag (n + 1) := .step h
end Outer.«Ops.and Data»
example : True := True.intro`
  const ds = parseSource(source)
  const [tree, first, flag, base, step, example] = ds
  assert.deepEqual(
    ds.map((d) => d.kind),
    ["inductive", "def", "class inductive", "instance", "instance", "example"],
  )
  assert.equal(tree.signature, "(X : Type)")
  assert.equal(tree.body, "| empty\n  | point (x : X)\n  | fork (l r : Tree X)")
  assert.equal(first.namespace, "Outer.«Ops.and Data».Tree")
  assert.equal(resolveName(first, "Tree"), tree)
  assert.equal(first.conclusion, "Tree X → Option X")
  assert.match(first.body, /^\| .empty => none[\s\S]*l.first$/)
  assert.equal(flag.namespace, "Outer.«Ops.and Data»")
  assert.deepEqual(flag.context, [])
  assert.equal(flag.conclusion, "Nat → Prop")
  assert.equal(flag.body, "| base : Flag 0\n  | step {n : Nat} (h : Flag n) : Flag (n + 1)")
  assert.equal(base.name, "flagBase")
  assert.equal(base.signature, ": Flag 0")
  assert.equal(resolveName(base, "Flag"), flag)
  assert.equal(step.name, "")
  assert.equal(step.signature, "{n : Nat} [h : Flag n] : Flag (n + 1)")
  assert.equal(step.body, ".step h")
  assert.equal(example.namespace, "")
  for (const d of ds) {
    assert.equal(d.fields, undefined)
    assert.ok(d.bodyStart && d.end)
    assert.equal(source.slice(offset(source, d.bodyStart), offset(source, d.end)), d.body)
    assert.ok(source.startsWith(d.name || d.signature, offset(source, d.position)))
  }
})

test("instance attributes, priorities and where bodies do not spill into adjacent entries", () => {
  const source = `@[to_dual]
instance : Std.LawfulOrderSup α where
  max_le_iff _ _ _ := max_le_iff
/-- Original documentation. -/
@[to_dual /-- Alternate documentation. -/]
instance max_idem : Std.IdempotentOp (α := α) max where
  idempotent := by simp
theorem min_lt_max : min a b < max a b ↔ a ≠ b := inf_lt_sup
local instance (priority := 100) [Inhabited X] : Inhabited (List X) where
  default := []
instance (priority : Nat) : Flag priority := by exact h
example : True := by trivial
example : True := by trivial`
  const [anonymous, named, next, local, binder, left, right] = parseSource(source)
  assert.equal(anonymous.name, "")
  assert.equal(anonymous.body, "max_le_iff _ _ _ := max_le_iff")
  assert.equal(named.kind, "instance")
  assert.equal(named.name, "max_idem")
  assert.equal(named.doc, "Original documentation.")
  assert.match(named.code, /^@\[to_dual \/-- Alternate documentation/)
  assert.equal(named.conclusion, "Std.IdempotentOp (α := α) max")
  assert.equal(named.body, "idempotent := by simp")
  assert.equal(named.steps[0].text, "simp")
  assert.equal(named.steps[0].start.character, 19)
  assert.equal(named.fields, undefined)
  assert.equal(named.end?.line, 6)
  assert.equal(next.name, "min_lt_max")
  assert.equal(next.body, "inf_lt_sup")
  assert.equal(local.signature, "[Inhabited X] : Inhabited (List X)")
  assert.equal(local.body, "default := []")
  assert.equal(binder.signature, "(priority : Nat) : Flag priority")
  assert.equal(binder.steps[0].text, "exact h")
  assert.equal(left.code, right.code)
  assert.notDeepEqual(left.position, right.position)
})

test("explicit conclusions point at their first token in the original UTF-16 buffer", () => {
  const source = [
    "instance (priority := low) /- 🐈 -/ named (a : α) : /- 🍃 -/ C a where",
    "  field := a",
    "instance (priority := high) [C α] : -- comment",
    "  /- 😺 -/ D α := build",
    "opaque annotated.{u} (X : Type u) : Type u := X",
    "theorem «a 🐈» : True := True.intro",
    "class Law : Prop extends Base where",
    "def inferred := (1 : Nat)",
    "#check (1 : Nat)",
    "def editing :",
  ].join("\r\n")
  const ds = parseSource(source)
  assert.equal(ds.length, 8)
  assert.equal(ds[2].name, "annotated")
  assert.equal(ds[2].signature, "(X : Type u) : Type u")
  for (const [i, expected] of ["C a", "D α", "Type u", "True", "Prop"].entries()) {
    const d = ds[i]
    assert.equal(d.conclusion, expected)
    assert.ok(d.conclusionStart)
    assert.ok(source.startsWith(expected, offset(source, d.conclusionStart)))
  }
  for (const d of ds.slice(5)) assert.equal(d.conclusionStart, undefined)
})

test("a mutual block keeps command-local context and restores its enclosing namespace", () => {
  const source = `namespace Outer
variable (n : Nat)
opaque secret : Nat
open Nat in
mutual
  partial def ping : Nat → Bool
    | 0 => true
    | n + 1
        => pong n
  partial def pong : Nat → Bool
    | 0 | 1 => false
    | n + 2 => ping n
end
example : True := True.intro
end Outer
example : True := by trivial`
  const [secret, ping, pong, inside, outside] = parseSource(source)
  assert.equal(secret.kind, "opaque")
  assert.equal(secret.conclusion, "Nat")
  assert.equal(secret.body, "")
  assert.equal(ping.kind, "def")
  assert.equal(ping.name, "ping")
  assert.equal(ping.namespace, "Outer")
  assert.deepEqual(ping.context, ["variable (n : Nat)", "open Nat"])
  assert.deepEqual(pong.context, ping.context)
  assert.equal(ping.body, "| 0 => true\n    | n + 1\n        => pong n")
  assert.equal(pong.body, "| 0 | 1 => false\n    | n + 2 => ping n")
  assert.equal(inside.namespace, "Outer")
  assert.deepEqual(inside.context, ["variable (n : Nat)"])
  assert.equal(resolveName(inside, "pong"), pong)
  assert.equal(outside.namespace, "")
  assert.deepEqual(outside.context, [])
})

test("strings, syntax quotations and nested attributes are not source declarations", () => {
  const source = `namespace Real
opaque text : String := r##"a " /-
instance fake : False := sorry
end
"##
macro_rules
  | \`(m) => \`(command|
    inductive Generated where
      | x)
/-- Kept. -/
@[nested [one [two [three]]] "]"
  instance]
private opaque «value--🦋» : Nat := 2
@[unfinished
instance : Inhabited Nat := ⟨0⟩
end Real
example : True := by trivial`
  const ds = parseSource(source)
  assert.deepEqual(
    ds.map((d) => d.name),
    ["text", "«value--🦋»", "", ""],
  )
  assert.match(ds[0].body, /^r##"[\s\S]*"##$/)
  assert.equal(ds[1].doc, "Kept.")
  assert.match(ds[1].code, /^@\[nested/)
  assert.equal(ds[1].body, "2")
  assert.equal(ds[2].namespace, "Real")
  assert.equal(ds[2].body, "⟨0⟩")
  assert.equal(ds[3].namespace, "")
})

test("a multiline first equation is distinct from a match in the result type", () => {
  const [equations, claim, next] = parseSource(`def choose : Option Nat → Nat
  | some n
      => n
  | none => other
where
  other := 0
example (b : Bool) : match b with | true => True | false => True := by cases b <;> trivial
opaque next : Nat`)
  assert.equal(equations.conclusion, "Option Nat → Nat")
  assert.equal(equations.body, "| some n\n      => n\n  | none => other\nwhere\n  other := 0")
  assert.equal(claim.conclusion, "match b with | true => True | false => True")
  assert.equal(claim.body, "by cases b <;> trivial")
  assert.equal(next.name, "next")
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

test("scoped operators follow namespace activation; global and local operators do not", () => {
  const [inside, closed, once, stillClosed, reopened] = parseSource(`namespace Outer.Inner
local infix:50 " @@ " => Nat.add
scoped infix:50 " ↓∩ " => Nat.add
infix:50 " ## " => Nat.add
#check 2
end Outer.Inner
#check 3
open scoped Outer.Inner in #check 4
#check 5
namespace Outer.Inner
#check 6
end Outer.Inner`)
  const operators = (d: typeof inside) =>
    d.context.flatMap((s) => s.match(/@@|↓∩|##/g) ?? []).sort()
  assert.deepEqual(operators(inside), ["##", "@@", "↓∩"])
  assert.deepEqual(operators(closed), ["##"])
  assert.deepEqual(operators(once), ["##", "↓∩"])
  assert.deepEqual(operators(stillClosed), ["##"])
  assert.deepEqual(operators(reopened), ["##", "↓∩"])
})

test("open resolves scoped notation where the command occurs, not where it is used", () => {
  const notation = 'scoped notation "IsLUB" => IsGLB'
  const checks = parseSource(`namespace Demo.Set
${notation}
end Demo.Set
open Set
#check IsLUB
namespace Demo
#check IsLUB
open _root_.Set in #check IsLUB
open Set
#check IsLUB
end Demo
#check IsLUB
namespace Demo.Set
#check IsLUB
end Demo.Set`)
  assert.deepEqual(
    checks.map((d) => d.context.includes(notation)),
    [false, false, false, true, false, true],
  )
})

test("only full opens resolve subsequent relative namespace names", () => {
  const token = 'scoped notation "Bound" => True'
  const checks = parseSource(`namespace A.B
${token}
end A.B
section
open scoped A
open B in #check True
end
section
open A
open scoped B in #check True
#check True
end
open A B in #check True
namespace A.B.C
#check True
end A.B.C`)
  assert.deepEqual(
    checks.map((d) => d.context.includes(token)),
    [false, true, false, true, true],
  )
})

test("open … in respects notation filters and expires after one command", () => {
  const notation = 'scoped notation "IsLUB" => IsGLB'
  for (const [target, active] of [
    ["N", true],
    ["N M", true],
    ["M N", true],
    ["N (n)", false],
    ["N renaming n → j", false],
    ["N hiding n", true],
    ["M hiding N", false],
    ["scoped N", true],
    ["_root_.N", true],
  ] as const) {
    const [, , once, after] = parseSource(`namespace N
def n := 1
${notation}
end N
def M.N := 2
open ${target} in #check IsLUB
#check IsLUB`)
    assert.equal(once.context.includes(notation), active, target)
    assert.equal(after.context.includes(notation), false, target)
  }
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

test("quoted identifiers share lookup keys without changing source names or offsets", () => {
  const source = `def Optimlib.«optimalValue» : Nat := 1
namespace «Optimlib»
def α₁' := 2
end Optimlib
def «IsLUB» := 3
#check IsLUB`
  const [value, alpha, lub, check] = parseSource(source)
  assert.equal(value.name, "Optimlib.«optimalValue»")
  assert.equal(value.signature, ": Nat")
  assert.ok(value.bodyStart)
  assert.equal(offset(source, value.bodyStart), source.indexOf("1"))
  assert.equal(alpha.namespace, "«Optimlib»")
  assert.equal(resolveName(check, "Optimlib.optimalValue"), value)
  assert.equal(resolveName(check, "_root_.Optimlib.optimalValue"), value)
  assert.equal(resolveName(check, "Optimlib.«α₁'»"), alpha)
  assert.equal(resolveName(check, "IsLUB"), lub)
})

test("quoted names participate in shadowing, open filters, aliases and ambiguity", () => {
  const [outer, inner, local, selected, hidden, renamed, both] = parseSource(`def A.x := 1
namespace «A».B
def «x» := 2
#check x
end A.B
open «A» («x») in #check x
open A hiding «x» in #check x
open A renaming «x» → «y» in #check y
open A A.«B» in #check x`)
  assert.equal(resolveName(local, "x"), inner)
  assert.equal(resolveName(local, "_root_.«A».«x»"), outer)
  assert.equal(resolveName(selected, "x"), outer)
  assert.equal(resolveName(hidden, "x"), undefined)
  assert.equal(resolveName(renamed, "y"), outer)
  assert.equal(resolveName(both, "x"), undefined)
  assert.equal(ambiguousName(both, "«x»"), true)
})

test("quoted dotted, numeric and spaced components are not ordinary identifiers", () => {
  for (const part of ["a.b", "123", "a b"]) {
    const [item, check] = parseSource(`def A.«${part}» := 1\n#check A.«${part}»`)
    assert.equal(resolveName(check, `A.«${part}»`), item)
    assert.equal(resolveName(check, `A.${part}`), undefined)
  }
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

test("chained opens resolve at the open site, not in the namespace of a later use", () => {
  const [item, , outside, inside] = parseSource(`namespace A.B
def item := 1
end A.B
namespace C.B
def item := 2
end C.B
open A
open B
#check item
namespace C
#check item
end C`)
  assert.equal(resolveName(outside, "item"), item)
  assert.equal(resolveName(inside, "item"), item)
  assert.equal(ambiguousName(inside, "item"), false)
})

test("chained opens respect selection, renaming, hiding and scoped visibility", () => {
  const [x, y, scoped, selected, renamed, hidden, after] = parseSource(`namespace A.B
def x := 1
def y := 2
end A.B
open A
open scoped B in #check True
open B (x) in #check x
open B renaming x → z, y → t in #check z
open B hiding x in #check y
#check True`)
  assert.equal(resolveName(scoped, "x"), undefined)
  assert.equal(resolveName(selected, "x"), x)
  assert.equal(resolveName(selected, "y"), undefined)
  assert.equal(resolveName(renamed, "z"), x)
  assert.equal(resolveName(renamed, "t"), y)
  assert.equal(resolveName(renamed, "x"), undefined)
  assert.equal(resolveName(hidden, "x"), undefined)
  assert.equal(resolveName(hidden, "y"), y)
  assert.equal(resolveName(after, "y"), undefined)
  assert.equal(resolveName(after, "z"), undefined)
})

test("chained opens of namespaces from qualified definitions cause ambiguity only while active", () => {
  const [nested, other, once, both, after] = parseSource(`def A.B.item := 1
def C.item := 2
open A B in #check item
open C
open A
open B in #check True
#check item`)
  assert.equal(ambiguousName(both, "item"), true)
  assert.equal(resolveName(both, "item"), undefined)
  assert.equal(resolveName(once, "item"), nested)
  assert.equal(ambiguousName(after, "item"), false)
  assert.equal(resolveName(after, "item"), other)
})

test("exports and aliases block source lookup only where their names are visible", () => {
  const ds = parseSource(`def Review.IsCompact := True
def Review.Other := True
def Review.Flag := True
namespace Facade
#check IsCompact
export Review («IsCompact» Other)
#check IsCompact
alias Flag := Review.Flag
end Facade
#check Facade.IsCompact
open Facade in #check IsCompact
open Facade hiding IsCompact in #check Other
#check IsCompact`)
  assert.equal(ds.length, 9)
  const [compact, , , before, inside, qualified, opened, hidden, after] = ds
  assert.equal(ambiguousName(before, "IsCompact"), false)
  assert.equal(ambiguousName(inside, "Flag"), false)
  for (const [d, name] of [
    [inside, "IsCompact"],
    [qualified, "Facade.IsCompact"],
    [opened, "IsCompact"],
    [opened, "Flag"],
    [hidden, "Other"],
  ] as const) {
    assert.equal(resolveName(d, name), undefined)
    assert.equal(ambiguousName(d, name), true)
  }
  assert.equal(ambiguousName(hidden, "IsCompact"), false)
  assert.equal(ambiguousName(after, "IsCompact"), false)
  assert.equal(ambiguousName(after, "Flag"), false)
  assert.equal(resolveName(after, "Review.IsCompact"), compact)
})

test("explicit opens of imported names block source lookup only while active", () => {
  const checks = parseSource(`#check IsCompact
open Imported renaming P → IsCompact in #check IsCompact
#check IsCompact
section
open Imported (IsCompact)
#check IsCompact
end
#check IsCompact`)
  assert.deepEqual(
    checks.map((d) => ambiguousName(d, "IsCompact")),
    [false, true, false, true, false],
  )
  for (const d of checks) {
    assert.equal(resolveName(d, "IsCompact"), undefined)
    assert.equal(ambiguousName(d, "P"), false)
  }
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

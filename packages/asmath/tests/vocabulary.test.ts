import assert from "node:assert/strict"
import test from "node:test"
import katex from "katex"
import { context } from "../src/declarations.ts"
import { typeset } from "../src/math.ts"
import { parseSource } from "../src/source.ts"
import { statementBlocks } from "../src/statements.ts"

function text(source: string, hover?: string) {
  const d = parseSource(source).at(-1)
  assert.ok(d)
  const blocks = statementBlocks(d, hover)
  assert.ok(blocks, d.name)
  function check(s: string) {
    katex.renderToString(s, { throwOnError: true, strict: "error", trust: false })
    return s
  }
  return blocks
    .map((block) => {
      if ("display" in block) return check(block.display)
      assert.ok("paragraph" in block)
      return block.paragraph.map((r) => (typeof r === "string" ? r : check(r.math))).join("")
    })
    .join("\n")
}

function rawAssumptions(source: string) {
  const d = parseSource(source).at(-1)
  assert.ok(d)
  return typeset(d).assumptions.join(" ")
}

const order = "variable {A : Type} [Preorder A] (S T : Set A) (x : A)"

test("bounds and extremal elements remain distinct in a preorder", () => {
  const out = text(`${order}
example (h : BddAbove S) (k : BddBelow T) :
    (x ∈ upperBounds S ∧ x ∈ lowerBounds T) ↔
    IsGreatest S x ∧ IsLeast T x ∧ IsLUB S x ∧ IsGLB T x := by sorry`)
  assert.match(out, /Suppose that S .*is bounded above.* and T .*is bounded below/)
  assert.match(out, /x .*is an upper bound of .* S .*x .*is a lower bound of .* T/)
  assert.match(out, /x .*is a greatest element of .* S.*x .*is a least element of .* T/)
  assert.match(out, /x .*is a least upper bound of .* S.*x .*is a greatest lower bound of .* T/)
  assert.match(
    text(`${order}
example : S ⊆ lowerBounds (upperBounds S) := by sorry`),
    /lower bounds\}\(\\text\{upper bounds\}\(S\)\)/,
  )
})

test("cofinality compares each point of the first set with a witness in the second", () => {
  const out = text(`${order}
example (h : IsCofinal S) (k : IsCoinitial T) (a : A) :
    ∀ b : A, IsCofinalFor S T ∧ IsCoinitialFor T S := by sorry`)
  assert.match(out, /S .*is cofinal.* and T .*is coinitial/)
  assert.match(out, /\(\\forall a'\\in S,.*\\exists b'\\in T,.*a' \\le b'\) \\land/)
  assert.match(out, /\(\\forall a'\\in T,.*\\exists b'\\in S,.*a' \\ge b'\)/)
})

test("order vocabulary requires the right arity, bindings and unambiguous head", () => {
  for (const source of [
    `${order}\nexample (IsLUB : Set A → A → Prop) : IsLUB S x := by sorry`,
    `def IsLUB (s : Set Nat) (a : Nat) : Prop := True\nexample (s : Set Nat) (a : Nat) : IsLUB s a := by sorry`,
    `namespace Demo\ndef «IsLUB» (s : Set Nat) (x : Nat) : Prop := True
example (s : Set Nat) (x : Nat) : IsLUB s x := by trivial`,
    `${order}\nlocal notation "IsLUB" => IsGLB\nexample : IsLUB S x := by sorry`,
    `${order}
namespace LocalOrder
scoped notation "IsLUB" => IsGLB
end LocalOrder
open scoped LocalOrder
example : IsLUB S x := by sorry`,
    `${order}\nexample : Other.IsLUB S x := by sorry`,
    `${order}\nexample : IsLUB S = IsLUB T := by sorry`,
    `${order}\nexample (A : Type) (z : A) : IsLUB S z := by sorry`,
    `namespace First\ndef IsLUB (s : Set Nat) (a : Nat) : Prop := True\nend First
namespace Second\ndef IsLUB (s : Set Nat) (a : Nat) : Prop := True\nend Second
open First Second\nexample (s : Set Nat) (a : Nat) : IsLUB s a := by sorry`,
  ])
    assert.doesNotMatch(text(source), /least upper bound/, source)
  assert.doesNotMatch(
    text(`${order}
example (upperBounds : Set A → Set A) : x ∈ upperBounds S := by sorry`),
    /upper bound/,
  )
})

test("notation modifiers and pattern literals shadow order vocabulary in source and hover", () => {
  for (const [notation, claim, incorrect] of [
    ['local notation:max "IsLUB" => IsGLB', "IsLUB s x", /least upper bound/],
    ['local notation (priority := high) "BddAbove" => BddBelow', "BddAbove s", /bounded above/],
    [
      `namespace Demo
scoped notation:max (priority := high) "IsLeast" => IsGreatest
end Demo
open scoped Demo`,
      "IsLeast s x",
      /least element/,
    ],
    ['local notation:65 "IsLUB " a:max b:max => IsGLB a b', "IsLUB s x", /least upper bound|:=/],
  ] as const) {
    const signature = `(s : Set Nat) (x : Nat) (h : ${claim}) : ${claim}`
    const source = `${notation}\ntheorem demo ${signature} := h`
    for (const hover of [undefined, `\`\`\`lean\ndemo ${signature}\n\`\`\``]) {
      const out = text(source, hover)
      assert.doesNotMatch(out, incorrect, notation)
      assert.ok(out.includes(claim.split(" ")[0]), notation)
      if (notation.includes('"IsLUB"')) assert.match(out, /IsLUB\} := \\text\{IsGLB\}/)
    }
  }
})

const scopedBounds = `import Mathlib.Order.Bounds.Basic
namespace Demo
scoped notation:max "IsLUB" => IsGLB
end Demo`
const boundVariables = "variable (s : Set Nat) (x : Nat) (h : IsLUB s x)"

test("included hypotheses respect scoped notation active at the variable declaration", () => {
  const active = text(`${scopedBounds}
open scoped Demo
${boundVariables}
include h in
example : IsGLB s x := h`)
  assert.doesNotMatch(active, /least upper bound/)
  assert.match(active, /Suppose that .*(?:IsLUB|IsGLB|greatest lower bound)/)
})

test("opening scoped notation does not reinterpret earlier variable types", () => {
  const later = text(`${scopedBounds}
${boundVariables}
open scoped Demo
include h in
example : «IsLUB» s x := h`)
  assert.match(later, /Suppose that x .*is a least upper bound of .* s/)
})

test("a visible identifier prefix shadows the boundedness predicate", () => {
  const bounds = "import Mathlib.Order.Bounds.Basic"
  const signature = "(s : Set ℕ) (h : BddBelow s) : BddAbove s"
  assert.match(text(`${bounds}\nexample (s : Set ℕ) : BddAbove s := by sorry`), /bounded above/)
  for (const notation of [
    'local prefix:100 "BddAbove " => BddBelow',
    'local macro "BddAbove " s:term : term => `(BddBelow $s)',
  ]) {
    const prefix = `${bounds}\n${notation}`
    assert.doesNotMatch(text(`${prefix}\nexample ${signature} := h`), /bounded above/)
    assert.doesNotMatch(
      text(`${prefix}\ntheorem demo ${signature} := h`, `\`\`\`lean\ndemo ${signature}\n\`\`\``),
      /bounded above/,
    )
  }
})

test("quoted identifiers bypass notation but still refer to local parameters", () => {
  const bounds = "import Mathlib.Order.Bounds.Basic"
  const alias = `${bounds}\nlocal notation:max "IsLUB" => IsGLB`
  const signature = "(s : Set ℕ) (a : ℕ) (h : «IsLUB» s a) : «IsLUB» s a := h"
  const local = text(`${alias}\nexample («IsLUB» : Set ℕ → ℕ → Prop) ${signature}`)
  assert.match(local, /\\text\{IsLUB\}\(s, a\)/)
  assert.doesNotMatch(local, /least upper bound|IsGLB/)
  const out = text(`${alias}\nexample ${signature}`)
  assert.match(out, /least upper bound.*\n.*least upper bound/)
  assert.doesNotMatch(out, /IsGLB|greatest lower bound/)
})

test("simple notation keeps its expansion and section parameter", () => {
  const source = `variable (n : ℕ)
local notation "X" => EuclideanSpace ℝ (Fin n)
theorem demo (x : X) : x = x := rfl`
  for (const hover of [undefined, "```lean\ndemo (n : ℕ) (x : X) : x = x\n```"])
    assert.match(
      text(source, hover),
      /n \\in \\mathbb\{N\}.*X := \\mathbb\{R\}\^\{\\text\{Fin\}\(n\)\}/,
    )
})

for (const render of [text, rawAssumptions]) {
  test(`${render.name}: opening scoped notation cannot capture a later variable`, () => {
    const out = render(`namespace Demo
def seed : Nat := 0
scoped notation:max "K" => seed
end Demo
variable (seed : Nat)
open scoped Demo
example : K = 0 := rfl`)
    assert.doesNotMatch(out, /seed\}?\s*\\in\b|K :=/)
  })

  test(`${render.name}: opening scoped notation cannot pick up a replacement alias`, () => {
    const out = render(`namespace Demo
local notation:max "seed" => 0
scoped notation:max "K" => seed
end Demo
variable (other : Nat)
local notation:max "seed" => other
open scoped Demo
example : K = 0 := rfl`)
    assert.doesNotMatch(out, /\bother\b|K :=/)
  })

  test(`${render.name}: a local alias visible at definition retains its dependency`, () => {
    const out = render(`variable (n : Nat)
local notation:max "seed" => n
local notation:max "K" => seed
example : K = K := rfl`)
    assert.match(out, /\bn\s*\\in\b/)
  })
}

test("a later theorem parameter does not capture a local notation target in hover", () => {
  const signature = "(seed : Nat) : K = 0"
  const source = `def seed : Nat := 0
local notation "K" => seed
theorem demo ${signature} := rfl`
  const hover = `\`\`\`lean\ndemo ${signature}\n\`\`\``
  assert.doesNotMatch(text(source, hover), /K :=/)
  const d = parseSource(source)[1]
  assert.equal(typeset(d, hover).display, null)
})

test("ordinary quoted names share local, quantified, section and field bindings", () => {
  const args = "(s : Set Nat) (x : Nat)"
  const predicate = "Set Nat → Nat → Prop"
  for (const source of [
    `example («IsLUB» : ${predicate}) ${args} (h : IsLUB s x) : IsLUB s x := h`,
    `example (IsLUB : ${predicate}) ${args} : «IsLUB» s x := by sorry`,
    `example ${args} : ∀ «IsLUB» : ${predicate}, IsLUB s x := by sorry`,
    `def First.IsLUB : ${predicate} := fun _ _ => True
def Second.«IsLUB» : ${predicate} := fun _ _ => False
open First Second
example ${args} : «IsLUB» s x := by sorry`,
    `structure Demo where
  «IsLUB» : ${predicate}
  s : Set Nat
  x : Nat
  h : IsLUB s x`,
  ]) {
    const out = text(source)
    assert.match(out, /\\text\{IsLUB\}\(s, x\)/)
    assert.doesNotMatch(out, /least upper bound/)
  }
  assert.match(text(`example ${args} : «IsLUB» s x := by sorry`), /least upper bound/)
  assert.doesNotMatch(
    text(`example («IsCompact» : Set Nat → Prop) (s : Set Nat) : IsCompact s := by sorry`),
    /is compact/,
  )
  assert.doesNotMatch(
    text(`variable {«A» : Type} [LinearOrder A]
omit [LinearOrder «A»] in
example (a : A) : a = a := rfl`),
    /linearly ordered/,
  )
  assert.match(
    text(`variable («P» : Nat → Prop)\nexample (x : Nat) : P x := by sorry`),
    /Let P be a predicate/,
  )
  assert.match(
    text(`example («x» : Nat) (h : x = 0) (x : Nat) : «x» = x := rfl`),
    /Suppose that x' = 0\.\nx = x\./,
  )
})

test("only ordinary name components lose quotes in scope keys", () => {
  const signature = "(«A» «a.b» «1» «a b» : Nat) : A = A"
  const [d] = parseSource(`example ${signature} := rfl`)
  assert.deepEqual([...context(d).scope.names.keys()], ["A", "«a.b»", "«1»", "«a b»"])
  assert.equal(d.signature, signature)
})

test("meet and join tests for disjointness require both operations on the same domain", () => {
  const out = text(`example {A : Type} [Lattice A] [BoundedOrder A] (a b : A)
    (ha : IsAtom a) (hb : IsCoatom b) : Disjoint a b ∧ Codisjoint b a := by sorry`)
  assert.match(out, /a lattice with a least element \\bot and a greatest element \\top/)
  assert.match(out, /a .*is an atom.* and b .*is a coatom/)
  assert.match(out, /\(a \\sqcap b = \\bot\) \\land \(b \\sqcup a = \\top\)/)
  for (const source of [
    `example (a b : Set Nat) : Disjoint a b := by sorry`,
    `example {A : Type} [PartialOrder A] [OrderBot A] (a b : A) : Disjoint a b := by sorry`,
    `example {A B : Type} [SemilatticeInf B] [OrderBot A] (a b : A) : Disjoint a b := by sorry`,
    `example {A : Type} [CompleteLattice A] (a b : A) (Disjoint : A → A → Prop) : Disjoint a b := by sorry`,
    `example {A : Type} [CompleteLattice A] (a : A) (b : Nat) : Disjoint a b := by sorry`,
  ])
    assert.doesNotMatch(text(source), /sqcap|sqcup/, source)
})

for (const [predicate, semilattice, bound, equation] of [
  ["Disjoint", "SemilatticeInf", "OrderBot", /a \\sqcap b = \\bot/],
  ["Codisjoint", "SemilatticeSup", "OrderTop", /a \\sqcup b = \\top/],
] as const) {
  test(`${predicate} stays opaque with a competing partial order`, () => {
    const source = `def separated {A : Type} [${semilattice} A] [PartialOrder A] [${bound} A]
    (a b : A) : Prop := ${predicate} a b`
    const single = source.replace(" [PartialOrder A]", "")
    const complete = single.replace(`[${semilattice} A] [${bound} A]`, "[CompleteLattice A]")
    assert.match(text(single), equation)
    assert.match(text(complete), equation)
    for (const ambiguous of [source, source.replace(semilattice, "CompleteLattice")]) {
      const out = text(ambiguous)
      assert.doesNotMatch(out, /sqcap|sqcup/)
      assert.ok(out.includes(`\\text{${predicate}}(a, b)`))
    }
  })
}

test("a local atom definition is checked structurally, including the inner comparison", () => {
  const source = `variable {A : Type} [SemilatticeInf A] [OrderBot A]
def IsAtom (z : A) : Prop := z ≠ ⊥ ∧ ∀ u, u < z → u = ⊥
example (s : Set A) : ∀ t, t ∈ s → IsAtom t := by sorry`
  assert.match(text(source), /\\forall t \\in s,.*t .*is an atom/)
  for (const changed of ["z < u → u = ⊥", "u < z → z = ⊥", "u < u → u = ⊥"])
    assert.doesNotMatch(text(source.replace("u < z → u = ⊥", changed)), /is an atom/)
})

test("IsAtom stays opaque when its definition used a section-local <", () => {
  const out = text(`import Mathlib.Order.BoundedOrder.Basic
namespace Review
variable {A : Type} [PartialOrder A] [OrderBot A]
def reviewNever {T : Type} (_ _ : T) : Prop := False
section
local infix:50 (priority := high) " < " => reviewNever
def IsAtom (a : A) : Prop := a ≠ ⊥ ∧ ∀ b, b < a → b = ⊥
end
example (a : A) (ha : a ≠ ⊥) : IsAtom a :=
  ⟨ha, fun _ h => False.elim h⟩
end Review`)
  assert.match(out, /\\text\{IsAtom\}\(a\)/)
  assert.doesNotMatch(out, /is an atom/)
})

test("IsAtom stays opaque when its definition used a section-local LT instance", () => {
  const out = text(`import Mathlib.Order.BoundedOrder.Basic
namespace Review
section
local instance neverLT {T : Type} : LT T :=
  ⟨fun _ _ => False⟩
def IsAtom {A : Type} [LE A] [OrderBot A] (a : A) : Prop :=
  a ≠ ⊥ ∧ ∀ b, b < a → b = ⊥
end
example {A : Type} [PartialOrder A] [OrderBot A]
    (a : A) (ha : a ≠ ⊥) : IsAtom a :=
  ⟨ha, fun _ h => False.elim h⟩
end Review`)
  assert.match(out, /\\text\{IsAtom\}\(a\)/)
  assert.doesNotMatch(out, /is an atom/)
})

test("a local IsAtom requires the strict relation of the partial order", () => {
  const source = `import Mathlib.Order.BoundedOrder.Basic
namespace Review
variable {A : Type} [PartialOrder A] [OrderBot A] [LT A]
def IsAtom (a : A) : Prop := a ≠ ⊥ ∧ ∀ b, b < a → b = ⊥
example (a : A) : IsAtom a := by sorry
end Review`
  assert.match(text(source.replace(" [LT A]", "")), /a .*is an atom/)
  const out = text(source)
  assert.match(out, /\\text\{IsAtom\}\(a\)/)
  assert.doesNotMatch(out, /is an atom/)
})

test("local extrema compare only nearby points and do not imply feasibility", () => {
  const out = text(`example (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) :
    IsLocalMinOn f S y ∧ IsLocalMax f y := by sorry`)
  assert.match(out, /\(f\(y\) \\le f\(y'\).*for all .*y'\\in S .*near .*y\) \\land/)
  assert.match(out, /\(f\(y\) \\ge f\(y'\).*for all .*y' .*near .*y\)/)
  assert.doesNotMatch(out, /y\s*\\in S|argmin|global/)
  const level = text(`def near (f : ℝ → ℝ) (S : Set ℝ) : Set ℝ :=
    {y | y ∈ S ∧ IsLocalMinOn f S y}`)
  assert.match(level, /y \\in S \\land \(f\(y\) \\le f\(y'\).*near .*y\)/)
  for (const source of [
    `example (f : ℝ → ℝ) (S : Set Nat) (a : ℝ) : IsLocalMinOn f S a := by sorry`,
    `example (f : ℝ → ℝ) (S : Set ℝ) (a : Nat) : IsLocalMinOn f S a := by sorry`,
    `example (IsLocalMinOn : (ℝ → ℝ) → Set ℝ → ℝ → Prop) (f : ℝ → ℝ) (S : Set ℝ) (a : ℝ) : IsLocalMinOn f S a := by sorry`,
  ])
    assert.doesNotMatch(text(source), /near/, source)
})

test("interval domains use the set namespace and preserve both endpoints", () => {
  const source = `example (f : ℝ → ℝ) (a b : ℝ) :
    IsLocalMinOn f (Icc a b) a ∧ IsGreatest (Set.Ioc a b) b := by sorry`
  const out = text(`open Set Filter Function\n${source}`)
  assert.match(out, /y\\in \[a, b\] .*near .*a/)
  assert.match(out, /b .*is a greatest element of .*\(a, b\]/)
  for (const prefix of [
    "",
    "open Set Finset",
    "open Set\nnamespace Finset",
    "open Set hiding Icc",
    "open Set\ndef Icc (a b : ℝ) : Set ℝ := ∅",
  ])
    assert.match(text(`${prefix}\n${source}`), /IsLocalMinOn.*Icc/)
  assert.match(text(`open Set\n${source.replace("a b : ℝ", "a : ℝ) (b : ℕ")}`), /IsLocalMinOn.*Icc/)
})

const localCompact = `namespace ReviewOuter.ReviewInner
def IsCompact (s : Set Nat) : Prop := True
end ReviewOuter.ReviewInner`

test("a relative open exposes a local IsCompact under its unqualified name", () => {
  const out = text(`import Mathlib.Data.Set.Basic
${localCompact}
open ReviewOuter
open ReviewInner
example (s : Set Nat) : IsCompact s := trivial`)
  assert.match(out, /\\text\{IsCompact\}\(s\)/)
  assert.doesNotMatch(out, /is compact/)
})

test("opening an unrelated namespace with the same suffix preserves builtin IsCompact", () => {
  const out = text(`import Mathlib.Topology.Compactness.Compact
${localCompact}
def Other.ReviewInner.marker : Nat := 0
open Other
open ReviewInner
example {α : Type} [TopologicalSpace α] (s : Set α) (h : IsCompact s) : IsCompact s := h`)
  assert.match(out, /\ns .*is compact/)
})

const reviewCompact = `namespace Review
def IsCompact (_s : Set Nat) : Prop := True
end Review`

for (const [scope, commands] of [
  ["root", "export Review (IsCompact)"],
  ["later opened", "namespace Public\nexport Review (IsCompact)\nend Public\nopen Public"],
]) {
  test(`a ${scope} namespace export exposes a local IsCompact`, () => {
    const out = text(`import Mathlib.Data.Set.Basic
${reviewCompact}
${commands}
example (s : Set Nat) : IsCompact s := trivial`)
    assert.match(out, /\\text\{IsCompact\}\(s\)/)
    assert.doesNotMatch(out, /is compact/)
  })
}

test("renaming an imported predicate to IsCompact keeps it opaque", () => {
  const out = text(`import Mathlib.Data.Set.Basic
open Set renaming Nonempty → IsCompact
example (s : Set Nat) (h : s.Nonempty) : IsCompact s := h`)
  assert.match(out, /\\text\{IsCompact\}\(s\)/)
  assert.doesNotMatch(out, /is compact/)
})

test("an export in an unrelated namespace preserves builtin IsCompact", () => {
  const out = text(`import Mathlib.Topology.Compactness.Compact
${reviewCompact}
namespace Unrelated
export Review (IsCompact)
end Unrelated
example {α : Type} [TopologicalSpace α] (s : Set α) (h : IsCompact s) : IsCompact s := h`)
  assert.match(out, /\ns .*is compact/)
})

test("compact sublevels and semicontinuity keep the exact sets", () => {
  const out =
    text(`example (f : ℝ → ℝ) (S T : Set ℝ) (h : IsClosed S) (k : LowerSemicontinuousOn f T) :
    IsCompact {x ∈ S | f x ≤ 0} := by sorry`)
  assert.match(out, /S .*is closed.* and f .*is lower semicontinuous on .*T/)
  assert.match(out, /x \\in S.*f\(x\) \\le 0.*is compact/)
})

test("universally quantified claims read the statement, not their equation proofs", () => {
  for (const kind of ["theorem", "lemma"]) {
    const source = `${kind} p : ∀ n : Nat, n = n
  | 0 => rfl
  | n + 1 => rfl`
    const statement = text(source)
    assert.match(statement, /\\forall n \\in \\mathbb\{N\},.*n = n\./)
    assert.equal(text(source.replace("n + 1 => rfl", "n + 1 => False.elim bogus")), statement)
  }
})

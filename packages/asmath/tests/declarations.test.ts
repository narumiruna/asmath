import assert from "node:assert/strict"
import test from "node:test"
import katex from "katex"
import { declaration, equalValues, isMinimizerSet, minimizer } from "../src/declarations.ts"
import { typeset } from "../src/math.ts"
import { type Declaration, parseSource } from "../src/source.ts"
import { statementBlocks } from "../src/statements.ts"

function text(d: Declaration, hover?: string) {
  const blocks = statementBlocks(d, hover)
  assert.ok(blocks, d.name)
  function check(s: string) {
    katex.renderToString(s, { throwOnError: true, strict: "error", trust: false })
    return s
  }
  return blocks
    .map((b) => {
      if ("display" in b) return check(b.display)
      assert.ok("paragraph" in b)
      return b.paragraph.map((r) => (typeof r === "string" ? r : check(r.math))).join("")
    })
    .join("\n")
}

const feasible = `variable {X : Type*}
def best (f : X → ℝ) (S : Set X) : Set X := {x | x ∈ S ∧ IsMinOn f S x}`
const theorem = `theorem shared {f : X → ℝ} {S : Set X} {x y : X}
  (hx : x ∈ best f S) (hy : y ∈ best f S) : f x = f y := by sorry`

test("a definition introduces global minimizers; both hypotheses and the values survive renaming", () => {
  const [d, t, e] = parseSource(`${feasible}\n${theorem}
example : (0 : ℝ) ∈ best (fun x => x ^ 2) Set.univ := by sorry`)
  const def = declaration(d)
  assert.ok(def && minimizer(def))
  assert.deepEqual(
    declaration(t)?.bindings.map((b) => b.name),
    ["X", "f", "S", "x", "y", "hx", "hy"],
  )
  assert.ok(isMinimizerSet(t, "best"))
  assert.deepEqual(declaration(e)?.bindings, [])
  assert.match(
    text(d),
    /global minimizers.*\n.*argmin.*x\\in S.*f\(x\)\\le f\(y\).*for all .*y\\in S/,
  )
  const claim = text(t)
  assert.match(claim, /x \\in .*argmin.* and y \\in .*argmin/)
  assert.match(claim, /same value: f\(x\) = f\(y\)/)
  assert.doesNotMatch(claim, /hx|hy|Type|IsMinOn|x = y/)
  const example = text(e)
  assert.match(example, /function.*mathbb\{R\}.*f\(x\) = x \^\{2\}.*global minimum at x = 0/)
  assert.doesNotMatch(example, /X|Set.univ|unique/)
})

test("the global interpretation requires a resolved definition and the matching bindings", () => {
  for (const changed of [
    feasible.replace("x ∈ S ∧ ", ""),
    feasible.replace("IsMinOn", "IsMaxOn"),
    feasible.replace("f S x", "f S y"),
    feasible.replace("{x |", "{x ∈ T |"),
    feasible.replace("IsMinOn f S x", "∀ y ∈ S, f y ≤ f x"),
    `def IsMinOn (f S x : ℕ) := True\n${feasible}`,
    `local notation "IsMinOn" => IsMaxOn\n${feasible}`,
  ]) {
    const [t] = parseSource(`${changed}\n${theorem}`).slice(-1)
    assert.equal(isMinimizerSet(t, "best"), false)
    assert.doesNotMatch(text(t), /argmin|global minimizer/)
  }
  const [d] = parseSource(feasible.replace("x ∈ S ∧ ", ""))
  assert.match(text(d), /\\forall .*f\(x\) \\le f\(y\)/)
  assert.doesNotMatch(text(d), /x\s*\\in S|argmin/)
  for (const positive of [
    feasible.replace("x | x ∈ S ∧", "x ∈ S |"),
    feasible.replace("IsMinOn f S x", "∀ y ∈ S, f x ≤ f y"),
  ]) {
    const [, t] = parseSource(`${positive}\n${theorem}`)
    assert.ok(isMinimizerSet(t, "best"))
    assert.match(text(t), /same value/)
  }
  for (const change of [
    theorem.replace("f x = f y", "x = y"),
    theorem.replace("{S :", "{S T :").replace("y ∈ best f S", "y ∈ best f T"),
    theorem.replace("(hy : y", "(hy : x"),
  ]) {
    const [, t] = parseSource(`${feasible}\n${change}`)
    const claim = declaration(t)
    assert.ok(claim && !equalValues(claim))
    assert.doesNotMatch(text(t), /same value/)
  }
})

test("an inferred binder can refer to local notation with earlier parameters", () => {
  const [d] = parseSource(`variable {ι H : Type*}
local notation "X" => EuclideanSpace ℝ ι
variable (A : X →L[ℝ] H)
theorem sample : A = A := by rfl`)
  const hover = "```lean\nsample {ι H : Type u} (A : X →L[ℝ] H) : A = A\n```"
  const rendered = text(d, hover)
  assert.match(rendered, /X := \\mathbb\{R\}\^\{ι\}.*A : X .*cont\. linear.* H/)
  assert.doesNotMatch(rendered, /\\to L\(/)
})

test("a quoted forall parameter is an identifier at its declaration and both uses", () => {
  const [d] = parseSource("example («forall» : Nat) : «forall» = «forall» := rfl")
  const rendered = text(d)
  assert.doesNotMatch(rendered, /\\forall/)
  assert.match(rendered, /Let (\\text\{forall\}) \\in \\mathbb\{N\}\.\n\1 = \1\./)
})

test("only the real quantifier renders as forall beside a nested quoted binder", () => {
  const [d] = parseSource(
    "example : forall n : Nat, ∃ «forall» : Nat, «forall» = n := fun n => ⟨n, rfl⟩",
  )
  const rendered = text(d)
  assert.equal(rendered.match(/\\forall/g)?.length, 1)
  assert.match(
    rendered,
    /^\\forall n .*\\exists (\\text\{forall\}) \\in \\mathbb\{N\},\\, \1 = n\./,
  )
})

test("quoted fields keep their lookup identities without becoming operators or types", () => {
  const [d] = parseSource(`structure Box where
  «forall» : Real
  «Real» : Real
  same : «forall» = Real`)
  const record = declaration(d)?.content
  assert.ok(record?.kind === "record")
  const [first, second, proof] = record.fields.map((field) => field.binding)
  assert.ok(first && second && proof?.type?.kind === "binary")
  const { left, right } = proof.type
  assert.ok(left.kind === "ref" && right.kind === "ref")
  assert.equal(left.binding, first)
  assert.equal(right.binding, second)
  const rendered = text(d)
  assert.doesNotMatch(rendered, /\\forall/)
  assert.match(
    rendered,
    /(\\text\{forall\}) \\in \\mathbb\{R\}.*(\\text\{Real'?\}) \\in \\mathbb\{R\}.*\1 = \2/s,
  )
})

test("a quoted field projection is not an application of a quantifier", () => {
  const [, d] = parseSource(`structure Box where
  «forall» : Nat
example (b : Box) : b.«forall» = b.«forall» := rfl`)
  const out = text(d)
  assert.doesNotMatch(out, /\\forall/)
  assert.match(out, /\\text\{b\.\} \\text\{forall\} = \\text\{b\.\} \\text\{forall\}/)
})

test("a quoted field projection is not split into two function arguments", () => {
  const [, d] = parseSource(`structure Box where
  «forall» : Nat
example (b : Box) (f : Nat → Nat) : f b.«forall» = (f b.«forall») := rfl`)
  assert.match(text(d), /(f \\text\{b\.\} \\text\{forall\}) = \\left\( \1 \\right\)/)
})

test("a universe annotation does not prevent structured application", () => {
  const [d] = parseSource(`universe u v
example (α : Type v) (x : ULift.{u,v} α) : x = x := rfl`)
  assert.equal(declaration(d)?.bindings[1].type?.kind, "apply")
})

test("ordinary mathematical symbols keep their established display", () => {
  const [angle, neighborhoods] = parseSource(`example : Real.sin π = Real.sin π := rfl
example (x : ℝ) : 𝓝 x = 𝓝 x := rfl`)
  assert.match(text(angle), /\\sin\(\\pi\) = \\sin\(\\pi\)/)
  assert.match(
    text(neighborhoods),
    /x \\in \\mathbb\{R\}.*\\mathcal\{N\}\(x\) = \\mathcal\{N\}\(x\)/s,
  )
})

const zeroNotation = `local notation:max "K" => (0 : Nat)`

test("a quoted existential binder does not capture local notation", () => {
  const [d] = parseSource(`${zeroNotation}
example : ∃ «K» : Nat, «K» ≠ K := ⟨1, by decide⟩`)
  assert.match(text(d), /K' := 0.*\n\\exists K \\in .*K \\ne K'\./)
})

test("a quoted lambda binder stays distinct from local notation", () => {
  const [d] = parseSource(`${zeroNotation}
def positive : Nat → Prop := fun «K» => «K» ≠ K`)
  assert.match(text(d), /K' := 0.*K \\mapsto K \\ne K'\./s)
})

test("a quoted set-builder binder stays distinct from local notation", () => {
  const [d] = parseSource(`${zeroNotation}
def nonzero : Set Nat := {«K» | «K» ≠ K}`)
  assert.match(text(d), /K' := 0.*\\\{K\\mid K \\ne K'\\right/s)
})

test("renamed notation skips a prime already used by a nested binder", () => {
  const [d] = parseSource(`${zeroNotation}
example : ∃ K' : Nat, ∃ «K» : Nat, «K» ≠ K ∧ «K» > K' := ⟨0, 1, by decide⟩`)
  assert.match(text(d), /K'' := 0.*\n\\exists K' .*\\exists K .*K \\ne K'' \\land K > K'\./)
})

const opaqueZero = `notation "K" => (0 : Nat)`

test("opaque notation keeps its spelling beside a quoted existential, lambda or set binder", () => {
  const [claim, predicate, set] = parseSource(`${opaqueZero}
example : ∃ «K» : Nat, «K» ≠ K := ⟨1, by decide⟩
def K' : Nat → Prop := fun «K» => «K» ≠ K
def nonzero : Set Nat := {«K» | «K» ≠ K}`)
  assert.match(text(claim), /\\exists K' \\in .*K' \\ne K\./)
  assert.match(text(predicate), /K' := K'' \\mapsto K'' \\ne K\./)
  assert.match(text(set), /\\\{K'\\mid K' \\ne K\\right/)
})

test("renaming for opaque notation reserves outer, nested and free names", () => {
  const [outer, , claim] = parseSource(`${opaqueZero}
example («K» : Nat) (h : «K» ≠ K) : «K» ≠ K := h
def K' : Nat := 0
example (K'' : Nat) : ∃ K''' : Nat, ∃ «K» : Nat, «K» ≠ K ∧ «K» > K' :=
  ⟨0, 1, by decide⟩`)
  assert.match(text(outer), /Let K' .*Suppose that K' \\ne K\.\nK' \\ne K\./s)
  assert.match(text(claim), /\\exists K''' .*\\exists K'''' .*K'''' \\ne K \\land K'''' > K'\./)
})

test("opaque notation cannot be disambiguated by renaming a global or a raw reference", () => {
  const [, global, reversed, raw] = parseSource(`def K : Nat := 1
${opaqueZero}
example : «K» ≠ K := by decide
example : K ≠ «K» := by decide
example : ∃ «K» : Nat, «K» + K ≠ K := ⟨1, by decide⟩`)
  for (const d of [global, reversed, raw]) {
    assert.equal(statementBlocks(d), undefined)
    assert.equal(typeset(d).display, null)
  }
})

test("opaque notation does not rename an identifier when only one spelling occurs", () => {
  const [quoted, ordinary] = parseSource(`${opaqueZero}
example : ∃ «K» : Nat, «K» = «K» := ⟨1, rfl⟩
example : K = 0 := rfl`)
  assert.match(text(quoted), /\\exists K \\in .*K = K\./)
  assert.equal(text(ordinary), "K = 0.")
})

test("a parameter moved out of ∀ by hover has just one binder", () => {
  for (const source of ["∀ n, n = n", "∀ n, (n - 1) ≤ n", "∀ (n : ℕ), (n - 1) ≤ n"]) {
    const [d] = parseSource(`lemma claim : ${source} := by sorry`)
    const target = source.split(", ")[1]
    const rendered = text(d, `\`\`\`lean\nclaim (n : ℕ) : ${target}\n\`\`\``)
    assert.match(rendered, /^\\forall n \\in \\mathbb\{N\},/, source)
  }
  const [shadow] = parseSource("lemma both (n : ℕ) : ∀ n : ℕ, n = n := by sorry")
  const declaration = text(shadow, "```lean\nboth (n : ℕ) : ∀ n : ℕ, n = n\n```")
  assert.match(declaration, /^Let n .*\\forall n/s)
})

test("hover adds inferred binders without erasing the notation in the definition", () => {
  const [d] = parseSource(`local notation "IsMinOn" => IsMaxOn\n${feasible}`)
  const signature = "```lean\nbest {X : Type} (f : X → ℝ) (S : Set X) : Set X\n```"
  for (const hover of [undefined, signature]) {
    const output = text(d, hover)
    assert.doesNotMatch(output, /argmin|global minimizers/)
    assert.match(output, /IsMaxOn/)
  }
})

test("expanded quantifiers and set predicates are grouped inside other conditions", () => {
  for (const extreme of ["IsMinOn", "IsMaxOn"]) {
    const [d] = parseSource(feasible.replace("x ∈ S ∧ IsMinOn f S x", `${extreme} f S x ∧ x ∈ S`))
    assert.match(text(d), /\(\\forall y\\in S,.*f\(y\)\) \\land x \\in S/)
  }
  const [mapped] = parseSource(
    "example (S : Set ℝ) (a : ℝ) : IsMinOn (fun t => t ^ 2) S a := by sorry",
  )
  assert.match(text(mapped), /\(t \\mapsto t \^\{2\}\)\(a\)/)
  const [d] = parseSource("example (S : Set ℝ) : S.Nonempty = Set.Nonempty S := by rfl")
  assert.match(text(d), /\(S \\ne \\emptyset\) = \(S \\ne \\emptyset\)/)
})

test("bundled functions keep their names while continuity is a condition", () => {
  const [d] = parseSource(
    "example (f : ContinuousMap ℝ ℝ) (x : ℝ) (h : Continuous f) : f x = f x := by rfl",
  )
  const output = text(d)
  assert.match(
    output,
    /Let f \\in .*ContinuousMap.*\nSuppose that .*Continuous\}\(f\).*\nf\(x\) = f\(x\)/,
  )
})

test("aliases avoid capturing free constants and projections keep their original receiver", () => {
  const [, , alias, withProjection] = parseSource(`def x : Nat := 1
def BelowAll (n : Nat) : Prop := ∀ x : Nat, n ≤ x
abbrev AllSmall : Prop := BelowAll x
example (S : Set Nat) (h : S.Nonempty) (S : Set Nat) : S = S := rfl`)
  assert.match(text(alias), /\\forall x' \\in \\mathbb\{N\},.*x \\le x'/)
  assert.match(text(withProjection), /Suppose that S' \\ne \\emptyset\.\nS = S\./)
})

test("expanded aliases and fields reserve their own bound names for comparisons", () => {
  const [original, alias, record, renamed] =
    parseSource(`def AllMin (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ y ∈ S, IsMinOn f S y
abbrev EveryMin (f : ℝ → ℝ) (S : Set ℝ) : Prop := AllMin f S
structure Bound (f : ℝ → ℝ) (S : Set ℝ) where
  law : ∀ y ∈ S, IsMinOn f S y
abbrev Renamed (y : ℝ → ℝ) (S : Set ℝ) : Prop := AllMin y S`)
  for (const d of [original, alias, record])
    assert.match(text(d), /\\forall y \\in S,.*\\forall y'\\in S,.*f\(y\) \\le f\(y'\)/)
  assert.match(text(renamed), /\\forall y' \\in S,.*\\forall y''\\in S,.*y\(y'\) \\le y\(y''\)/)
})

test("shadowed parameters stay distinct from inner quantifiers and free constants", () => {
  const [nested, , constant] = parseSource(`example (x : Nat) (h : ∀ x' : Nat, x = x') (x : Nat) :
    0 = 1 := (h 0).symm.trans (h 1)
def x' : Nat := 1
example (x : Nat) (h : x = x') (x : Nat) : x = x := rfl`)
  assert.match(text(nested), /Let x'' .*Suppose that \\forall x' .*x'' = x'\.\n0 = 1\./s)
  assert.match(text(constant), /Let x'' .*Suppose that x'' = x'\.\nx = x\./s)
})

test("proof arguments are introduced only when the statement actually names them", () => {
  const [limited, use, dependent, unused] =
    parseSource(`def limited (n : Nat) (h : n ≤ 5) : Nat := n
example (n : Nat) (hp : n ≤ 5) : limited n hp = n := rfl
def element (n : Nat) {h : n < 5} : Fin 5 := ⟨n, h⟩
example (n : Nat) (hp : n ≤ 5) : n ≤ 5 := hp`)
  assert.match(text(limited), /h be a proof of n \\le 5.*limited\}\(n, h\) := n/s)
  assert.match(text(use), /\\text\{hp\} be a proof of n \\le 5.*limited\}\(n, \\text\{hp\}\) = n/s)
  assert.match(text(dependent), /h be a proof of n < 5.*n , h/s)
  assert.doesNotMatch(text(unused), /hp|proof of/)
})

test("a parameter cannot capture a global in an earlier assumption", () => {
  const [, plain, projected] = parseSource(`def x : Nat := 0
example (a : Nat) (ha : a = x) (x : Nat) : a = 0 := by exact ha
example (a : Nat) (ha : a = x.succ) (x : Nat) : x = x := rfl`)
  assert.match(text(plain), /and x' \\in .*Suppose that a = x\.\na = 0\./s)
  assert.match(text(projected), /and x' \\in .*x\.succ.*\nx' = x'\./s)
})

test("the argument of a minimum is not bound by the lambda in its objective", () => {
  const [, , d] = parseSource(`${feasible}
def x : ℝ := -1
example : (x + 1 : ℝ) ∈ best (fun x => x ^ 2) Set.univ := by sorry`)
  assert.match(text(d), /x \\mapsto x \^\{2\}.*global minimum at x \+ 1/)
  assert.doesNotMatch(text(d), /x = x \+ 1/)
  for (const source of [
    `${feasible}\nexample : (0 : ℝ) ∈ best (fun z : ℂ => 0) Set.univ := by sorry`,
    `${feasible.replaceAll("X", "ℂ").split("\n")[1]}\nexample : (0 : ℝ) ∈ best (fun z => 0) Set.univ := by sorry`,
  ]) {
    const [, complex] = parseSource(source)
    assert.doesNotMatch(text(complex), /The function|global minimum at/)
  }
})

test("an alias keeps the call when a projected global would be captured", () => {
  const [, , unsafe, safe] = parseSource(`def p : Nat × Nat := (0, 1)
def SameFirst (q : Nat × Nat) : Prop := q.1 = p.1
abbrev FirstZero (p : Nat × Nat) : Prop := SameFirst p
abbrev SameAsGlobal (r : Nat × Nat) : Prop := SameFirst r`)
  assert.match(text(unsafe), /SameFirst\}\(p\)/)
  assert.match(text(safe), /\{r\}_\{1\} = \{p\}_\{1\}/)
})

test("only applied set predicates and known set projections mean nonemptiness", () => {
  const [predicate, , other, set] = parseSource(`def hasPoints : Set Nat → Prop := Set.Nonempty
structure Bag where
  Nonempty : Prop
example (s : Bag) : s.Nonempty = (s).Nonempty := rfl
example (s : Set Nat) : (s).Nonempty = Set.Nonempty s := rfl`)
  assert.match(text(predicate), /:= \\text\{Set.Nonempty\}/)
  assert.match(text(other), /s\.Nonempty/)
  assert.doesNotMatch(text(other), /emptyset/)
  const [unknown] = parseSource("example (n : Nat) (h : Even n) : Even n := h")
  assert.doesNotMatch(text(unknown), /h \\in/)
  assert.match(text(set), /\(s \\ne \\emptyset\) = \(s \\ne \\emptyset\)/)
})

test("grouping a negation does not change an assumption into a typed object", () => {
  for (const condition of ["¬ P", "(¬ P)", "((¬ P))"]) {
    const [d] = parseSource(`example (P : Prop) (h : ${condition}) : ¬ P := h`)
    assert.match(text(d), /Suppose that .*\\neg P/)
    assert.doesNotMatch(text(d), /h \\in/)
  }
})

test("conditional branches are not function arguments", () => {
  const [d] = parseSource("def indicator (n : Nat) := if n = 0 then 1 else 2")
  const value = declaration(d)?.content
  assert.ok(value?.kind === "definition" && value.value.kind === "raw")
  assert.match(text(d), /\\text\{if\} n = 0 \\text\{then\} 1 \\text\{else\} 2/)
  const [nested] = parseSource(`example (n : Nat) :
    ((if n = 0 then True else False) ∧ False) ↔ False := by simp`)
  assert.match(text(nested), /\\left\( .*else\} \\text\{False\} \\right\) \\land/)
})

test("namespace, binder shadowing, and aliases determine the identity used for later claims", () => {
  const ds = parseSource(`namespace Good\n${feasible}\nend Good
namespace Other
def best (f : ℝ → ℝ) (S : Set ℝ) := S
end Other
open Good Other
example : True := trivial`)
  assert.equal(isMinimizerSet(ds[2], "best"), false)
  assert.ok(isMinimizerSet(ds[2], "Good.best"))
  assert.equal(isMinimizerSet(ds[2], "Other.best"), false)
  const [, alias, t, shadow] = parseSource(`${feasible}
abbrev same (g : X → ℝ) (T : Set X) := best g T
${theorem.replaceAll("best", "same")}
example (best : ℕ → ℕ) : best 0 = 0 := by sorry`)
  assert.match(text(alias), /argmin/)
  assert.ok(isMinimizerSet(t, "same"))
  assert.equal(isMinimizerSet(shadow, "best"), false)
})

test("only dependent variables, inherited instances and explicitly included conditions appear", () => {
  const [d, omit, note] =
    parseSource(`variable {α β : Type u} [LinearOrder α] [LinearOrder β] {a b c d : α}
variable (h : a < b)
include h in
lemma bound : a ≤ b := by sorry
omit [LinearOrder α] in
lemma self : a = a := rfl
local notation "V" => Set β
example (s : V) : s = s := rfl`)
  assert.deepEqual(
    declaration(d)?.bindings.map((b) => b.name),
    ["α", "", "a", "b", "h"],
  )
  assert.match(text(d), /linearly ordered set.*a, b \\in α.*\nSuppose that a < b/)
  assert.doesNotMatch(text(omit), /linearly ordered|β|Suppose/)
  assert.match(text(note), /β.*V := .*β.*s \\in V/)
  const [claim] = parseSource(
    `lemma dist (a b c : α) : max a (min b c) = min (max a b) (max a c) := by sorry`,
  )
  const hover = "```lean\ndist.{u} {α : Type u} [LinearOrder α] (a b c : α) : …\n```"
  const result = text(claim, hover)
  assert.match(result, /linearly ordered set.*a, b, c \\in α/)
  assert.match(result, /\\max.*\\min.* = \\min.*\\max.*\\max/)
})

test("monotonicity keeps the actual domain, order direction, and membership assumptions", () => {
  const variables = `variable {α β : Type w} [LinearOrder α] [LinearOrder β]
variable {g : α → β} {T : Set α} {u v : α}`
  for (const [property, direction] of [
    ["Monotone", "nondecreasing"],
    ["Antitone", "nonincreasing"],
  ]) {
    const [local, global] = parseSource(`${variables}
theorem sample (h : ${property}On g T) (hu : u ∈ T) (hv : v ∈ T) : g u = g u := rfl
example (h : ${property} g) : g u = g u := rfl`)
    const expected = `Suppose that g is ${direction} on T, u \\in T, and v \\in T.`
    assert.ok(text(local).includes(expected))
    const hover = `\`\`\`lean\nsample {α β : Type w} [LinearOrder α] [LinearOrder β] {g : α → β} {T : Set α} {u v : α} (h : ${property}On g T) (hu : u ∈ T) (hv : v ∈ T) : g u = g u\n\`\`\``
    assert.ok(text(local, hover).includes(expected))
    assert.ok(text(global).includes(`Suppose that g is ${direction} on α.`))
  }
})

test("an overloaded name, shadowed function, or different set type cannot justify monotonicity", () => {
  const s = "example (f : ℕ → ℕ) (s : Set ℕ) (h : MonotoneOn f s) : True := trivial"
  for (const change of [
    `def MonotoneOn (g : ℕ → ℕ) (s : Set ℕ) := False\n${s}`,
    `local notation "MonotoneOn" => AntitoneOn\n${s}`,
    s.replace("(h :", "(MonotoneOn : (ℕ → ℕ) → Set ℕ → Prop) (h :"),
    s.replace("(h :", "(f : ℕ) (h :"),
    s.replace("Set ℕ", "Set ℝ"),
    s.replace("f s)", "f)"),
  ]) {
    const d = parseSource(change).at(-1)
    assert.ok(d)
    assert.doesNotMatch(text(d), /nondecreasing|nonincreasing/)
  }
  const [d] = parseSource(s.replace(": True", "(f : ℕ) : True"))
  assert.match(text(d), /Suppose that f' is nondecreasing on s/)
})

test("referenced instances keep their names even when the class also describes the space", () => {
  const [named, order, unused] = parseSource(`example (α : Type) [i : Inhabited α] (x : α)
    (h : x = i.default) : x = i.default := h
example (α : Type) [i : LT α] (x y : α) (h : i.lt x y) : i.lt x y := h
example (α : Type) [i : LT α] (x : α) : x = x := rfl`)
  assert.match(text(named), /i : .*Inhabited.*Suppose that x = .*i\.default/s)
  assert.match(text(order), /with a relation <.*i : .*LT.*i\.lt/s)
  assert.match(text(unused), /with a relation </)
  assert.doesNotMatch(text(unused), /i :|LT/)
})

test("local shadowing does not move an assumption or erase a set restriction", () => {
  const [shadow, member, hilbert] = parseSource(`example (x : ℕ) (h : x < 5) (x : ℝ) : x = x := rfl
example (S : Set ℝ) (x : ℝ) : x ∈ {x ∈ S | x < 5} := by sorry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
lemma smooth (f : H → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f) : f = f := rfl`)
  assert.match(
    text(shadow),
    /x' \\in \\mathbb\{N\}.*x \\in \\mathbb\{R\}.*\nSuppose that x' < 5.*\nx = x/,
  )
  assert.match(text(member), /x \\in .*x \\in S.*x < 5/)
  const output = text(hilbert)
  assert.match(output, /real Hilbert space.*L \\in \\mathbb\{R\}_\{\\ge 0\}/)
  assert.match(output, /Suppose that .*LipschitzWith/)
  assert.doesNotMatch(output, /hL/)
})

test("simultaneous substitution preserves composition order and avoids capturing caller arguments", () => {
  const [, right, renamed, shadow] = parseSource(`namespace Set
variable {α : Type u} {β : Type v}
def LeftInvOn (g : β → α) (f : α → β) (s : Set α) : Prop := ∀ ⦃x⦄, x ∈ s → g (f x) = x
abbrev RightInvOn (g : β → α) (f : α → β) (t : Set β) : Prop := LeftInvOn f g t
abbrev Flip (g : β → α) (x : α → β) (t : Set β) : Prop := LeftInvOn x g t
abbrev Other (LeftInvOn : α → Prop) (a : α) : Prop := LeftInvOn a`)
  assert.match(text(right), /\\forall x \\in t,\\, f\(g\(x\)\) = x/)
  assert.doesNotMatch(text(right), /LeftInvOn|g\(f\(x/)
  assert.match(text(renamed), /\\forall x' \\in t,\\, x\(g\(x'\)\) = x'/)
  assert.doesNotMatch(text(shadow), /\\forall/)
})

test("records distinguish global names from later fields and introduce referenced proofs in order", () => {
  const [, counter, , bounded] = parseSource(`def x : Nat := 0
structure Counter where
  a : Nat
  initial : a = x
  x : Nat
  different : a ≠ x
def limited (n : Nat) (h : n ≤ 5) : Nat := n
structure Bounded where
  n : Nat
  h : n ≤ 5
  value : Nat
  agrees : value = limited n h`)
  assert.match(text(counter), /a = x\.\n.*x' \\in .*\nWe require a \\ne x'\./)
  assert.doesNotMatch(text(counter), /initial|different/)
  assert.match(text(bounded), /n \\in .*proof h of n \\le 5.*value.*limited\}\(n, h\)/s)
  assert.doesNotMatch(text(bounded), /agrees/)
})

test("record components, inherited data and required properties are separate", () => {
  const [state, property, record, mixed] = parseSource(`structure State (X Z Y : Type*) where
  x : X
  z : Z
  y : Y
class Above (α : Type*) [LT α] : Prop where
  exists_gt (a : α) : ∃ b, a < b
class Value (X : Type*) where
  val : X
structure Count extends Value ℕ where
  n : ℕ
  positive : 0 < n`)
  assert.match(text(state), /components.*x \\in X.*z \\in Z.*y \\in Y/)
  assert.match(
    text(property),
    /relation <.*condition .*Above.*For every a \\in α, there is some b such that a < b/s,
  )
  assert.match(text(record), /components.*val.*\\in X/)
  assert.match(text(mixed), /inherits.*Value.*\nThe components.*n \\in.*\nWe require 0 < n/)
  const bad = {
    ...state,
    fields: [{ name: "", type: "", position: { line: 2, character: 4 }, unsupported: true }],
  }
  assert.ok(
    statementBlocks(bad)?.some((b) => "missing" in b && b.missing === 3 && b.character === 4),
  )
})

test("an extended-real infimum need not be attained and a proper function need not be finite everywhere", () => {
  const [inf, domain, proper] = parseSource(`variable {α : Type*}
def value (f : α → ℝ) (S : Set α) : EReal := ⨅ x ∈ S, (f x : EReal)
def domain (g : α → EReal) : Set α := {x | g x ≠ ⊤}
structure Proper (g : α → EReal) : Prop where
  ne_bot : ∀ x, g x ≠ ⊥
  nonempty : (domain g).Nonempty`)
  assert.match(text(inf), /infimum.*extended real.*\n.*\\inf_\{x \\in S\} f\(x\)/)
  assert.doesNotMatch(text(inf), /minimum|attain/)
  assert.match(text(domain), /effective domain.*\n.*g\(x\)\\ne \+\\infty/)
  assert.match(
    text(proper),
    /For every x.*g\(x\) \\ne -\\infty.*\n.*effective domain must be nonempty/,
  )
  assert.doesNotMatch(text(proper), /everywhere|finite/)
})

test("quantifier order, constraints and operations are preserved before formatting", () => {
  const [all, some, a, b, both] = parseSource(`example : ∀ a, ∃ b, a < b := by sorry
example : ∃ a, ∀ b, a ≤ b := by sorry
example : a • b = c := by sorry
example : a * b = c := by sorry
example : ∀ x ∈ S, x ∈ T → P x := by sorry`)
  assert.match(text(all), /\\forall a.*\\exists b.*a < b/)
  assert.match(text(some), /\\exists a.*\\forall b.*a \\le b/)
  assert.match(text(both), /x \\in S.*x \\in T.*P\(x\)/)
  assert.notDeepEqual(declaration(a)?.content, declaration(b)?.content)
  assert.deepEqual(text(a), text(b))
})

test("unsupported fragments fall back; escaped identifiers cannot introduce TeX commands", () => {
  const [literal, letBinding, projection] =
    parseSource(String.raw`def «a_\href{foo}» := "\href{url}{text}"
example : let n := 1
  n = 1 := by rfl
theorem proj (x y : WithLp 2 (ℝ × E)) : coneProjection (secondOrderCone E) (x - y) = x := by sorry`)
  assert.doesNotMatch(text(literal), /\\href/)
  assert.equal(statementBlocks(letBinding), undefined)
  assert.equal(statementBlocks(projection), undefined)
  assert.match(typeset(projection).display ?? "", /\\Pi_\{K_\{E\}/)
})

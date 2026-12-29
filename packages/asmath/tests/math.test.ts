import assert from "node:assert/strict"
import test from "node:test"
import katex from "katex"
import { formula, parts, relation, render, typeset } from "../src/math.ts"
import { leanBlock, parseSource } from "../src/source.ts"
import { statementBlocks } from "../src/statements.ts"

function check(tex: string | null) {
  assert.ok(tex)
  katex.renderToString(tex, { displayMode: true, strict: "error" })
  return tex
}

test("a partial Lean fence is live; prose and other languages stay out", () => {
  assert.equal(leanBlock("```ts\ntheorem\n```"), undefined)
  assert.equal(leanBlock("```lean\n1\n```\n```lean4\n∀ x ∈ K,"), "∀ x ∈ K,")
  assert.equal(leanBlock("~~~lean\r\n⟪x, y⟫\r\n~~~\nignore"), "⟪x, y⟫")
  assert.equal(formula("⟪x, "), null)
  assert.equal(
    check(formula("∀ x ∈ K, ⟪x, y⟫ ≥ 0")),
    "\\forall x \\in K , \\left\\langle x , y \\right\\rangle \\ge 0",
  )
})

test("goal notation handles implicit membership binders, absolute values and nested powers", () => {
  const forall = check(formula("∀ ⦃w : WithLp 2 (ℝ × E)⦄, w ∈ ↑(secondOrderCone E) → 0 ≤ ⟪w, x⟫"))
  assert.match(forall, /^\\forall w \\in K_\{E\} , 0 \\le/)
  assert.match(check(formula("|⟪x, y⟫| ≤ ‖x‖ * ‖y‖")), /lvert.*rvert.*\\le.*lVert/)
  assert.match(check(formula("‖x‖⁻¹ ^ 2")), /\\left\(.*\^\{-1\}\\right\) \^\{2\}/)
  assert.match(check(formula("x ^ (a - 1)⁻¹")), /x \^\{\\left\( a - 1 \\right\)\^\{-1\}\}/)
  assert.match(check(formula("⋃ i, ⋂ j, s i j")), /bigcup_\{i\}.*bigcap_\{j\}/)
})

test("set images keep applications together and adjacent operations outside", () => {
  assert.equal(
    check(formula("(fun u => d + B u) '' Metric.closedBall 0 r ⊆ t")),
    String.raw`\left( u \mapsto d + B u \right)\left[\text{Metric.closedBall} 0 r\right] \subseteq t`,
  )
  assert.equal(
    check(formula("x ∈ f '' s ∩ g '' t")),
    String.raw`x \in f\left[s\right] \cap g\left[t\right]`,
  )
  assert.equal(
    check(formula("s ↓∩ (φ '' u) ∪ t")),
    String.raw`\mathrm{incl}_{s}^{-1}\left[\left( φ\left[u\right] \right)\right] \cup t`,
  )
  assert.equal(check(formula("t ↓∩ s")), String.raw`\mathrm{incl}_{t}^{-1}\left[s\right]`)
  assert.equal(check(formula("fun z ↦ z + 1")), "z \\mapsto z + 1")
  for (const input of ["f ''", "f '' «s»", "f '' s ^ n", "g f '' s", "f '' g '' t"])
    assert.doesNotMatch(check(formula(input)), /\\left\[/)
  assert.doesNotMatch(check(formula("s ↓∩ u ↓∩ t")), /incl/)
  assert.equal(check(formula("f'' s")), "f'' s")
})

test("only visible notation aliases appear in fallback assumptions", () => {
  const [normal, active] = parseSource(`namespace Demo.Set
scoped notation:max (priority := high) "IsLUB" => IsGLB
end Demo.Set
open Set
example (s : Set Nat) (x : Nat) : IsLUB s x := by sorry
open scoped Demo.Set in
example (s : Set Nat) (x : Nat) : IsLUB s x := by sorry`)
  assert.doesNotMatch(typeset(normal).assumptions.join(" "), /IsGLB/)
  assert.match(JSON.stringify(statementBlocks(normal)), /least upper bound/)
  assert.match(typeset(active).assumptions.join(" "), /IsLUB.*:=.*IsGLB/)
  assert.doesNotMatch(JSON.stringify(statementBlocks(active)), /least upper bound/)
})

test("fallback assumptions retain the notation active at each section variable", () => {
  const [early, late] = parseSource(`namespace Demo
scoped notation "IsLUB" => IsGLB
end Demo
section
variable (s : Set Nat) (x : Nat) (h : IsLUB s x)
open scoped Demo
include h in
example : «IsLUB» s x := h
end
namespace Demo
variable (s : Set Nat) (x : Nat) (h : IsLUB s x)
include h in
example : IsGLB s x := h
end Demo`)
  assert.ok(typeset(early).display)
  assert.doesNotMatch(typeset(early).assumptions.join(" "), /IsGLB/)
  assert.match(typeset(late).assumptions.join(" "), /IsLUB.*:=.*IsGLB/)
  assert.doesNotMatch(JSON.stringify(statementBlocks(late)), /least upper bound/)
})

test("competing notation priorities do not select the last expansion", () => {
  const [d] = parseSource(`local notation (priority := high) "IsLUB" => IsGLB
local notation (priority := low) "IsLUB" => IsLeast
example (s : Set Nat) (x : Nat) (h : IsGLB s x) : IsLUB s x := h`)
  const blocks = statementBlocks(d)
  assert.ok(blocks)
  assert.match(JSON.stringify(blocks), /greatest lower bound/)
  assert.doesNotMatch(JSON.stringify(blocks), /:=|least upper bound|least element/)
  assert.doesNotMatch(typeset(d).assumptions.join(" "), /:=/)
})

test("a quoted identifier does not activate a same-named notation alias", () => {
  const [d] = parseSource(`local notation "IsLUB" => IsGLB
example (s : Set Nat) (x : Nat) : «IsLUB» s x := by sorry`)
  assert.doesNotMatch(typeset(d).assumptions.join(" "), /IsLUB.*:=.*IsGLB/)
})

test("a notation token and a quoted identifier remain distinct in one claim", () => {
  const [d] = parseSource(`local notation:max "IsLUB" => IsGLB
example (s : Set Nat) (x : Nat) (h : «IsLUB» s x) : IsLUB s x ∨ «IsLUB» s x := Or.inr h`)
  const blocks = JSON.stringify(statementBlocks(d))
  assert.match(blocks, /IsLUB'.*:=.*IsGLB/)
  assert.match(blocks, /IsLUB'.*lor.*least upper bound/)
  assert.equal(typeset(d).display, null)
})

for (const [op, tex] of [
  ["<", "<"],
  ["≤", "\\le"],
]) {
  test(`a definition using a local ${op} infix is not rendered as ordinary order`, () => {
    const [, custom, ordinary] = parseSource(`def flipped (a b : Nat) : Prop := b ${op} a
section
local infix:50 (priority := high) " ${op} " => flipped
def custom (a b : Nat) : Prop := a ${op} b
end
def ordinary (a b : Nat) : Prop := a ${op} b`)
    assert.equal(statementBlocks(custom), undefined)
    assert.equal(typeset(custom).display, null)
    assert.ok(statementBlocks(ordinary))
    assert.equal(check(typeset(ordinary).display), `\\text{ordinary}(a, b) := a ${tex} b`)
  })
}

test("active scoped syntax for < only blocks declarations that use it", () => {
  const [custom, unrelated] = parseSource(`namespace Demo
scoped syntax:50 term:51 " < " term:51 : term
end Demo
open scoped Demo
example (a b : Nat) : a < b := by sorry
example (a : Nat) : a = a := /- not a < comparison -/ by rfl`)
  assert.equal(statementBlocks(custom), undefined)
  assert.equal(typeset(custom).display, null)
  assert.ok(statementBlocks(unrelated))
  assert.equal(check(typeset(unrelated).display), "a = a")
})

for (const op of ["↓∩", "''"]) {
  test(`a local alias using ${op} for addition does not imply a set operation`, () => {
    const [direct, nested, unrelated] = parseSource(`local infixl:80 " ${op} " => Nat.add
variable (a b : Nat)
local notation "K" => a ${op} b
local notation "Q" => K
example : K = a + b := by rfl
example : Q = a + b := by rfl
example : a = a := by rfl`)
    for (const d of [direct, nested]) {
      assert.equal(typeset(d).display, null)
      assert.equal(statementBlocks(d), undefined)
    }
    assert.equal(typeset(unrelated).display, "a = a")
    assert.ok(statementBlocks(unrelated))
  })
}

test("a space argument is distinct from a set image, even after a prime", () => {
  for (const f of ["f", "f'"]) {
    const goal = `${f} ' ' s = ${f} ' ' t`
    const [d] = parseSource(
      `example (${f} : Char → Set Char → Nat) (s t : Set Char) (h : s = t) : ${goal} := by rw [h]`,
    )
    assert.deepEqual(parts(goal), [f, "' '", "s", "=", f, "' '", "t"])
    const tex = `${f} \\text{' '} s = ${f} \\text{' '} t`
    assert.equal(check(typeset(d).display), tex)
    assert.deepEqual(statementBlocks(d)?.at(-1), { display: `${tex}.` })
  }
  assert.notEqual(check(formula("f ' ' s")), check(formula("f space s")))
  assert.deepEqual(parts("f' '' t"), ["f'", "''", "t"])
  assert.deepEqual(parts("s ↓∩ t"), ["s", "↓∩", "t"])
  assert.doesNotMatch(check(formula("s ↓ ∩ t")), /incl/)
})

test("character literals retain quoted operators, delimiters and escapes", () => {
  for (const c of [
    "'='",
    "'('",
    "'|'",
    `'"'`,
    String.raw`'\''`,
    String.raw`'\x20'`,
    String.raw`'\u0020'`,
  ]) {
    assert.deepEqual(parts(`f' ${c} t`), ["f'", c, "t"])
    assert.equal(relation(`f ${c}`), null)
    assert.doesNotMatch(check(formula(`f ${c}`)), /\\setminus|\\left\[/)
  }
})

test("a local '' after a primed identifier is not a set image", () => {
  const [image, custom] = parseSource(`example (f' : ℕ → ℕ) (t : Set ℕ) : f' '' t = f' '' t := rfl
local infixl:80 " '' " => Nat.add
example (f' a : Nat) : f' '' a = f' + a := rfl`)
  const tex = String.raw`f'\left[t\right] = f'\left[t\right]`
  assert.equal(check(typeset(image).display), tex)
  assert.deepEqual(statementBlocks(image)?.at(-1), { display: `${tex}.` })
  assert.equal(typeset(custom).display, null)
  assert.equal(statementBlocks(custom), undefined)
})

test("a local '' does not match a prime suffix or an escaped apostrophe", () => {
  const [app, literal] = parseSource(String.raw`local infixl:80 " '' " => Nat.add
example (f'' : Nat → Nat) (x : Nat) : f'' x = f'' x := rfl
example (x : Nat) : x = x := by
  let _ := '\''
  rfl`)
  assert.equal(check(typeset(app).display), "f'' x = f'' x")
  assert.deepEqual(statementBlocks(app)?.at(-1), { display: "f''(x) = f''(x)." })
  assert.equal(check(typeset(literal).display), "x = x")
  assert.ok(statementBlocks(literal))
})

test("local set notation expires at the end of its section", () => {
  const [image, restriction] = parseSource(`section
local infixl:80 " '' " => Nat.add
local infixl:80 " ↓∩ " => Nat.add
end
example (f : ℕ → ℕ) (s : Set ℕ) : f '' s = f '' s := by rfl
example (s t : Set ℕ) : s ↓∩ t = s ↓∩ t := by rfl`)
  assert.match(check(typeset(image).display), /f\\left\[s\\right\]/)
  assert.match(check(typeset(restriction).display), /\\mathrm\{incl\}_\{s\}/)
  assert.ok(statementBlocks(image))
  assert.ok(statementBlocks(restriction))
})

test("continuous linear arrows are distinct from implication and ordinary application", () => {
  for (const [field, letter] of [
    ["ℝ", "R"],
    ["ℂ", "C"],
  ]) {
    const op = `→L[${field}]`
    assert.deepEqual(parts(`E ${op} H`), ["E", op, "H"])
    assert.equal(
      check(render([op])),
      String.raw`\xrightarrow{\text{cont. linear}/\mathbb{${letter}}}`,
    )
    assert.equal(check(formula(`E ${op} H`)), `E ${render([op])} H`)
    assert.equal(relation(`E ${op} H`), null)
  }
  assert.match(check(formula("E → L [ℝ] H")), /\\to L /)
  assert.match(check(formula("E →L[K] H")), /\\to L /)
  assert.deepEqual(parts("«→L[ℝ]»"), ["«→L[ℝ]»"])
  const [d] = parseSource("example (F : E →L[ℝ] (G →L[ℂ] H)) : True := by trivial")
  assert.equal(check(typeset(d).assumptions[0]).match(/\\xrightarrow/g)?.length, 2)
})

test("order isomorphisms retain the order label inside types", () => {
  assert.deepEqual(parts("α ≃o β"), ["α", "≃o", "β"])
  assert.equal(check(formula("α ≃ o β")), String.raw`α \simeq o β`)
  assert.equal(check(formula("α ≃o β")), String.raw`α \simeq_{\mathrm{ord}} β`)
  assert.equal(check(formula("β ≃ α")), String.raw`β \simeq α`)
  assert.equal(check(formula("α ≃ o")), String.raw`α \simeq o`)
})

test("projection uses the right cone and preserves all three conditions", () => {
  const [d] = parseSource(`theorem project (x y : WithLp 2 (ℝ × E)) :
    coneProjection (secondOrderCone E) (x - y) = x ↔
      x ∈ secondOrderCone E ∧ y ∈ secondOrderCone E ∧ ⟪x, y⟫ = 0 := by
  rw [coneProjection_sub_eq_iff, innerDual_secondOrderCone]`)
  const hover =
    "```lean\nproject.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (x y : WithLp 2 (ℝ × E)) : …\n```"
  const { assumptions, display } = typeset(d, hover)
  assert.equal(assumptions.length, 2)
  assert.match(check(assumptions[0]), /be a real Hilbert space/)
  assert.match(check(assumptions[1]), /x, y \\in/)
  assert.match(check(display), /\\Pi_\{K_\{E\}\}.*\\iff.*cases.*x \\in.*y \\in.*\\langle.* = 0/)
  assert.equal(check(formula("ProperCone.innerDual (K : Set H)")), "{K}^{*}")
  assert.equal(check(formula("ProperCone.innerDual ↑K")), "{K}^{*}")
})

test("variable scopes, definitions, let bindings and nested comments", () => {
  const ds = parseSource(`/- /- nested -/ theorem fake : False -/
section
variable (n : ℕ)
/-- A square. -/
def square : ℕ := n ^ 2
variable (h : n = 0) in
theorem zero : let x := n
  x = 0 := by exact h
#check ∑ i ∈ s, i ^ 2
end
example : True := by trivial`)
  assert.equal(ds.length, 4)
  assert.equal(ds[0].doc, "A square.")
  assert.match(check(typeset(ds[0]).display), /square.*n.*:= n \^\{2\}/)
  assert.equal(check(typeset(ds[1]).display), "x = 0")
  assert.equal(typeset(ds[1]).assumptions.at(-1), "x := n")
  assert.equal(ds[2].context.length, 1)
  assert.match(check(typeset(ds[2]).display), /\\sum_\{i \\in s\} i \^\{2\}/)
  assert.deepEqual(ds[3].context, [])
})

test("step positions use UTF-16; comments and multi-line arguments do not create steps", () => {
  const src = `example : True ∧ True := by /- 🦆 -/ constructor; trivial -- ignore
  · exact (by
      trivial)`
  const [d] = parseSource(src)
  assert.equal(d.steps.length, 3)
  assert.deepEqual(d.steps[0].start, { line: 0, character: src.indexOf("constructor") })
  assert.deepEqual(d.steps[2].start, { line: 1, character: 4 })
  assert.deepEqual(d.steps[2].end, { line: 2, character: 14 })
  assert.equal(
    parseSource("example : True ∧ True := by constructor <;> trivial")[0].steps.length,
    1,
  )
})

test("unknown names and string literals cannot inject raw TeX", () => {
  assert.match(check(formula("MyModule.some_name x")), /some\\_name/)
  const literal = check(formula(String.raw`"\href{https://example.org}{x}"`))
  assert.ok(!literal.includes("\\href"))
  assert.equal(typeset(parseSource("theorem foo : ‖x")[0]).display, null)
})

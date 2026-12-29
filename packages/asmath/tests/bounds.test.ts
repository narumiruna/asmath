import assert from "node:assert/strict"
import test from "node:test"
import { renderToString } from "katex"
import { boundArgument } from "../src/bounds.ts"
import { parseSource } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

function sample(
  claim: string,
  {
    order = "Preorder",
    extra = "",
    points = "",
    sets = "",
    proof = "simp",
    target = claim,
    assumption = "",
    prefix = "",
  } = {},
) {
  const instance = extra ? `[${extra} X]` : ""
  const vars = `${points && `(${points} : X)`} ${sets && `(${sets} : Set X)`}`
  const d = parseSource(
    `${prefix}\nvariable {X : Type*} [${order} X] ${instance}\nlemma renamed ${vars} ${assumption} : ${claim} := by ${proof}`,
  ).at(-1)
  assert.ok(d)
  const facts = new Map([
    ["X", "Type u_1"],
    ["inst", `${order} X`],
  ])
  if (extra) facts.set("aux", `${extra} X`)
  for (const name of points.split(" ").filter(Boolean)) facts.set(name, "X")
  for (const name of sets.split(" ").filter(Boolean)) facts.set(name, "Set X")
  const [step] = d.steps
  const ref = (text: string, name = text) => ({ text, name, start: step.start, end: step.end })
  const canonical: Record<string, string> = {
    univ: "Set.univ",
    Icc: "Set.Icc",
    insert: "Insert.insert",
    default: "Inhabited.default",
    chooseBot: "OrderSupSet.chooseBot",
    sSup: "SupSet.sSup",
  }
  const symbols = [...claim.matchAll(/[A-Za-z]{2,}/g)].map(([x]) => ref(x, canonical[x] ?? x))
  const references = [...proof.matchAll(/(?:\[|,)\s*([\w.]+)/g)].flatMap(([, term]) => {
    if (term === "congr_arg") return [ref(term), ref("Unique.eq_default")]
    if (term === "choose_sSup") return [ref(term, "OrderSupSet.choose_sSup")]
    if (term === "Ici_inter_Iic.symm")
      return [ref("Ici_inter_Iic", "Set.Ici_inter_Iic"), ref("symm", "Eq.symm")]
    if (term.startsWith("h.")) return [ref(term.slice(2), `AntisymmRel.${term.slice(2)}`)]
    return [ref(term)]
  })
  const t: Trace = {
    step,
    before: { target, facts, branch: "" },
    after: [],
    terms: [],
    rewrites: [],
    provenance: { kind: "tactic", target: "goal", symbols, references },
  }
  const text = () => {
    const [first] = boundArgument(t, d) ?? []
    assert.ok(first && "paragraph" in first, claim)
    return first.paragraph
      .map((v) => {
        if (typeof v === "string") return v
        renderToString(v.math, { throwOnError: true })
        return v.math
      })
      .join("")
  }
  return {
    t,
    d,
    text,
    symbols,
    references,
    facts,
    reject: () => assert.equal(boundArgument(t, d), undefined, claim),
  }
}

test("only a linear order turns failed comparisons into strict comparisons", () => {
  const weak = "¬ BddBelow U ↔ ∀ z, ∃ w ∈ U, ¬ z ≤ w"
  const sets = "U"
  const s = sample(weak, {
    sets,
    proof: "simp [BddBelow, lowerBounds, Set.Nonempty]",
    target: weak.replace("∀ z", "∀ (z : X)"),
  })
  assert.match(s.text(), /lower bound z must satisfy z \\le w/)
  assert.doesNotMatch(s.text(), /linear/)
  s.references.pop()
  s.reject()
  const strict = weak.replace("¬ z ≤ w", "w < z")
  sample(strict, { sets }).reject()
  const linear = { sets, order: "LinearOrder" }
  assert.match(sample(strict, linear).text(), /linear order.*w < z/)
  assert.match(
    sample("¬ IsCofinal U ↔ ∃ z, ∀ w ∈ U, w < z", linear).text(),
    /z \\le w.*every member.*w < z/,
  )
  for (const bad of [
    strict.replace("w < z", "z < w"),
    strict.replace("∀", "∃"),
    strict.replaceAll(/\bw\b/g, "z"),
    strict.replace("∃ w", "∃ U"),
  ])
    sample(bad, linear).reject()
  sample(strict, { ...linear, target: weak }).reject()
})

test("the empty set has all bounds but a witness needs a nonempty carrier", () => {
  const claim = "BddAbove (∅ : Set X)"
  const opts = { target: "BddAbove ∅", extra: "Nonempty", proof: "simp [BddAbove]" }
  const s = sample(claim, opts)
  assert.match(s.text(), /no member.*nonempty/)
  s.facts.delete("aux")
  s.reject()
  sample(claim, { ...opts, extra: "" }).reject()
  sample(claim.replace("Set X", "Set Y"), opts).reject()
  assert.match(sample("lowerBounds (∅ : Set X) = univ").text(), /Every element is a lower bound/)
  assert.match(sample("IsGLB ∅ p ↔ IsTop p", { points: "p" }).text(), /lower bound.*greatest/)
  sample("IsGLB ∅ p ↔ IsBot p", { points: "p" }).reject()
})

test("the universal set and a singleton compare against the whole carrier", () => {
  const points = "v"
  for (const lhs of ["v ∈ lowerBounds univ", "IsLeast univ v", "IsCoinitial {v}"]) {
    const s = sample(`${lhs} ↔ IsBot v`, { points })
    assert.match(s.text(), /below every element/)
    s.symbols[0].name = `Other.${s.symbols[0].name}`
    s.reject()
  }
  assert.match(
    sample("IsCofinal {(⊤ : X)}", { target: "IsCofinal {⊤}", extra: "OrderTop" }).text(),
    /choose \\top/,
  )
  sample("IsCofinal {(⊤ : X)}", { extra: "OrderBot" }).reject()
  const claim = "¬ BddAbove (univ : Set X)"
  assert.match(sample(claim, { extra: "NoTopOrder" }).text(), /greatest element/)
  sample(claim, { extra: "NoBotOrder" }).reject()
})

test("a union requires both bounds; insertion uses directedness", () => {
  const claim =
    "IsLeast (P ∪ Q) v ↔ IsLeast P v ∧ v ∈ lowerBounds Q ∨ v ∈ lowerBounds P ∧ IsLeast Q v"
  const opts = {
    points: "v",
    sets: "P Q",
    proof: "simp [IsLeast, lowerBounds_union, and_comm (a := v ∈ Q)]",
  }
  assert.match(sample(claim, opts).text(), /both sets.*at least one.*Conversely/)
  sample(claim.replace("lowerBounds Q", "lowerBounds P"), opts).reject()
  sample(claim, { ...opts, proof: opts.proof.replace("∈ Q", "∈ P") }).reject()
  const insertion = "BddBelow (insert v P) ↔ BddBelow P"
  const insert = { points: "v", sets: "P", extra: "IsCodirectedOrder" }
  assert.match(sample(insertion, insert).text(), /common lower bound.*Transitivity/)
  sample(insertion, { ...insert, extra: "IsDirectedOrder" }).reject()
})

test("the two interval endpoints keep their roles and both projection references", () => {
  const claim = "BddBelow U ∧ BddAbove U ↔ ∃ p q, U ⊆ Icc p q"
  const opts = { sets: "U", proof: "simp [Ici_inter_Iic.symm]" }
  const s = sample(claim, opts)
  assert.match(s.text(), /lower bound p and an upper bound q.*Conversely/)
  s.references[1].name = "Other.symm"
  s.reject()
  sample(claim.replace("Icc p q", "Icc q p"), opts).reject()
})

test("an equivalence in a preorder replaces both comparison endpoints without asserting equality", () => {
  const opts = {
    points: "u v",
    sets: "P",
    assumption: "(h : AntisymmRel (· ≤ ·) u v)",
    proof: "simp [h.le_congr_right]",
  }
  const claim = "IsGLB P u ↔ IsGLB P v"
  const s = sample(claim, opts)
  const fact = "AntisymmRel (fun x1 x2 ↦ x1 ≤ x2) u v"
  s.facts.set("h", fact)
  assert.match(s.text(), /u \\le v and v \\le u.*transitivity.*greatest lower/)
  s.facts.set("h", fact.replace("x1 ≤ x2", "x2 ≤ x1"))
  s.reject()
  const other = sample(claim, { ...opts, proof: "simp [h.le_congr_left]" })
  other.facts.set("h", fact)
  other.reject()
})

test("adjunction gives both the bound and its membership", () => {
  const opts = { points: "u v", order: "GeneralizedHeytingAlgebra" }
  const claim = "IsGreatest {z | z ⊓ u ≤ v} (u ⇨ v)"
  assert.match(sample(claim, opts).text(), /z \\sqcap u \\le v.*upper bound.*reflexivity/)
  sample(claim.replace("u ⇨ v", "v ⇨ u"), opts).reject()
  sample(claim, { ...opts, order: "PartialOrder" }).reject()
})

test("a singleton range determines the indexed supremum, even without completeness", () => {
  const proof = "simp only [congr_arg g (Unique.eq_default _), iSup_const]"
  function family(step = proof, order = "PartialOrder") {
    const s = sample("⨆ j, g j = g default", {
      order,
      extra: "OrderSupSet",
      assumption: "{J : Sort*} [Unique J] (g : J → X)",
      proof: step,
    })
    s.facts.set("J", "Sort u_2").set("unique", "Unique J").set("g", "J → X")
    return s
  }
  const s = family()
  assert.match(s.text(), /default index.*single value g\(j\).*supremum/)
  s.symbols[0].name = "Other.default"
  s.reject()
  for (const i of [0, 1, 2]) {
    const bad = family()
    bad.references.splice(i, 1)
    bad.reject()
  }
  const bad = family()
  bad.facts.set("unique", "Unique X")
  bad.reject()
  family(proof.replace("arg g", "arg j")).reject()
  family(proof, "Preorder").reject()
})

test("a selected fallback for the empty set is not a least upper bound", () => {
  const claim = "(chooseBot v).sSup ∅ = v"
  const opts = {
    points: "v",
    extra: "NoBotOrder",
    proof: "simp [choose_sSup]",
    target: "sSup ∅ = v",
  }
  const s = sample(claim, opts)
  assert.match(s.text(), /least element.*fallback value v, not an actual supremum/)
  s.symbols[0].name = "Other.chooseBot"
  s.reject()
  sample(claim, { ...opts, extra: "NoTopOrder" }).reject()
  sample(claim.replace("chooseBot v", "chooseBot w"), { ...opts, points: "v w" }).reject()
  sample(opts.target, opts).reject()
  sample(claim, { ...opts, proof: "simp" }).reject()
})

test("reject stale, incomplete, shadowed and ambiguous evidence", () => {
  const claim = "IsCofinal {v} ↔ IsTop v"
  const opts = { points: "v", proof: "simp [IsCofinal, IsTop]" }
  const mutations: ((s: ReturnType<typeof sample>) => void)[] = [
    ({ t }) => (t.step = { ...t.step, start: { ...t.step.start, line: 10 } }),
    ({ t }) => (t.before.branch = "inl"),
    ({ t }) => (t.after = [t.before]),
    ({ t }) => {
      assert.ok(t.provenance)
      t.provenance.branches = [t.before]
    },
    ({ symbols }) => symbols.splice(0),
    ({ references }) => (references[0].name = "Other.IsCofinal"),
    ({ facts }) => facts.set("v", "Y"),
    ({ facts }) => facts.set("inst", "PartialOrder X"),
    ({ facts }) => facts.set("IsTop", "X → Prop"),
  ]
  for (const change of mutations) {
    const s = sample(claim, opts)
    change(s)
    s.reject()
  }
  sample(claim, { ...opts, proof: "simp [Other.IsCofinal]" }).reject()
  sample(claim, { ...opts, extra: "LinearOrder" }).reject()
  sample(claim, { ...opts, prefix: "namespace Local\ndef IsTop (x : Nat) := True" }).reject()
  sample(claim, { ...opts, prefix: `local notation "IsTop" => False` }).reject()
})

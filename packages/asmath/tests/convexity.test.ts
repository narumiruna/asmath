import assert from "node:assert/strict"
import test from "node:test"
import { convexMinimum } from "../src/convexity.ts"
import { type Declaration, parseSource } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

const vector = [
  "AddCommGroup V",
  "Module ℝ V",
  "TopologicalSpace V",
  "IsTopologicalAddGroup V",
  "ContinuousSMul ℝ V",
]
const ordered = [
  "AddCommGroup W",
  "PartialOrder W",
  "IsOrderedAddMonoid W",
  "Module ℝ W",
  "IsOrderedModule ℝ W",
  "PosSMulReflectLE ℝ W",
]
const code = `variable {V W : Type*} ${[...vector, ...ordered].map((t) => `[${t}]`).join(" ")} {S : Set V}
open Set Filter Function
open scoped Topology
lemma endpoint {F : ℝ → W} {p q : ℝ} (pq : p < q) (L : IsLocalMinOn F (Icc p q) p) (C : ConvexOn ℝ (Icc p q) F) : IsMinOn F (Icc p q) p := by
  rintro r hr
  dsimp only [mem_ofPred_eq]
  rw [IsLocalMinOn, nhdsWithin_Icc_eq_nhdsGE pq] at L
  rcases hr.1.eq_or_lt with (rfl | pr)
  · exact le_rfl
  have A : ∀ᶠ y in 𝓝[>] p, F p ≤ F y := L.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have B : ∀ᶠ y in 𝓝[>] p, y ∈ Ioc p r := Ioc_mem_nhdsGT pr
  rcases (A.and B).exists with ⟨y, fy, hy⟩
  rcases (Convex.mem_Ioc pr).mp hy with ⟨u, v, hu, hv, sum, rfl⟩
  suffices u • F p + v • F p ≤ u • F p + v • F r from (smul_le_smul_iff_of_pos_left hv).1 (le_of_add_le_add_left this)
  calc
    u • F p + v • F p = F p := by rw [← add_smul, sum, one_smul]
    _ ≤ F (u * p + v * r) := fy
    _ ≤ u • F p + v • F r := C.2 (left_mem_Icc.2 pq.le) hr hu hv.le sum
lemma restricted {F : V → W} {p : V} (hp : p ∈ S) (L : IsLocalMinOn F S p) (C : ConvexOn ℝ S F) : IsMinOn F S p := by
  intro z hz
  let g : ℝ →ᵃ[ℝ] V := AffineMap.lineMap p z
  have h0 : g 0 = p := AffineMap.lineMap_apply_zero p z
  have h1 : g 1 = z := AffineMap.lineMap_apply_one p z
  have hc : Continuous g := AffineMap.lineMap_continuous
  have image : MapsTo g (Icc 0 1) S := by
    simpa only [g, mapsTo_iff_image_subset, ← segment_eq_image_lineMap] using C.1.segment_subset hp hz
  have near : IsLocalMinOn (F ∘ g) (Icc 0 1) 0 := by
    rw [← h0] at L
    exact L.comp_continuousOn image hc.continuousOn (left_mem_Icc.2 zero_le_one)
  have best : IsMinOn (F ∘ g) (Icc 0 1 : Set ℝ) 0 := by
    refine endpoint one_pos near ?_
    exact (C.comp_affineMap g).subset image (convex_Icc 0 1)
  simpa only [h0, h1, comp_apply, mem_ofPred_eq] using best (right_mem_Icc.2 zero_le_one)
lemma everywhere {F : V → W} {p : V} (L : IsLocalMin F p) (C : ConvexOn ℝ univ F) : ∀ z, F p ≤ F z := fun z => (restricted (mem_univ p) (L.isLocalMinOn univ) C) (mem_univ z)`

function fixture(d: Declaration, initial: Record<string, string>, classes: string[]) {
  for (const [i, c] of classes.entries()) initial[`inst✝${i}`] = c
  const trace: Trace[] = []
  function add(
    target: string,
    facts: Record<string, string>,
    names: string[] = [],
    terms: string[] = [],
    branch = "",
  ) {
    const direct = !d.steps.length
    assert.ok(d.bodyStart && d.end)
    const step = d.steps[trace.length] ?? {
      start: d.bodyStart,
      end: d.end,
      text: `exact ${d.body}`,
    }
    const src = direct ? d.body : step.text
    let cursor = 0
    const references = names.map((name) => {
      const text = src.includes(name) ? name : name.slice(name.lastIndexOf(".") + 1)
      const offset = src.indexOf(text, cursor)
      assert.ok(offset >= 0, text)
      cursor = offset + text.length
      const start = { line: step.start.line, character: step.start.character + offset }
      return { name, text, start, end: { ...start, character: start.character + text.length } }
    })
    const before = { branch, target, facts: new Map(Object.entries({ ...initial, ...facts })) }
    trace.push({
      step,
      before,
      after: [],
      terms,
      rewrites: [],
      provenance: direct
        ? { kind: "term", target: "term", references }
        : { kind: "tactic", target: "goal", references },
    })
  }
  function connect(closed: number[], split = -1) {
    for (const [i, t] of trace.entries())
      if (!closed.includes(i))
        t.after = trace.slice(i + 1, i === split ? i + 3 : i + 2).map((n) => n.before)
    return trace
  }
  return { add, connect }
}

function interval(d: Declaration) {
  const { add, connect } = fixture(
    d,
    {
      W: "Type",
      F: "ℝ → W",
      p: "ℝ",
      q: "ℝ",
      pq: "p < q",
      L: "IsLocalMinOn F (Icc p q) p",
      C: "ConvexOn ℝ (Icc p q) F",
    },
    ordered,
  )
  const point = { r: "ℝ", hr: "r ∈ Icc p q" }
  const L = "IsMinFilter F (𝓝[≥] p) p"
  const target = "F p ≤ F r"
  add("IsMinOn F (Icc p q) p", {})
  add("r ∈ {x | (fun x ↦ F p ≤ F x) x}", point)
  add(target, point)
  add(target, { ...point, L })
  add("F p ≤ F p", { L, hr: "p ∈ Icc p q" }, ["le_rfl"], [], "inl")
  const strict = { ...point, L, pr: "p < r" }
  const A = "∀ᶠ (y : ℝ) in 𝓝[>] p, F p ≤ F y"
  const both = { ...strict, A, B: "∀ᶠ (y : ℝ) in 𝓝[>] p, y ∈ Ioc p r" }
  add(target, strict, [], ["𝓝[>] p ≤ 𝓝[≥] p"], "inr")
  add(target, { ...strict, A }, [], [], "inr")
  add(target, both, ["Filter.Eventually.and", "Filter.Eventually.exists"], [], "inr")
  add(
    target,
    { ...both, y: "ℝ", fy: "F p ≤ F y", hy: "y ∈ Ioc p r" },
    ["Convex.mem_Ioc", "Iff.mp"],
    [],
    "inr",
  )
  const weights = {
    ...both,
    u: "ℝ",
    v: "ℝ",
    hu: "0 ≤ u",
    hv: "0 < v",
    sum: "u + v = 1",
    fy: "F p ≤ F (u * p + v * r)",
    hy: "u * p + v * r ∈ Ioc p r",
  }
  add(target, weights, [], [], "inr")
  add(
    "u • F p + v • F p ≤ u • F p + v • F r",
    weights,
    [],
    ["u • F p + v • F p = F p", weights.fy, "F (u * p + v * r) ≤ u • F p + v • F r"],
    "inr",
  )
  const trace = connect([4, 10], 3)
  trace[2].rewrites = ["IsMinFilter F (𝓝[Icc p q] p) p", L]
  return trace
}

const base = { V: "Type", W: "Type", F: "V → W", p: "V" }
function path(d: Declaration, lemma = "endpoint") {
  const { add, connect } = fixture(
    d,
    { ...base, S: "Set V", hp: "p ∈ S", L: "IsLocalMinOn F S p", C: "ConvexOn ℝ S F" },
    [...vector, ...ordered],
  )
  const target = "z ∈ {x | (fun x ↦ F p ≤ F x) x}"
  const facts: Record<string, string> = { z: "V", hz: "z ∈ S" }
  add("IsMinOn F S p", {})
  add(target, facts)
  for (const [n, t] of Object.entries({
    g: "ℝ →ᵃ[ℝ] V := AffineMap.lineMap p z",
    h0: "g 0 = p",
    h1: "g 1 = z",
    hc: "Continuous ⇑g",
  })) {
    facts[n] = t
    add(target, facts, [], n === "hc" ? ["Set ℝ"] : [])
  }
  const image = "MapsTo (⇑g) (Icc 0 1) S"
  add(image, facts, ["Set.mapsTo_iff_image_subset", "segment_eq_image_lineMap"])
  facts.image = image
  const types = ["ℝ → W", "Set ℝ"]
  add(target, facts, [], types)
  const near = "IsLocalMinOn (F ∘ ⇑g) (Icc 0 1) 0"
  const L = "IsLocalMinOn F S (g 0)"
  add(near, facts)
  add(
    near,
    { ...facts, L },
    ["IsLocalMinOn.comp_continuousOn", "Set.left_mem_Icc"],
    ["0 ∈ Icc 0 1"],
  )
  facts.near = near
  add(target, facts, [], types)
  const best = "IsMinOn (F ∘ ⇑g) (Icc 0 1) 0"
  add(best, facts, [lemma])
  add(
    "ConvexOn ℝ (Icc 0 1) (F ∘ ⇑g)",
    facts,
    ["ConvexOn.comp_affineMap", "ConvexOn.subset", "convex_Icc"],
    ["ConvexOn ℝ (⇑g ⁻¹' S) (F ∘ ⇑g)", "Convex ℝ (Icc 0 1)"],
  )
  add(
    target,
    { ...facts, best },
    ["Function.comp_apply", "Set.mem_ofPred_eq", "Set.right_mem_Icc"],
    ["1 ∈ {x | (fun x ↦ (F ∘ ⇑g) 0 ≤ (F ∘ ⇑g) x) x}"],
  )
  const trace = connect([6, 9, 12, 13])
  trace[8].rewrites = [L]
  assert.ok(trace[13].provenance)
  trace[13].provenance.head = { kind: "local", name: "best" }
  return trace
}

test("a strictly positive weight justifies the cancellation, not just convexity", () => {
  const [d] = parseSource(code)
  const t = interval(d)
  assert.match(JSON.stringify(convexMinimum(t, d)), /arbitrarily close.*positive.*reflects order/)
  for (const change of [
    (a: Trace[]) => a[3].after.reverse(),
    (a: Trace[]) => a[9].before.facts.set("hv", "0 ≤ v"),
    (a: Trace[]) => a[10].terms.reverse(),
    (a: Trace[]) => a[5].terms.pop(),
    (a: Trace[]) => a[4].after.push(a[4].before),
  ]) {
    const trace = structuredClone(t)
    change(trace)
    assert.equal(convexMinimum(trace, d), undefined)
  }
})

test("the path stays feasible and pulls back a relative neighborhood, independent of lemma names", () => {
  for (const lemma of ["endpoint", "onInterval"]) {
    const [, d] = parseSource(code.replaceAll("endpoint", lemma).replaceAll("restricted", "bridge"))
    const trace = path(d, lemma)
    assert.match(
      JSON.stringify(convexMinimum(trace, d)),
      /nonnegative.*segment.*relative neighborhood.*convex combinations.*global/,
    )
    assert.equal(convexMinimum(trace.slice(0, -1), d), undefined)
  }
})

test("missing continuity, swapped endpoints, wrong sources or unresolved references cannot close the proof", () => {
  const [, d] = parseSource(code)
  const trace = path(d)
  for (const change of [
    (a: Trace[]) => a[5].before.facts.delete("hc"),
    (a: Trace[]) => a[3].before.facts.set("h0", "g 0 = z"),
    (a: Trace[]) => a[9].terms.pop(),
    (a: Trace[]) => a[11].provenance?.references?.splice(0),
    (a: Trace[]) => a[6].provenance?.references?.pop(),
    (a: Trace[]) => a[12].provenance?.references?.reverse(),
    (a: Trace[]) => a[12].terms.reverse(),
    (a: Trace[]) => (a[13].terms[0] = "0 ∈ Icc 0 1"),
  ]) {
    const t = structuredClone(trace)
    change(t)
    assert.equal(convexMinimum(t, d), undefined)
  }
  for (const [from, to] of [
    ["p < q", "p ≤ q"],
    ["L : IsLocalMinOn F S p", "L : IsLocalMaxOn F S p"],
    ["lineMap p z", "lineMap z p"],
    ["{S : Set V}", "{S : Set V} {S : Set V}"],
    ["PosSMulReflectLE", "PosSMulMono"],
  ]) {
    const [, other] = parseSource(code.replace(from, to))
    assert.equal(convexMinimum(trace, other), undefined, from)
  }
})

test("the whole-space specialization requires both membership proofs", () => {
  const [, , d] = parseSource(code)
  const { add, connect } = fixture(d, { ...base, L: "IsLocalMin F p", C: "ConvexOn ℝ univ F" }, [
    ...vector,
    ...ordered,
  ])
  add(
    "∀ (z : V), F p ≤ F z",
    {},
    ["restricted", "Set.mem_univ", "IsLocalMin.isLocalMinOn", "Set.mem_univ"],
    ["IsMinOn F univ p", "p ∈ univ", "IsLocalMinOn F univ p", "z ∈ univ"],
  )
  const trace = connect([0])
  assert.match(JSON.stringify(convexMinimum(trace, d)), /whole space.*global minimizer/)
  trace[0].terms[3] = "p ∈ univ"
  assert.equal(convexMinimum(trace, d), undefined)
})

import assert from "node:assert/strict"
import test from "node:test"
import { parseSource, type Step } from "../src/source.ts"
import { supportArgument } from "../src/support.ts"
import type { Trace } from "../src/trace.ts"

const space = "variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]"
const hilbert = `${space} [CompleteSpace H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`
const facts = {
  H: "Type u_1",
  group: "NormedAddCommGroup H",
  inner: "InnerProductSpace ℝ H",
  b: "ℝ",
}
const maps = {
  ...facts,
  h: "CompleteSpace H",
  E: "Type u_2",
  g: "NormedAddCommGroup E",
  i: "InnerProductSpace ℝ E",
  e: "CompleteSpace E",
  F: "E →L[ℝ] H",
  c: "H",
  n: "H",
}

function refs(...names: string[]) {
  const pos = { line: 0, character: 0 }
  return names.map((name) => ({
    name,
    text: name.replace(/^(Optimlib|ContinuousLinearMap)\./, ""),
    start: pos,
    end: pos,
  }))
}

function tactic(
  step: Step,
  ctx: Record<string, string>,
  target: string,
  symbols: ReturnType<typeof refs>,
  references: ReturnType<typeof refs>,
): Trace {
  return {
    step,
    before: { branch: "", facts: new Map(Object.entries(ctx)), target },
    after: [],
    terms: [],
    rewrites: [],
    provenance: { kind: "tactic", target: "goal", symbols, references },
  }
}

const support = "Optimlib.supportFunction"
const adjoint = "ContinuousLinearMap.adjoint"
const basic = `${space}
variable (K : Set H) (v : H) (b : ℝ)
lemma bound : supportFunction K v ≤ (b : EReal) ↔ ∀ p ∈ K, ⟪p, v⟫ ≤ b := by
  simp only [supportFunction, iSup₂_le_iff, EReal.coe_le_coe_iff, real_inner_comm v]`
function criterion(source = basic) {
  const d = parseSource(source).at(-1)
  assert.ok(d)
  const t = tactic(
    d.steps[0],
    { ...facts, K: "Set H", v: "H" },
    "supportFunction K v ≤ ↑b ↔ ∀ p ∈ K, ⟪p, v⟫ ≤ b",
    refs(support),
    refs(support, "iSup₂_le_iff", "EReal.coe_le_coe_iff", "real_inner_comm"),
  )
  return { d, t }
}

test("the extended-real supremum is bounded iff each real inner product is bounded", () => {
  for (const source of [
    basic,
    basic.replace("supportFunction, iSup₂_le_iff", "iSup₂_le_iff, supportFunction"),
  ]) {
    const { d, t } = criterion(source)
    const proof = JSON.stringify(supportArgument([t], d))
    assert.match(proof, /extended-real supremum.*sup_\{p .*in K\}.*every term/)
    assert.match(proof, /preserves and reflects order.*v , p.*p , v.*symmetry/)
  }
})

test("the support proof explains both implications and the empty and unbounded cases", () => {
  const { d, t } = criterion()
  const proof = JSON.stringify(supportArgument([t], d))
  assert.match(proof, /every term.*supremum is an upper bound.*Conversely.*least upper bound/)
  assert.match(proof, /K.*is empty.*minus infinity.*pointwise condition is vacuous/)
  assert.match(proof, /unbounded set can still have finite support in direction.*v/)
  assert.match(
    proof,
    /No finite upper bound exists exactly when the inner products.*unbounded above/,
  )
})

test("reject a wrong direction, a captured variable, stale source, or incomplete evidence", () => {
  const { d, t } = criterion()
  for (const change of [
    basic.replace("⟪p, v⟫", "⟪v, p⟫"),
    basic.replace("v : H", "v : E"),
    basic.replace("real_inner_comm v", "real_inner_comm p"),
    `def EReal := ℝ\n${basic}`,
    `def supportFunction := false\n${basic}`,
  ]) {
    const { d: wrong, t: step } = criterion(change)
    assert.equal(supportArgument([step], wrong), undefined)
  }
  const { d: shadow, t: captured } = criterion(basic.replace(/\bp\b/g, "v"))
  captured.before.target = t.before.target.replace(/\bp\b/g, "v")
  assert.equal(supportArgument([captured], shadow), undefined)
  assert.equal(supportArgument([{ ...t, after: [t.before] }], d), undefined)
  assert.equal(supportArgument([{ ...t, provenance: undefined }], d), undefined)
  t.provenance?.references?.pop()
  assert.equal(supportArgument([t], d), undefined)
})

test("affine constraints pull back along the adjoint, with the same offset and normal", () => {
  const [d] = parseSource(`${hilbert}
lemma pull (F : E →L[ℝ] H) (K : Set E) (c n : H) (b : ℝ) :
    (∀ p ∈ K, ⟪c + F p, n⟫ ≤ b) ↔ supportFunction K (F.adjoint n) ≤ (↑(b - ⟪c, n⟫) : EReal) := by
  simp only [supportFunction_le_coe_iff, F.adjoint_inner_right, inner_add_left, le_sub_iff_add_le']`)
  const target =
    "(∀ p ∈ K, ⟪c + F p, n⟫ ≤ b) ↔ supportFunction K ((ContinuousLinearMap.adjoint F) n) ≤ ↑(b - ⟪c, n⟫)"
  const t = tactic(
    d.steps[0],
    { ...maps, K: "Set E" },
    target,
    refs(support, adjoint),
    refs(`${support}_le_coe_iff`, `${adjoint}_inner_right`, "inner_add_left", "le_sub_iff_add_le'"),
  )
  const result = JSON.stringify(supportArgument([t], d))
  assert.match(result, /adjoint.*c \+ F p , n.*F p , n.*p, \{F\}\^\{\*\} n/)
  assert.match(result, /Subtracting.*b - .*c , n.*pointwise criterion/)
  for (const wrong of [
    target.replace("F) n", "F) c"),
    target.replace("b -", "b +"),
    target.replace("c, n", "n, c"),
  ]) {
    assert.equal(supportArgument([{ ...t, before: { ...t.before, target: wrong } }], d), undefined)
  }
  for (const ref of [...(t.provenance?.symbols ?? []), ...(t.provenance?.references ?? [])]) {
    const old = ref.name
    ref.name = `Other.${ref.text}`
    assert.equal(supportArgument([t], d), undefined)
    ref.name = old
  }
  t.before.facts.delete("e")
  assert.equal(supportArgument([t], d), undefined)
})

function image() {
  const [d] = parseSource(`${hilbert}
variable {s : ℝ}
theorem containment (c : H) (F : E →L[ℝ] H) (n : H) (b : ℝ) (hs : 0 ≤ s) :
    (fun p => c + F p) '' Metric.closedBall 0 s ⊆ {q | ⟪n, q⟫ ≤ b} ↔ ⟪n, c⟫ + s * ‖F.adjoint n‖ ≤ b := by
  rw [Set.subset_def, Set.forall_mem_image]
  simpa only [Set.mem_ofPred_eq, real_inner_comm n] using robustAffineBall_iff c F n b hs`)
  const ctx = { ...maps, s: "ℝ", hs: "0 ≤ s" }
  const set = "(fun p => c + F p) '' Metric.closedBall 0 s"
  const half = "{q | ⟪n, q⟫ ≤ b}"
  const rhs = "⟪n, c⟫ + s * ‖(ContinuousLinearMap.adjoint F) n‖ ≤ b"
  const t = tactic(
    d.steps[0],
    ctx,
    `${set} ⊆ ${half} ↔ ${rhs}`,
    refs("Metric.closedBall", adjoint),
    [],
  )
  t.rewrites = [
    `(∀ x ∈ ${set}, x ∈ ${half}) ↔ ${rhs}`,
    `(∀ ⦃z : E⦄, z ∈ Metric.closedBall 0 s → c + F z ∈ ${half}) ↔ ${rhs}`,
  ]
  const name = "Optimlib.robustAffineBall_iff"
  const end = tactic(
    d.steps[1],
    ctx,
    t.rewrites[1],
    [],
    refs("Set.mem_ofPred_eq", "real_inner_comm", name),
  )
  t.after = [structuredClone(end.before)]
  if (end.provenance) end.provenance.head = { kind: "constant", name }
  end.terms = [
    "(∀ u ∈ Metric.closedBall 0 s, ⟪c + F u, n⟫ ≤ b) ↔ ⟪c, n⟫ + s * ‖(ContinuousLinearMap.adjoint F) n‖ ≤ b",
  ]
  return { t, end, d }
}

test("image containment uses the affine ball criterion at the checked nonnegative radius", () => {
  const { t, end, d } = image()
  const proof = JSON.stringify(supportArgument([t, end], d))
  assert.match(proof, /half-space.*n , c \+ F p.*symmetry.*c \+ F p , n/)
  assert.match(proof, /0 .*le s.*affine ball criterion.*\{F\}\^\{\*\} n.*Symmetry again/)
  for (const mutate of [
    (a: Trace, b: Trace) => {
      for (const g of [a.before, a.after[0], b.before]) g.facts.set("hs", "0 ≤ b")
    },
    (a: Trace) => a.rewrites.pop(),
    (a: Trace) => a.after.push(a.before),
    (a: Trace) => a.provenance?.symbols?.shift(),
    (a: Trace) => a.provenance?.references?.push(...refs("Other.subset_def")),
    (a: Trace) => (a.after[0].branch = "other"),
    (_: Trace, b: Trace) => b.before.facts.delete("hs"),
    (_: Trace, b: Trace) => (b.terms[0] = b.terms[0].replace("c, n", "n, c")),
    (_: Trace, b: Trace) => (b.terms[0] = b.terms[0].replace("0 s", "0 b")),
    (_: Trace, b: Trace) => b.provenance?.references?.pop(),
    (_: Trace, b: Trace) => b.after.push(b.before),
  ]) {
    const { t, end, d } = image()
    mutate(t, end)
    assert.equal(supportArgument([t, end], d), undefined)
  }
})

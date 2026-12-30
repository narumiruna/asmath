import assert from "node:assert/strict"
import test from "node:test"
import { infimumProof } from "../src/infimum.ts"
import { compose } from "../src/paper.ts"
import { type Declaration, parseSource, type Step } from "../src/source.ts"
import type { Goal, Trace } from "../src/trace.ts"

const source = `variable {D : Type} {g : D → ℝ} {T : Set D} {y : D}
def floorValue (cost : D → ℝ) (U : Set D) : EReal := ⨅ p ∈ U, (cost p : EReal)
def best (cost : D → ℝ) (U : Set D) := {p ∈ U | IsMinOn cost U p}
theorem below {b : EReal} : b ≤ floorValue g T ↔ ∀ q ∈ T, b ≤ (g q : EReal) :=
  ⟨fun h _ hp => h.trans (floor_le g hp), le_iInf₂⟩
theorem reaches : y ∈ best g T ↔ y ∈ T ∧ floorValue g T = g y := by
  refine and_congr_right fun hy => ⟨fun h => le_antisymm (floor_le g hy) ?_, ?_⟩
  · exact below.mpr fun _ hp => EReal.coe_le_coe (h hp)
  · exact fun e _ hp => EReal.coe_le_coe_iff.mp (e.ge.trans (floor_le g hp))`

function goal(target: string, extra: Record<string, string>, branch = ""): Goal {
  return {
    target,
    branch,
    facts: new Map(Object.entries({ D: "Type", g: "D → ℝ", T: "Set D", ...extra })),
  }
}

function step(step: Step, before: Goal, name: string, ...terms: string[]): Trace {
  const start = { ...step.start, character: step.start.character + step.text.indexOf(name) }
  const end = { ...start, character: start.character + name.length }
  const references = [{ name, text: name, start, end }]
  return {
    step,
    before,
    terms,
    rewrites: [],
    after: [],
    provenance:
      name === "le_iInf₂"
        ? { kind: "term", target: "term", references }
        : { kind: "tactic", target: "goal", references },
  }
}

function proofs(code = source) {
  const [, , below, reaches] = parseSource(code)
  assert.ok(below.bodyStart && below.body && below.end)
  const lower = step(
    { start: below.bodyStart, end: below.end, text: below.body },
    goal("b ≤ floorValue g T ↔ ∀ q ∈ T, b ≤ ↑(g q)", { b: "EReal" }),
    "le_iInf₂",
    "floorValue g T ≤ ↑(g p✝)",
  )
  const [split, left, right] = reaches.steps
  const first = step(
    split,
    goal("y ∈ best g T ↔ y ∈ T ∧ floorValue g T = ↑(g y)", { y: "D" }),
    "le_antisymm",
    "floorValue g T ≤ ↑(g y)",
  )
  const feasible = { y: "D", hy: "y ∈ T" }
  const forward = step(
    left,
    goal("↑(g y) ≤ floorValue g T", { ...feasible, h: "IsMinOn g T y" }, "refine_1"),
    "EReal.coe_le_coe",
    "g y ≤ g p✝",
  )
  const reverse = step(
    right,
    goal("floorValue g T = ↑(g y) → IsMinOn g T y", feasible, "refine_2"),
    "EReal.coe_le_coe_iff",
    "↑(g y) ≤ ↑(g p✝)",
    "floorValue g T ≤ ↑(g p✝)",
  )
  first.after = structuredClone([forward.before, reverse.before])
  return { below, lower, reaches, trace: [first, forward, reverse] }
}

function passage(d: Declaration, trace: Trace[]) {
  return compose(trace, d).map((block) => {
    assert.ok(!("missing" in block))
    return "display" in block
      ? block.display
      : block.paragraph.map((run) => (typeof run === "string" ? run : run.math)).join("")
  })
}

const emptyTarget = "floorValue g ∅ = ⊤"
const emptySource = `variable {D E : Type*} {g : D → ℝ} {T : Set D} {y : D}
noncomputable def floorValue (cost : D → ℝ) (U : Set D) : EReal := ⨅ p ∈ U, (cost p : EReal)
theorem noPoints (g : D → ℝ) : ${emptyTarget} := by
  simp [floorValue]`

function vacant(
  code = emptySource,
  target = emptyTarget,
  facts: Record<string, string> = { D: "Type u_1", g: "D → ℝ" },
) {
  const [, d] = parseSource(code)
  const t: Trace = {
    step: d.steps[0],
    before: { branch: "", target, facts: new Map(Object.entries(facts)) },
    after: [],
    provenance: { kind: "tactic", target: "goal", references: [] },
    terms: [],
    rewrites: [],
  }
  return { d, t }
}

test("the extended-real infimum of no values is top, also for renamed and fixed domains", () => {
  const { d, t } = vacant()
  assert.deepEqual(infimumProof(d, [t]), { kind: "empty", f: "g", value: "floorValue" })
  assert.match(passage(d, [t]).join(" "), /empty set.*extended real.*lower bound.*\+\\infty/i)
  const code = emptySource
    .replaceAll("floorValue", "bound")
    .replaceAll(/\bg\b/g, "loss")
    .replaceAll("D → ℝ", "ℝ → ℝ")
    .replaceAll("Set D", "Set ℝ")
  const fixed = vacant(code, "bound loss ∅ = ⊤", { loss: "ℝ → ℝ" })
  assert.deepEqual(infimumProof(fixed.d, [fixed.t]), { kind: "empty", f: "loss", value: "bound" })
})

test("the empty rule requires the empty feasible set and the stated direction in both goals", () => {
  const { d, t } = vacant()
  for (const target of [
    "floorValue g {y} = ⊤",
    "floorValue g T = ⊤",
    "⊤ = floorValue g ∅",
    "floorValue g ∅ = ⊥",
    "floorValue h ∅ = ⊤",
  ]) {
    const changed = vacant(emptySource.replace(emptyTarget, target), target)
    assert.equal(infimumProof(changed.d, [t]), undefined, target)
    assert.equal(infimumProof(d, [changed.t]), undefined, target)
    assert.equal(infimumProof(changed.d, [changed.t]), undefined, target)
  }
})

test("the empty rule checks the resolved infimum, its binders and the function domain", () => {
  for (const [from, to] of [
    ["⨅", "⨆"],
    ["p ∈ U", "p ∈ T"],
    ["cost p", "g p"],
    ["cost p", "-cost p"],
    ["cost p", "cost y"],
    ["U : Set D", "U : Set E"],
    ["cost : D → ℝ) (U : Set D", "cost : ℝ → ℝ) (U : Set ℝ"],
    ["(g : D → ℝ)", "(g : E → ℝ)"],
    ["(g : D → ℝ)", "(g : D → EReal)"],
    [": EReal :=", ": ℝ :="],
  ]) {
    const { d, t } = vacant(emptySource.replace(from, to))
    assert.equal(infimumProof(d, [t]), undefined, to)
  }
  const { d, t } = vacant()
  for (const [name, type] of [
    ["g", "E → ℝ"],
    ["g", "D → EReal"],
    ["D", "ℝ"],
    ["floorValue", "D"],
  ]) {
    const changed = structuredClone(t)
    changed.before.facts.set(name, type)
    assert.equal(infimumProof(d, [changed]), undefined, type)
  }
})

test("empty infima need a single closed goal at the matching simplification", () => {
  const { d, t } = vacant()
  assert.equal(infimumProof(d, []), undefined)
  assert.equal(infimumProof(d, [t, t]), undefined)
  const bad: Trace[] = [
    { ...t, provenance: undefined },
    { ...t, provenance: { kind: "term", target: "term" } },
    { ...t, after: [t.before] },
    { ...t, before: { ...t.before, branch: "left" } },
    { ...t, step: { ...t.step, start: d.position } },
    { ...t, step: { ...t.step, end: t.step.start } },
  ]
  for (const step of bad) assert.equal(infimumProof(d, [step]), undefined)
  for (const proof of ["simp", "simp [other]", "exact h"]) {
    const changed = vacant(emptySource.replace("simp [floorValue]", proof))
    assert.equal(infimumProof(changed.d, [changed.t]), undefined, proof)
    assert.equal(infimumProof(changed.d, [t]), undefined, proof)
  }
})

test("a renamed infimum is the greatest lower bound, not necessarily attained", () => {
  const { below, lower } = proofs()
  assert.deepEqual(infimumProof(below, [lower]), {
    kind: "lower",
    f: "g",
    s: "T",
    value: "floorValue",
    x: "q",
    a: "b",
  })
  const [forward, chain, reverse] = passage(below, [lower])
  assert.match(forward, /q \\in T/)
  assert.equal(chain, String.raw`b \le \text{floorValue}(g, T) \le g(q).`)
  assert.match(reverse, /Conversely.*b \\le g\(q\).*q \\in T.*extended real.*b \\le/)
})

test("both directions of attainment keep feasibility and compare with another point", () => {
  const { reaches, trace } = proofs()
  const [forward, chain, reverse] = passage(reaches, trace)
  assert.match(forward, /y \\in T.*g\(y\) \\le g\(z\).*z \\in T.*lower bound/)
  assert.equal(chain, String.raw`g(y) \le \text{floorValue}(g, T) \le g(y).`)
  assert.match(reverse, /Conversely.*y \\in T.*= g\(y\).*z \\in T.*g\(y\) \\le g\(z\)/)
})

test("each direction requires its own typed comparisons and resolved reference", () => {
  const { below, lower, reaches, trace } = proofs()
  for (const [d, steps] of [
    [below, [lower]],
    [reaches, trace],
  ] as const) {
    for (const t of steps) {
      for (const term of t.terms) {
        const changed = steps.map((s) =>
          s === t ? { ...s, terms: s.terms.filter((v) => v !== term) } : s,
        )
        assert.equal(infimumProof(d, changed), undefined, term)
      }
      assert.equal(
        infimumProof(
          d,
          steps.map((s) => (s === t ? { ...s, provenance: undefined } : s)),
        ),
        undefined,
      )
    }
  }
  trace[2].terms[0] = "↑(g y) ≤ ↑(g r✝)"
  assert.equal(infimumProof(reaches, trace), undefined)
})

test("a different objective, domain or operator invalidates the proof", () => {
  for (const body of [
    "⨆ p ∈ U, (cost p : EReal)",
    "⨅ p ∈ T, (cost p : EReal)",
    "⨅ p ∈ U, (g p : EReal)",
  ]) {
    const { below, lower, reaches, trace } = proofs(
      source.replace("⨅ p ∈ U, (cost p : EReal)", body),
    )
    assert.equal(infimumProof(below, [lower]), undefined, body)
    assert.equal(infimumProof(reaches, trace), undefined, body)
  }
  const bad = proofs(source.replace("IsMinOn", "IsMaxOn"))
  assert.equal(infimumProof(bad.reaches, bad.trace), undefined)
  const { below, lower, reaches, trace } = proofs()
  lower.before.facts.set("T", "Set E")
  trace[0].before.facts.set("g", "D → EReal")
  assert.equal(infimumProof(below, [lower]), undefined)
  assert.equal(infimumProof(reaches, trace), undefined)
})

test("an old goal cannot certify a changed domain, comparison or point", () => {
  const { lower, trace, below } = proofs()
  for (const [from, to] of [
    ["b ≤ (g", "b < (g"],
    ["q ∈ T", "q ∈ U"],
    ["cost : D → ℝ", "cost : D → ℕ"],
    ["U : Set D", "U : Set E"],
  ]) {
    assert.equal(infimumProof(proofs(source.replace(from, to)).below, [lower]), undefined, to)
  }
  for (const [from, to] of [
    ["↔ y ∈ T", "↔ y ∈ U"],
    ["= g y", "= g z"],
    ["best g T", "best g U"],
  ]) {
    assert.equal(infimumProof(proofs(source.replace(from, to)).reaches, trace), undefined, to)
  }
  lower.terms = ["floorValue g T ≤ ↑(g b)"]
  assert.equal(infimumProof(below, [lower]), undefined)
})

test("attainment rejects missing, exchanged or incomplete branches", () => {
  const { reaches, trace } = proofs()
  const [first, forward, reverse] = trace
  for (const branches of [[forward], [reverse], [reverse, forward], [forward, forward]])
    assert.equal(infimumProof(reaches, [first, ...branches]), undefined)
  first.after[1].facts.delete("hy")
  reverse.before.facts.delete("hy")
  assert.equal(infimumProof(reaches, trace), undefined)
})

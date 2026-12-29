import assert from "node:assert/strict"
import test from "node:test"
import { minimumArgument } from "../src/minima.ts"
import { parseSource } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

const source = `namespace Search
variable {D : Type*} {g : D → ℝ} {T : Set D} {p : D}
def best (cost : D → ℝ) (U : Set D) : Set D := {z ∈ U | IsMinOn cost U z}
lemma member : p ∈ best g T ↔ p ∈ T ∧ IsMinOn g T p := Iff.rfl
theorem opposite : p ∈ best (fun q => -g q) T ↔ p ∈ T ∧ IsMaxOn g T p := by
  simp only [isMinOn_iff, member, neg_le_neg_iff, isMaxOn_iff]
variable [TopologicalSpace D]
def nearby (cost : D → ℝ) (U : Set D) : Set D := {z | z ∈ U ∧ IsLocalMinOn cost U z}
theorem restrict : best g T ⊆ nearby g T :=
  fun a ha => ⟨ha.1, ha.2.isLocalMinOn⟩
theorem attained (k : IsCompact T) (n : T.Nonempty) (c : ContinuousOn g T) : (best g T).Nonempty :=
  k.exists_isMinOn n c`

function proof(name: string, code = source) {
  const d = parseSource(code).find((d) => d.name === name)
  assert.ok(d?.conclusion && d.conclusionStart && d.bodyStart && d.end)
  const tactic = d.steps.length > 0
  const local = d.body.startsWith("fun ")
  const step = d.steps[0] ?? { start: d.bodyStart, end: d.end, text: `exact ${d.body}` }
  const ref = (text: string, name = text, symbol = false) => {
    const at = symbol ? d.conclusionStart : step.start
    const expression = symbol ? d.conclusion : (d.steps[0]?.text ?? d.body)
    assert.ok(at && expression)
    const start = { line: at.line, character: at.character + expression.indexOf(text) }
    return { text, name, start, end: { ...start, character: start.character + text.length } }
  }
  const facts = new Map(Object.entries({ D: "Type u_1", g: "D → ℝ", T: "Set D" }))
  if (tactic) facts.set("p", "D")
  else facts.set("inst✝", "TopologicalSpace D")
  if (!tactic && !local)
    facts.set("k", "IsCompact T").set("n", "T.Nonempty").set("c", "ContinuousOn g T")
  const references = tactic
    ? [
        ref("isMinOn_iff"),
        ref("member", "Search.member"),
        ref("neg_le_neg_iff"),
        ref("isMaxOn_iff"),
      ]
    : local
      ? []
      : [ref("exists_isMinOn", "IsCompact.exists_isMinOn")]
  const symbols = [
    ref("best", "Search.best", true),
    tactic
      ? ref("IsMaxOn", "IsMaxOn", true)
      : local
        ? ref("nearby", "Search.nearby", true)
        : ref("Nonempty", "Set.Nonempty", true),
  ]
  const t: Trace = {
    step,
    before: { target: d.conclusion, branch: "", facts },
    after: [],
    terms: [],
    rewrites: [],
    provenance: {
      kind: tactic ? "tactic" : "term",
      target: tactic ? "goal" : local ? "term" : "declaration",
      references,
      symbols,
    },
  }
  return { d, t, symbols, references }
}

function passage(name: string, code = source) {
  const { d, t } = proof(name, code)
  const [block] = minimumArgument([t], d) ?? []
  assert.ok(block && "paragraph" in block)
  return block.paragraph.map((r) => (typeof r === "string" ? r : r.math)).join("")
}

test("minimizing a negative reverses all comparisons without dropping feasibility", () => {
  assert.match(
    passage("opposite"),
    /p \\in T.*- g .*p .*\\le - g .*q .*every q \\in T.*reverses order.*g .*q .*\\le g .*p .*maximize g on T/,
  )
  const renamed = source.replaceAll("opposite", "switchSign").replaceAll(/\bq\b/g, "w")
  assert.match(passage("switchSign", renamed), /every w \\in T/)
})

test("restriction keeps the same point and compares within the feasible set", () => {
  assert.match(
    passage("restrict"),
    /x \\in T.*g .*x .*\\le g .*y .*every y \\in T.*points of T in any neighborhood of x.*relative to T/,
  )
  const alternate = source.replace("z | z ∈ U ∧", "z ∈ U |").replace("fun a ha =>", "fun _ ha ↦")
  assert.equal(passage("restrict", alternate), passage("restrict"))
})

test("compactness, nonemptiness and continuity on the set give a feasible witness", () => {
  const reordered = source.replace(
    "attained (k : IsCompact T) (n : T.Nonempty)",
    "existsPoint (n : T.Nonempty) (k : IsCompact T)",
  )
  assert.equal(passage("existsPoint", reordered), passage("attained"))
  assert.match(
    passage("attained"),
    /T is nonempty and compact.*g is continuous on T.*extreme value theorem.*x \\in T.*g .*x .*\\le g .*y .*every y \\in T.*feasible minimizer/,
  )
})

test("all three arguments require the scoped definition and a single closed, matching proof", () => {
  for (const name of ["opposite", "restrict", "attained"]) {
    const { d, t, symbols } = proof(name)
    assert.equal(minimumArgument([t, t], d), undefined)
    for (const bad of [
      { ...t, after: [t.before] },
      { ...t, provenance: undefined },
      { ...t, before: { ...t.before, branch: "case" } },
      { ...t, before: { ...t.before, target: t.before.target.replace(" T", " U") } },
      { ...t, step: { ...t.step, text: "exact other" } },
    ])
      assert.equal(minimumArgument([bad], d), undefined)
    for (const [key, value] of [
      ["best", "Prop"],
      ["g", "D → EReal"],
      ["T", "Set E"],
    ]) {
      const changed = structuredClone(t)
      changed.before.facts.set(key, value)
      assert.equal(minimumArgument([changed], d), undefined)
    }
    const fake = proof(name, source.replace("IsMinOn cost U z", "IsMaxOn cost U z"))
    assert.equal(minimumArgument([fake.t], fake.d), undefined)
    symbols[1].name = `Other.${symbols[1].name}`
    assert.equal(minimumArgument([t], d), undefined)
    symbols.length = 0
    assert.equal(minimumArgument([t], d), undefined)
  }
})

test("reject changed objectives, sources, feasibility, projections and swapped arguments", () => {
  for (const [name, from, to] of [
    ["opposite", "cost : D → ℝ", "cost : D → EReal"],
    ["opposite", "-g q", "-g p"],
    ["opposite", "IsMaxOn g T p", "IsMaxOn g T q"],
    ["opposite", "IsMinOn g T p", "IsMinOn g T q"],
    ["opposite", "fun q => -g q", "fun p => -g p"],
    ["restrict", "nearby g T", "nearby g U"],
    ["restrict", "IsLocalMinOn cost U z", "IsLocalMinOn cost T z"],
    ["restrict", "z ∈ U ∧ ", ""],
    ["restrict", "ha.2", "ha.1"],
    ["restrict", "fun a ha", "fun g ha"],
    ["attained", "exists_isMinOn n c", "exists_isMinOn c n"],
    ["attained", "ContinuousOn g T", "ContinuousOn g U"],
  ]) {
    assert.ok(source.includes(from))
    const { d, t } = proof(name, source.replace(from, to))
    assert.equal(minimumArgument([t], d), undefined, `${name}: ${to}`)
  }
})

test("require resolved rules and the actual compactness hypotheses for this objective and set", () => {
  for (const name of ["opposite", "attained"]) {
    const { d, t, references } = proof(name)
    for (const r of references) {
      const old = r.name
      r.name = `Fake.${old}`
      assert.equal(minimumArgument([t], d), undefined)
      r.name = old
    }
    references.pop()
    assert.equal(minimumArgument([t], d), undefined)
  }
  for (const [key, value] of [
    ["inst✝", "TopologicalSpace E"],
    ["k", "IsCompact U"],
    ["n", "U.Nonempty"],
    ["c", "ContinuousOn h T"],
  ]) {
    const { d, t } = proof("attained")
    t.before.facts.set(key, value)
    assert.equal(minimumArgument([t], d), undefined)
    t.before.facts.delete(key)
    assert.equal(minimumArgument([t], d), undefined)
  }
})

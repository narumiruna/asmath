import assert from "node:assert/strict"
import test from "node:test"
import { antichainArgument } from "../src/antichain.ts"
import { parseSource } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

const source = `open Set.Notation
variable {α : Type*} {r : α → α → Prop} {s t : Set α}
def IsAntichain (r : α → α → Prop) (s : Set α) : Prop := s.Pairwise rᶜ
lemma restriction (s t : Set α) :
    @IsAntichain ↑s (r · ·) (s ↓∩ t) ↔ IsAntichain r (s ∩ t) := by
  simp [IsAntichain, Set.Pairwise]`

function sample(input = source, r = "r", s = "s", u = "t") {
  const d = parseSource(input).at(-1)
  assert.ok(d)
  const step = d.steps[0]
  const ref = (name: string) => ({ text: name, name, start: step.start, end: step.end })
  const references = step.text.slice(6, -1).split(", ").map(ref)
  const symbols = [ref("IsAntichain"), ref("IsAntichain")]
  const t: Trace = {
    step,
    before: {
      branch: "",
      facts: new Map([
        ["α", "Type u_1"],
        [r, "α → α → Prop"],
        [s, "Set α"],
        [u, "Set α"],
      ]),
      target: `IsAntichain (fun a b ↦ ${r} ↑a ↑b) (${s} ↓∩ ${u}) ↔ IsAntichain ${r} (${s} ∩ ${u})`,
    },
    after: [],
    rewrites: [],
    terms: [],
    provenance: { kind: "tactic", target: "goal", references, symbols },
  }
  return { d, t, references, symbols }
}

test("the subtype bijection preserves and reflects distinct related pairs", () => {
  const { d, t } = sample()
  const proof = JSON.stringify(antichainArgument(t, d))
  assert.match(proof, /preimage.*t.*subtype.*s.*s .*cap t/)
  assert.match(
    proof,
    /determined by its value.*relation.*r.*same order.*distinct related pairs.*both directions/,
  )
  const renamed = source
    .replace(/^def .*\n/m, "")
    .replace(/\br\b/g, "R")
    .replace(/\bs\b/g, "U")
    .replace(/\bt\b/g, "V")
    .replace("restriction", "pullback")
    .replace("IsAntichain, Set.Pairwise", "Set.Pairwise, IsAntichain")
  const alt = sample(renamed, "R", "U", "V")
  assert.match(
    JSON.stringify(antichainArgument(alt.t, alt.d)),
    /preimage.*V.*subtype.*U.*U .*cap V.*relation.*R/,
  )
})

test("reject a different definition, custom notation, or mismatched source", () => {
  for (const input of [
    source.replace("rᶜ", "r"),
    source.replace("lemma", 'local infix:67 " ↓∩ " => other\nlemma'),
    source.replace("(s t : Set α)", "(s t : Set β)"),
    source.replace("lemma", "def Set.Pairwise := False\nlemma"),
    source.replace("{r : α → α → Prop}", "{r : α → β → Prop}"),
    source.replace("↑s", "↑t"),
    source.replace("s ↓∩ t", "t ↓∩ s"),
    source.replace("s ∩ t", "t ∩ s"),
    source.replace("r · ·", "fun a b => r b a"),
    source.replace("Set.Pairwise]", "Set.Other]"),
  ]) {
    const { d, t } = sample(input)
    assert.equal(antichainArgument(t, d), undefined, input)
  }
})

test("reject crossed, inverted or shadowed arguments and incomplete evidence", () => {
  for (const change of [
    ["↑a ↑b", "↑b ↑a"],
    ["↑a ↑b", "↑b ↑b"],
    ["s ↓∩ t", "t ↓∩ s"],
    ["s ∩ t", "t ∩ s"],
    ["↔", "→"],
  ]) {
    const { d, t } = sample()
    t.before.target = t.before.target.replace(change[0], change[1])
    assert.equal(antichainArgument(t, d), undefined)
  }
  const { d, t, references, symbols } = sample()
  for (const ref of [...references, ...symbols]) {
    ref.name = `Other.${ref.text}`
    assert.equal(antichainArgument(t, d), undefined)
    ref.name = ref.text
  }
  for (const mutate of [
    (p: Trace) => p.provenance?.references?.pop(),
    (p: Trace) => p.provenance?.symbols?.pop(),
    (p: Trace) => p.after.push(p.before),
    (p: Trace) => (p.before.branch = "other"),
    (p: Trace) => (p.step.start.line += 1),
    (p: Trace) => p.before.facts.delete("r"),
    (p: Trace) => p.before.facts.set("t", "Set β"),
    (p: Trace) => (p.before.target = p.before.target.replace(/\ba\b/g, "s")),
  ]) {
    const probe = structuredClone(t)
    mutate(probe)
    assert.equal(antichainArgument(probe, d), undefined)
  }
})

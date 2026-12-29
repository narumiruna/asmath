import assert from "node:assert/strict"
import test from "node:test"
import { newtonArgument } from "../src/newton.ts"
import { parseSource, type Step } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

const section = `variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local notation "U" => EuclideanSpace ℝ I
variable {B : EuclideanSpace ℝ I →L[ℝ] H} {b : H} {c : EuclideanSpace ℝ I} {t : ℝ} {p v : LPPoint I H}
variable (hp : LPNeighborhood B b c t p) (onto : Function.Surjective B)
include hp onto`
const ratio = "lpShortRatio (Fintype.card I)"
const direction = `LPNewtonDirection B p (${ratio} * t) v`
const step = `lemma evaluate (sol : ${direction}) : lpShortStep B t p = p.shift v := by
  rw [lpShortStep, (existsUnique_lpNewtonDirection onto hp.x_pos hp.s_pos _).unique (hp.direction onto) sol]`
const it = "(lpShortIterate B t p j)"
const gap = `lemma geometric (j : ℕ) : ${it}.gap b c = ${ratio} ^ j * (Fintype.card I * t) := by
  rw [LPPoint.gap, (hp.iterate onto j).gap_eq]
  ring`

function refs({ text, start }: Pick<Step, "text" | "start">, names: string) {
  let offset = 0
  return names.split(/\s+/).map((name) => {
    const suffix = name.replace(/^Optimlib\./, "")
    const token = text.includes(suffix) ? suffix : name.slice(name.lastIndexOf(".") + 1)
    const index = text.indexOf(token, offset)
    assert.ok(index >= 0)
    offset = index + token.length
    return {
      text: token,
      name,
      start: { ...start, character: start.character + index },
      end: { ...start, character: start.character + offset },
    }
  })
}

function fixture(body: string, context = section) {
  const source = `${context}\n${body}`
  const d = parseSource(source).at(-1)
  assert.ok(d?.conclusion && d.conclusionStart)
  const [rw, ring] = d.steps
  const facts = new Map(
    Object.entries({
      I: "Type u_1",
      f: "Fintype I",
      H: "Type u_2",
      g: "NormedAddCommGroup H",
      i: "InnerProductSpace ℝ H",
      fd: "FiniteDimensional ℝ H",
      B: "U →L[ℝ] H",
      b: "H",
      c: "U",
      t: "ℝ",
      p: "LPPoint I H",
      hp: "LPNeighborhood B b c t p",
      onto: "Function.Surjective ⇑B",
      ...(ring ? { j: "ℕ" } : { v: "LPPoint I H", sol: direction }),
    }),
  )
  const goal = (target: string) => ({ facts: new Map(facts), branch: "", target })
  const head = { text: d.conclusion, start: d.conclusionStart }
  const rhs = `${ratio} ^ j * (↑(Fintype.card I) * t)`
  const rewrites = ring
    ? [`⟪c, ${it}.x⟫ - ⟪b, ${it}.y⟫ = ${rhs}`, `↑(Fintype.card I) * (${ratio} ^ j * t) = ${rhs}`]
    : ["p.shift (lpShortDirection B t p) = p.shift v", "p.shift v = p.shift v"]
  const symbols = refs(
    head,
    ring
      ? "Optimlib.lpShortIterate Optimlib.LPPoint.gap Optimlib.lpShortRatio Fintype.card Fintype.card"
      : "Optimlib.lpShortStep Optimlib.LPPoint.shift",
  )
  const references = refs(
    rw,
    ring
      ? "Optimlib.LPPoint.gap Optimlib.LPNeighborhood.iterate Optimlib.LPNeighborhood.gap_eq"
      : "Optimlib.lpShortStep Optimlib.existsUnique_lpNewtonDirection ExistsUnique.unique Optimlib.LPNeighborhood.direction",
  )
  const provenance = { kind: "tactic", target: "goal" } as const
  const trace: Trace[] = [
    {
      step: rw,
      before: goal(ring ? `${it}.gap b c = ${rhs}` : "lpShortStep B t p = p.shift v"),
      after: ring ? [goal(rewrites[1])] : [],
      terms: [],
      rewrites,
      provenance: { ...provenance, symbols, references },
    },
  ]
  if (ring)
    trace.push({
      step: ring,
      before: goal(rewrites[1]),
      after: [],
      terms: [],
      rewrites: [],
      provenance,
    })
  return { trace, run: () => newtonArgument(trace, d), refs: [...symbols, ...references] }
}

test("positive coordinates and surjectivity give uniqueness at the same Newton target", () => {
  for (const body of [
    step,
    step.replace("evaluate", "identify").replace(", (exists", ",    (exists"),
  ]) {
    const proof = JSON.stringify(fixture(body).run())
    assert.match(proof, /primal and slack coordinate positive.*surjectivity.*unique solution/)
    assert.match(
      proof,
      /chosen direction.*given direction.*v.*target.*q.*t.*uniqueness.*componentwise/,
    )
  }
  for (const body of [
    step.replace("hp.x_pos hp.s_pos", "hp.s_pos hp.x_pos"),
    step.replace("B p (", "B v ("),
    step.replace(" * t", " * j"),
    step.replace("(hp.direction onto) sol", "sol (hp.direction onto)"),
  ])
    assert.equal(fixture(body).run(), undefined)
})

test("neighborhood invariance supplies the parameter for the gap identity before regrouping", () => {
  const proof = JSON.stringify(fixture(gap).run())
  assert.match(
    proof,
    /surjective.*preserves neighborhood membership.*parameter.*q \^\{j\}.*t.*gap identity.*display/,
  )
  for (const body of [
    gap.replace(".gap b c", ".gap c b"),
    gap.replace("hp.iterate onto j", "hp.iterate onto t"),
    gap.replace("^ j", "^ t"),
  ])
    assert.equal(fixture(body).run(), undefined)
  const { trace, run } = fixture(gap)
  trace[1].before.facts.delete("hp")
  assert.equal(run(), undefined)
})

test("both arguments reject stale or shadowed hypotheses, untrusted references, and incomplete traces", () => {
  for (const body of [step, gap]) {
    for (const context of [
      section.replace("Surjective", "Injective"),
      section.replace("B b c", "B c b"),
      section.replace("include hp onto", "include hp"),
      `variable (t : ℝ)\n${section}`,
    ])
      assert.equal(fixture(body, context).run(), undefined)
    const { trace, run, refs } = fixture(body)
    for (const ref of refs) {
      const original = ref.name
      ref.name = `Other.${ref.text}`
      assert.equal(run(), undefined)
      ref.name = original
    }
    const [t] = trace
    refs[0].start.character++
    assert.equal(run(), undefined)
    refs[0].start.character--
    t.before.facts.delete("onto")
    assert.equal(run(), undefined)
    t.before.facts.set("onto", "Function.Surjective ⇑B")
    t.rewrites.reverse()
    assert.equal(run(), undefined)
    t.rewrites.reverse()
    t.after.push(t.before)
    assert.equal(run(), undefined)
  }
})

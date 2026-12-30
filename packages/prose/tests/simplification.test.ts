import assert from "node:assert/strict"
import test from "node:test"
import { compose } from "../src/paper.ts"
import { simplification } from "../src/simplification.ts"
import type { Trace } from "../src/trace.ts"

function using(target: string, term: string, names: string[], text: string): Trace {
  const start = { line: 0, character: 0 }
  const end = { line: 0, character: text.length }
  const references = names.map((name) => ({ name, text: name, start, end }))
  return {
    step: { text: `simpa using ${text}`, start, end },
    before: { branch: "", facts: new Map(), target },
    after: [],
    terms: [term],
    rewrites: [],
    provenance: { kind: "tactic", target: "goal", references, usingHover: true },
  }
}

function gap(t: Trace) {
  assert.equal(simplification(t), undefined)
  assert.deepEqual(compose([t]), [{ missing: 1, character: 0 }])
}

test("a projected equality needs the actual two linked premises", () => {
  const t = using("x = z", "x = z", ["Eq.trans"], "(a).trans b")
  t.before.facts.set("a", "x = y").set("b", "y = z")
  assert.match(JSON.stringify(compose([t])), /transitivity/)
  t.before.facts.set("b", "z = y")
  gap(t)
})

test("the entire right-hand expansion is subtracted coefficient by coefficient", () => {
  const t = using(
    "HasRightExpansion (fun s => -g s) (-u) (-v) (-w)",
    "HasRightExpansion (fun s => 0 - g s) (0 - u) (0 - v) (0 - w)",
    ["Optimlib.HasRightExpansion.const", "Optimlib.HasRightExpansion.sub"],
    "(const (0 : E)).sub hg",
  )
  t.before.facts = new Map(
    Object.entries({ hg: "HasRightExpansion g u v w", g: "ℝ → E", u: "E", v: "E", w: "E" }),
  )
  assert.match(JSON.stringify(compose([t])), /-u, -v, -w/)
  gap({ ...t, terms: ["HasRightExpansion (fun s => 0) 0 0 0"] })
  t.before.facts.set("hg", "HasRightExpansion g v u w")
  gap(t)
})

test("a geometric limit requires both strict bounds and the same multiplier", () => {
  const t = using(
    "Tendsto (fun k => r ^ k * c) atTop (𝓝 0)",
    "Tendsto (fun j => r ^ j * c) atTop (𝓝 (0 * c))",
    ["Filter.Tendsto.mul_const", "tendsto_pow_atTop_nhds_zero_of_lt_one"],
    "(tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h).mul_const c",
  )
  assert.ok(t.provenance)
  t.provenance.premises = ["0 < r", "r < 1"]
  assert.match(JSON.stringify(compose([t])), /geometric sequence/)
  gap({ ...t, terms: [t.terms[0].replace("0 * c", "0 * d")] })
  for (const bad of [["0 < r"], ["0 < r", "1 < r"], ["0 < q", "r < 1"]]) {
    t.provenance.premises = bad
    gap(t)
  }
})

test("the power rule at zero needs the exponent, the derivative and the full projected type", () => {
  const t = using(
    "fderiv ℝ (fun z => z ^ 3) 0 = 0",
    "fderiv ℝ (fun x => id x ^ 3) 0 = (3 • id 0 ^ (3 - 1)) • ContinuousLinearMap.id ℝ ℝ",
    ["hasFDerivAt_id", "HasFDerivAt.pow", "HasFDerivAt.fderiv"],
    "((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).pow 3).fderiv",
  )
  assert.match(JSON.stringify(compose([t])), /power rule/)
  gap({ ...t, terms: [] })
  gap({ ...t, terms: [t.terms[0].replace("3 - 1", "1 - 3")] })
  assert.ok(t.provenance)
  t.provenance.references?.pop()
  gap(t)
})

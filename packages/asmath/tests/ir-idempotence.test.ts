import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { decodeConclusions, extractFile, renderConclusion, renderProof } from "../src/ir.ts"

const carrier = { kind: "type" }
const order = { kind: "linearOrder", domain: 0 }
const binders = [carrier, order]

function law(op: "max" | "min") {
  const args = [{ op, order: 1 }]
  const noun = op === "max" ? "maximum" : "minimum"
  return {
    goal: { name: "Demo.diagonal", kind: "orderIdempotence", binders, args },
    proof: { rule: "self", lemma: `${op}_self`, definition: `${op}_def` },
    statement: `For every element x of a linearly ordered set, ${op}(x, x) = x.`,
    explanation: `The ${noun} selects one of its two arguments. Both arguments are x, so the result is x.`,
  }
}

const max = law("max")
const min = law("min")

test("order idempotence renders the law with or without proof evidence", () => {
  for (const { goal, proof, statement, explanation } of [max, min]) {
    const rows = [{ ...goal, proof }, goal]
    const decoded = decodeConclusions(JSON.stringify(rows))
    assert.deepEqual(decoded, rows)
    assert.deepEqual(decoded.map(renderConclusion), [statement, statement])
    assert.deepEqual(decoded.map(renderProof), [explanation, undefined])
  }
})

test("order idempotence requires one linear order and matching self and definition evidence", () => {
  for (const [{ goal, proof }, other] of [
    [max, min],
    [min, max],
  ]) {
    const [arg] = goal.args
    for (const change of [
      { name: 1 },
      { extra: true },
      { binders: [carrier] },
      { binders: [order, carrier] },
      { binders: [...binders, { kind: "assumption" }] },
      { binders: [{ ...carrier, name: "X" }, order] },
      { binders: [carrier, { ...order, kind: "partialOrder" }] },
      { binders: [carrier, { ...order, domain: 1 }] },
      { binders: [carrier, { ...order, extra: true }] },
      { args: [] },
      { args: [arg, arg] },
      { args: [{ ...arg, op: "sup" }] },
      { args: [{ ...arg, order: 0 }] },
      { args: [{ ...arg, order: "1" }] },
      { args: [{ ...arg, extra: true }] },
      { proof: null },
      { proof: { ...proof, rule: "assumption" } },
      { proof: { ...proof, lemma: undefined } },
      { proof: { ...proof, definition: undefined } },
      { proof: { ...proof, lemma: other.proof.lemma } },
      { proof: { ...proof, definition: other.proof.definition } },
      { proof: other.proof },
      { proof: { ...proof, extra: true } },
    ]) {
      const json = JSON.stringify([{ ...goal, ...change }])
      assert.throws(() => decodeConclusions(json), json)
    }
  }
})

const project = process.cwd()
const minMax = resolve(project, "Mathlib/Order/MinMax.lean")
const skip = !existsSync(minMax) && "Run from a trusted Mathlib checkout"

test("file IR distinguishes self references, other proofs and incomplete instances", {
  skip,
}, () => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/Idempotence.lean")
  const input = readFileSync(fixture, "utf8")
  const { rows } = extractFile(input, resolve(project, "AsMathIdempotence.lean"), project)
  assert.deepEqual(
    rows.map(({ conclusion: c, incomplete }) => [c.name, c.kind, incomplete]),
    [
      ["DiagonalChecks.peakTwice", "orderIdempotence", false],
      ["DiagonalChecks.troughTwice", "orderIdempotence", false],
      ["DiagonalChecks.peakBySelection", "orderIdempotence", false],
      ["DiagonalChecks.firstProjection", "unsupported", false],
      ["DiagonalChecks.unrelatedMax", "unsupported", false],
      ["DiagonalChecks.reversedPeak", "unsupported", false],
      ["DiagonalChecks.peakAssumed", "unsupported", false],
      ["DiagonalChecks.peakIndependent", "unsupported", false],
      ["DiagonalChecks.peakCommutes", "unsupported", false],
      ["DiagonalChecks.peakUnfinished", "orderIdempotence", true],
    ],
  )
  for (const [i, law] of [
    [0, max],
    [1, min],
    [2, max],
    [9, max],
  ] as const) {
    const { conclusion } = rows[i]
    const goal = { ...law.goal, name: conclusion.name }
    assert.deepEqual(conclusion, i < 2 ? { ...goal, proof: law.proof } : goal)
    assert.equal(renderConclusion(conclusion), law.statement)
    assert.equal(renderProof(conclusion), i < 2 ? law.explanation : undefined)
  }
})

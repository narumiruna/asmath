import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { decodeConclusions, extractFile, renderConclusion, renderProof } from "../src/ir.ts"

const locals = [
  { kind: "type" },
  { kind: "linearOrder", domain: 0 },
  ...["c", "a", "b"].map((name) => ({ kind: "element", domain: 0, name })),
]
const max = { op: "max", order: 1, operands: [4, 2] }
const min = { ...max, op: "min" }
function goal(relation: string, premise: number[], args: unknown[]) {
  const comparison = { kind: "comparison", order: 1, relation, args: premise }
  return { name: "N.test", kind: "extremumBound", binders: [...locals, comparison], relation, args }
}

const weak = goal("le", [3, 4], [3, max])
const lattice = {
  rule: "latticeBound",
  lemma: "le_sup_of_le_left",
  hypothesis: 5,
  comparison: "le_max_left",
}
const strict = goal("lt", [2, 3], [min, 3])
const h = { hypothesis: 5 }
const right = { lemma: "min_le_right" }
const trans = { rule: "strictTransitivity", theorem: "LT.lt.trans_le'", premises: [h, right] }

function check(statement: object, proof: object, claim: string, explanation: string) {
  const rows = [{ ...statement, proof }, statement]
  const decoded = decodeConclusions(JSON.stringify(rows))
  const text = `Let a, b, and c belong to a linearly ordered set. Suppose ${claim}`
  assert.deepEqual(decoded, rows)
  assert.deepEqual(decoded.map(renderConclusion), [text, text])
  assert.deepEqual(decoded.map(renderProof), [explanation, undefined])
}

test("component bounds render in role order with or without evidence", () => {
  check(
    weak,
    lattice,
    "a ≤ b. Then a ≤ max(b, c).",
    "The maximum is at least b. By the hypothesis, a ≤ b ≤ max(b, c).",
  )
  check(
    strict,
    trans,
    "c < a. Then min(b, c) < a.",
    "The minimum is at most c. By the hypothesis, min(b, c) ≤ c < a.",
  )
  check(
    goal("le", [4, 3], [min, 3]),
    { ...lattice, lemma: "inf_le_of_left_le", comparison: "min_le_left" },
    "b ≤ a. Then min(b, c) ≤ a.",
    "The minimum is at most b. By the hypothesis, min(b, c) ≤ b ≤ a.",
  )
  check(
    goal("lt", [3, 2], [3, max]),
    { ...trans, theorem: "LT.lt.trans_le", premises: [h, { lemma: "le_max_right" }] },
    "a < c. Then a < max(b, c).",
    "The maximum is at least c. By the hypothesis, a < c ≤ max(b, c).",
  )
})

test("component bounds reject inconsistent comparisons and evidence", () => {
  for (const row of [
    goal("le", [4, 3], [3, max]),
    goal("lt", [3, 2], [min, 3]),
    { ...weak, args: [max, 3] },
    { ...strict, args: [3, min] },
    { ...strict, relation: "le" },
    { ...weak, args: [3, { ...max, operands: [4, 4] }] },
    { ...weak, args: [3, { ...max, order: 0 }] },
    { ...weak, extra: true },
    { ...weak, proof: trans },
    { ...weak, proof: { ...lattice, lemma: "le_sup_of_le_right" } },
    { ...weak, proof: { ...lattice, comparison: "le_max_right" } },
    { ...weak, proof: { ...lattice, hypothesis: 4 } },
    { ...weak, proof: { ...lattice, extra: true } },
    { ...strict, proof: { ...trans, theorem: "LT.lt.trans_le" } },
    { ...strict, proof: { ...trans, premises: [right, h] } },
    { ...strict, proof: { ...trans, premises: [h, { lemma: "min_le_left" }] } },
    { ...strict, proof: { ...trans, premises: [h, { ...right, extra: true }] } },
  ]) {
    const json = JSON.stringify([row])
    assert.throws(() => decodeConclusions(json), json)
  }
})

const project = process.cwd()
const skip =
  !existsSync(resolve(project, "Mathlib/Order/MinMax.lean")) &&
  "Run from a trusted Mathlib checkout"

test("applications, dotted proofs, other orders and local shadows stay distinct", { skip }, () => {
  const source = readFileSync(
    new URL("../../asmath-lean/Tests/Extremum.lean", import.meta.url),
    "utf8",
  )
  const { rows } = extractFile(source, "AsMathComponents.lean", project)
  assert.deepEqual(
    rows.map(({ conclusion: c, incomplete }) => [c.name, c.kind, incomplete]),
    [
      ["Components.raised", "extremumBound", false],
      ["Components.lowered", "extremumBound", false],
      ["Components.strict", "extremumBound", false],
      ["Components.other", "extremumBound", false],
      ["Components.weakSource", "unsupported", false],
      ["Components.custom", "unsupported", false],
      ["Components.trivialLt", "unsupported", false],
      ["Components.unfinished", "extremumBound", true],
      ["Components.shadow", "unsupported", false],
    ],
  )
  const [raised, lowered, dotted, other] = rows.map((r) => r.conclusion)
  assert.equal(raised.kind, "extremumBound")
  assert.deepEqual(raised.args, [3, max])
  assert.equal(
    renderProof(raised),
    "The maximum is at least z. By the hypothesis, x ≤ z ≤ max(y, z).",
  )
  assert.equal(
    renderProof(lowered),
    "The minimum is at most z. By the hypothesis, min(y, z) ≤ z ≤ x.",
  )
  assert.equal(
    renderProof(dotted),
    "The maximum is at least x. By the hypothesis, z < x ≤ max(x, y).",
  )
  assert.equal(renderConclusion(other), renderConclusion(dotted))
  for (const row of rows.slice(3)) assert.equal(renderProof(row.conclusion), undefined)
})

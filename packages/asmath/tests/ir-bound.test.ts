import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { decodeConclusions, extractFile, renderConclusion, renderProof } from "../src/ir.ts"

const element = (name: string) => ({ kind: "element", domain: 0, name })
const order = [{ kind: "type" }, { kind: "linearOrder", domain: 0 }]
const bound = { kind: "bound", order: 1, op: "max", operands: [2, 3], bound: 4 }
const binders = [...order, element("a"), element("b"), element("c"), bound]
const max = { name: "N.bound", kind: "orderBound", binders, args: [2, 4] }
const min = { ...max, binders: binders.with(5, { ...bound, op: "min" }), args: [4, 2] }
const h = { hypothesis: 5 }
const left = { lemma: "le_max_left" }
const proof = { rule: "transitivity", theorem: "le_trans", premises: [left, h] }

function check(goal: object, [first, second]: object[], statement: string, explanation: string) {
  const rows = [
    { ...goal, proof: { ...proof, premises: [first, second] } },
    { ...goal, proof: { ...proof, theorem: "ge_trans", premises: [second, first] } },
    goal,
  ]
  const decoded = decodeConclusions(JSON.stringify(rows))
  assert.deepEqual(decoded, rows)
  assert.deepEqual(decoded.map(renderConclusion), [statement, statement, statement])
  assert.deepEqual(decoded.map(renderProof), [explanation, explanation, undefined])
}

test("order bounds retain the hypothesis with either transitivity direction or no proof", () => {
  const intro = "Let a, b, and c belong to a linearly ordered set. Suppose "
  check(
    max,
    [left, h],
    `${intro}max(a, b) ≤ c. Then a ≤ c.`,
    "The maximum is at least a. By the hypothesis, a ≤ max(a, b) ≤ c.",
  )
  check(
    { ...max, args: [3, 4] },
    [{ lemma: "le_max_right" }, h],
    `${intro}max(a, b) ≤ c. Then b ≤ c.`,
    "The maximum is at least b. By the hypothesis, b ≤ max(a, b) ≤ c.",
  )
  check(
    min,
    [h, { lemma: "min_le_left" }],
    `${intro}c ≤ min(a, b). Then c ≤ a.`,
    "The minimum is at most a. By the hypothesis, c ≤ min(a, b) ≤ a.",
  )
  check(
    { ...min, args: [4, 3] },
    [h, { lemma: "min_le_right" }],
    `${intro}c ≤ min(a, b). Then c ≤ b.`,
    "The minimum is at most b. By the hypothesis, c ≤ min(a, b) ≤ b.",
  )
})

test("operand positions determine the side and wording, not binder order or declaration name", () => {
  const locals = [element("q'"), element("U_2"), element("_p")]
  const hypothesis = { ...bound, operands: [4, 2], bound: 3 }
  check(
    { ...max, name: "le_of_le_min_left", binders: [...order, ...locals, hypothesis], args: [2, 3] },
    [{ lemma: "le_max_right" }, h],
    "Let _p, q', and U_2 belong to a linearly ordered set. Suppose max(_p, q') ≤ U_2. Then q' ≤ U_2.",
    "The maximum is at least q'. By the hypothesis, q' ≤ max(_p, q') ≤ U_2.",
  )
})

function reject(...changes: object[]) {
  for (const change of changes) {
    const json = JSON.stringify([{ ...max, ...change }])
    assert.throws(() => decodeConclusions(json), json)
  }
}

function binder(index: number, change: object) {
  return { binders: binders.with(index, { ...binders[index], ...change }) }
}

test("order bounds require three distinct named elements of the same linear order", () => {
  reject(
    { name: "  " },
    { extra: true },
    { binders: binders.slice(0, -1) },
    { binders: [...binders, bound] },
    binder(0, { name: "X" }),
    binder(1, { kind: "partialOrder" }),
    binder(1, { domain: 1 }),
    binder(3, { domain: 1 }),
    binder(4, { extra: true }),
    binder(5, { extra: true }),
  )
  for (const name of [undefined, "", "b", "max", "min", "1a", "__x", "x.y", "α"]) {
    reject(binder(2, { name }))
  }
})

test("even without proof the hypothesis and goal must agree on operator, order and endpoints", () => {
  reject(
    binder(5, { op: "sup" }),
    binder(5, { op: "min" }),
    binder(5, { order: 0 }),
    binder(5, { order: "1" }),
    binder(5, { bound: 3 }),
    { ...min, args: [2, 4] },
  )
  for (const operands of [undefined, [2], [2, 3, 4], [2, 2], [2, 4], [2, 1], [2, 5], [2, "3"]]) {
    reject(binder(5, { operands }))
  }
  for (const args of [[2], [2, 4, 3], [4, 2], [2, 3], [4, 4], [1, 4], [2.5, 4], ["2", 4]]) {
    reject({ args })
  }
})

test("transitivity requires the exact projection and hypothesis in theorem order", () => {
  reject(
    { proof: null },
    { proof: { ...proof, rule: "assumption" } },
    { proof: { ...proof, theorem: "lt_trans" } },
    { proof: { ...proof, theorem: "ge_trans" } },
    { proof: { ...proof, extra: true } },
    { ...min, proof: { ...proof, premises: [{ lemma: "min_le_left" }, h] } },
    { ...min, proof: { ...proof, premises: [h, { lemma: "min_le_right" }] } },
  )
  for (const premises of [
    [left],
    [left, h, h],
    [h, left],
    [{ lemma: "le_max_right" }, h],
    [{ lemma: "min_le_left" }, h],
    [left, { hypothesis: 4 }],
    [left, { hypothesis: "5" }],
    [{ ...left, extra: true }, h],
    [left, { ...h, extra: true }],
  ]) {
    reject({ proof: { ...proof, premises } })
  }
})

const project = process.cwd()
const skip =
  !existsSync(resolve(project, "Mathlib/Order/MinMax.lean")) &&
  "Run from a trusted Mathlib checkout"

test("bound evidence follows the chosen order, argument and actual proof", { skip }, () => {
  const source = readFileSync(
    new URL("../../asmath-lean/Tests/Bounds.lean", import.meta.url),
    "utf8",
  )
  const { rows } = extractFile(source, "AsMathBounds.lean", project)
  assert.deepEqual(
    rows.map(({ conclusion: c, incomplete }) => [c.name, c.kind, incomplete]),
    [
      ["BoundChecks.upper", "orderBound", false],
      ["BoundChecks.lower", "orderBound", false],
      ["BoundChecks.switched", "orderBound", false],
      ["BoundChecks.viaIff", "orderBound", false],
      ["BoundChecks.assumed", "le", false],
      ["BoundChecks.customOp", "unsupported", false],
      ["BoundChecks.reverseOrder", "unsupported", false],
      ["BoundChecks.customRelation", "unsupported", false],
      ["BoundChecks.unfinished", "orderBound", true],
    ],
  )
  const [upper, lower, switched, viaIff, assumed, , , , unfinished] = rows.map((r) => r.conclusion)
  assert.equal(upper.kind, "orderBound")
  assert.deepEqual(upper.binders[5], { ...bound, operands: [3, 4], bound: 2 })
  assert.deepEqual(upper.args, [4, 2])
  assert.equal(
    renderProof(upper),
    "The maximum is at least y. By the hypothesis, y ≤ max(x, y) ≤ z.",
  )
  assert.equal(lower.kind, "orderBound")
  assert.deepEqual(lower.proof, { ...proof, premises: [h, { lemma: "min_le_left" }] })
  assert.equal(switched.kind, "orderBound")
  assert.deepEqual(switched.proof, { ...proof, theorem: "ge_trans", premises: [h, left] })
  assert.equal(renderConclusion(viaIff), renderConclusion(switched))
  assert.equal(renderProof(viaIff), undefined)
  assert.equal(renderProof(assumed), "The inequality a ≤ c is a hypothesis.")
  assert.equal(renderProof(unfinished), undefined)
})

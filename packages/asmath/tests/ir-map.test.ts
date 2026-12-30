import assert from "node:assert/strict"
import test from "node:test"
import { decodeConclusions, renderConclusion, renderProof } from "../src/ir.ts"

const prefix = [
  { kind: "type" },
  { kind: "type" },
  { kind: "linearOrder", domain: 0 },
  { kind: "linearOrder", domain: 1 },
  { kind: "function", domain: 0, codomain: 1, name: "g" },
]
const elements = [
  { kind: "element", domain: 0, name: "x" },
  { kind: "element", domain: 0, name: "y" },
]
const monotone = { kind: "monotone", fn: 4, orders: [2, 3] }
const global = [...prefix, ...elements, monotone]
const reverse = [...prefix, ...elements, { ...monotone, kind: "antitone" }]
const restricted = [
  ...prefix,
  { kind: "set", domain: 0, name: "S" },
  ...elements,
  { ...monotone, set: 5 },
  { kind: "member", set: 5, element: 6 },
  { kind: "member", set: 5, element: 7 },
]
const input = (op: string, ...operands: number[]) => ({ fn: 4, arg: { op, order: 2, operands } })
const output = (op: string, ...ids: number[]) => ({
  op,
  order: 3,
  operands: ids.map((arg) => ({ fn: 4, arg })),
})
const proof = (hypothesis: number, ...cases: object[]) => ({
  rule: "mapCases",
  theorem: "le_total",
  hypothesis,
  cases,
})
const max = {
  name: "Example.renamed",
  kind: "extremumMap",
  binders: global,
  args: [input("max", 5, 6), output("max", 5, 6)],
}
const min = { ...max, args: [input("min", 5, 6), output("min", 5, 6)] }
const antiMax = { ...max, binders: reverse, args: [max.args[0], min.args[1]] }
const antiMin = { ...min, binders: reverse, args: [min.args[0], max.args[1]] }
const onMax = { ...max, binders: restricted, args: [input("max", 6, 7), output("max", 6, 7)] }
const onMin = { ...onMax, args: [input("min", 6, 7), output("min", 6, 7)] }

const maxRight = {
  le: [5, 6],
  imageLe: [5, 6],
  select: 6,
  input: "sup_of_le_right",
  output: "sup_of_le_right",
}
const maxLeft = {
  le: [6, 5],
  imageLe: [6, 5],
  select: 5,
  input: "sup_of_le_left",
  output: "sup_of_le_left",
}
const minRight = {
  le: [6, 5],
  imageLe: [6, 5],
  select: 6,
  input: "inf_of_le_right",
  output: "inf_of_le_right",
}
const minLeft = {
  le: [5, 6],
  imageLe: [5, 6],
  select: 5,
  input: "inf_of_le_left",
  output: "inf_of_le_left",
}
const reverseMax = proof(
  7,
  { ...maxRight, imageLe: [6, 5], output: "inf_of_le_right" },
  { ...maxLeft, imageLe: [5, 6], output: "inf_of_le_left" },
)
const reverseMin = proof(
  7,
  { ...minRight, imageLe: [5, 6], output: "sup_of_le_right" },
  { ...minLeft, imageLe: [6, 5], output: "sup_of_le_left" },
)
const onRight = {
  le: [7, 6],
  imageLe: [7, 6],
  select: 7,
  input: "min_eq_right",
  output: "min_eq_right",
  members: [9, 10],
}
const onLeft = {
  le: [6, 7],
  imageLe: [6, 7],
  select: 6,
  input: "min_eq_left",
  output: "min_eq_left",
  members: [10, 9],
}
const onMaxProof = proof(
  8,
  { ...onRight, le: [6, 7], imageLe: [6, 7], input: "max_eq_right", output: "max_eq_right" },
  { ...onLeft, le: [7, 6], imageLe: [7, 6], input: "max_eq_left", output: "max_eq_left" },
)

function decode(row: object) {
  return decodeConclusions(JSON.stringify([row]))[0]
}

test("all six map laws accept exact evidence or just the statement, regardless of name", () => {
  for (const [goal, evidence] of [
    [max, proof(7, maxRight, maxLeft)],
    [min, proof(7, minRight, minLeft)],
    [antiMax, reverseMax],
    [antiMin, reverseMin],
    [onMax, onMaxProof],
    [onMin, proof(8, onRight, onLeft)],
  ] as const) {
    const row = { ...goal, proof: evidence }
    const proved = decode(row)
    const unproved = decode(goal)
    assert.deepEqual(proved, row)
    assert.deepEqual(unproved, goal)
    assert.equal(renderConclusion(proved), renderConclusion(unproved))
    assert.ok(renderProof(proved))
    assert.equal(renderProof(unproved), undefined)
  }
})

test("order preservation and reversal give different image comparisons in both cases", () => {
  const same = decode({ ...max, proof: proof(7, maxRight, maxLeft) })
  const opposite = decode({ ...antiMax, proof: reverseMax })
  assert.equal(
    renderConclusion(same),
    "Let g be an order-preserving function between linearly ordered sets. For any x and y in its domain, g(max(x, y)) = max(g(x), g(y)).",
  )
  assert.equal(
    renderProof(same),
    "The function g preserves order. If x ≤ y, then max(x, y) = y and g(x) ≤ g(y). Thus g(max(x, y)) = g(y) = max(g(x), g(y)). If y ≤ x, then max(x, y) = x and g(y) ≤ g(x). Thus g(max(x, y)) = g(x) = max(g(x), g(y)). Since the order is total, these cases cover all possibilities.",
  )
  assert.equal(
    renderConclusion(opposite),
    "Let g be an order-reversing function between linearly ordered sets. For any x and y in its domain, g(max(x, y)) = min(g(x), g(y)).",
  )
  assert.equal(
    renderProof(opposite),
    "The function g reverses order. If x ≤ y, then max(x, y) = y and g(y) ≤ g(x). Thus g(max(x, y)) = g(y) = min(g(x), g(y)). If y ≤ x, then max(x, y) = x and g(x) ≤ g(y). Thus g(max(x, y)) = g(x) = min(g(x), g(y)). Since the order is total, these cases cover all possibilities.",
  )
  assert.match(
    renderProof(decode({ ...antiMin, proof: reverseMin })) ?? "",
    /If y ≤ x, then min\(x, y\) = y and g\(x\) ≤ g\(y\)/,
  )
})

test("the restricted minimum uses both memberships, not a global assumption", () => {
  const row = decode({ ...onMin, proof: proof(8, onRight, onLeft) })
  assert.equal(
    renderConclusion(row),
    "Let g be a function between linearly ordered sets. Suppose g preserves order on a subset S of its domain. For any x and y in S, g(min(x, y)) = min(g(x), g(y)).",
  )
  assert.equal(
    renderProof(row),
    "Since x and y both lie in S, g preserves their order. If y ≤ x, then min(x, y) = y and g(y) ≤ g(x). Thus g(min(x, y)) = g(y) = min(g(x), g(y)). If x ≤ y, then min(x, y) = x and g(x) ≤ g(y). Thus g(min(x, y)) = g(x) = min(g(x), g(y)). Since the order is total, these cases cover all possibilities.",
  )
})

function reject(goal: object, ...changes: object[]) {
  for (const change of changes) {
    const row = { ...goal, ...change }
    assert.throws(() => decode(row), JSON.stringify(row))
  }
}

function binder(binders: object[], index: number, change: object) {
  return { binders: binders.with(index, { ...binders[index], ...change }) }
}

test("map binders must identify two orders, one function and distinct named inputs", () => {
  reject(
    max,
    { name: "  " },
    { kind: "other" },
    { extra: true },
    { binders: global.slice(0, -1) },
    { binders: [...global, monotone] },
    binder(global, 0, { name: "A" }),
    binder(global, 1, { kind: "sort" }),
    binder(global, 2, { kind: "partialOrder" }),
    binder(global, 3, { domain: 0 }),
    binder(global, 4, { domain: 1 }),
    binder(global, 4, { codomain: 0 }),
    binder(global, 5, { domain: 1 }),
    binder(global, 6, { name: "x" }),
    binder(global, 7, { fn: 5 }),
    binder(global, 7, { orders: [3, 2] }),
    binder(global, 7, { set: 5 }),
    binder(global, 7, { kind: "strictMono" }),
  )
  for (const name of [undefined, "", "g", "x", "min", "max", "x.y", "__g", "α"]) {
    reject(onMin, binder(restricted, 5, { name }))
  }
  reject(onMin, binder(restricted, 4, { name: "min" }), binder(restricted, 7, { name: "S" }))
})

test("restricted maps require the same set and both memberships in order", () => {
  reject(
    onMin,
    { binders: restricted.slice(0, -1) },
    binder(restricted, 5, { domain: 1 }),
    binder(restricted, 8, { set: undefined }),
    binder(restricted, 8, { set: 6 }),
    binder(restricted, 9, { set: 4 }),
    binder(restricted, 10, { element: 6 }),
    { binders: [...restricted.slice(0, 9), restricted[10], restricted[9]] },
    { ...binder(restricted, 8, { kind: "antitone" }), args: [onMin.args[0], onMax.args[1]] },
  )
})

test("map arguments preserve operand order, function, order indices and operation polarity", () => {
  const lhs = input("max", 5, 6)
  const rhs = output("max", 5, 6)
  reject(
    max,
    { args: [rhs, lhs] },
    { args: [lhs, rhs, rhs] },
    { args: [input("sup", 5, 6), output("sup", 5, 6)] },
    { args: [input("max", 6, 5), output("max", 6, 5)] },
    { args: [input("max", 5, 5), output("max", 5, 5)] },
    { args: [{ ...lhs, fn: 5 }, rhs] },
    { args: [{ ...lhs, arg: { ...lhs.arg, order: 3 } }, rhs] },
    { args: [lhs, { ...rhs, order: 2 }] },
    { args: [lhs, output("max", 6, 5)] },
    { args: [lhs, { ...rhs, operands: [{ fn: 3, arg: 5 }, rhs.operands[1]] }] },
    { args: [lhs, { ...rhs, extra: true }] },
    { args: antiMax.args },
  )
  reject(antiMin, { args: min.args })
  reject(onMax, { args: max.args })
})

test("case evidence must use totality and the precise comparison and reductions for each side", () => {
  const valid = proof(7, maxRight, maxLeft)
  reject(
    max,
    { proof: null },
    { proof: { ...valid, extra: true } },
    { proof: { ...valid, theorem: "le_or_gt" } },
    { proof: { ...valid, rule: "checkedSplit" } },
    { proof: proof(8, maxRight, maxLeft) },
    { proof: proof(7, maxRight) },
    { proof: proof(7, maxLeft, maxRight) },
    { proof: proof(7, maxRight, maxRight) },
    { proof: proof(7, { ...maxRight, members: [9, 10] }, maxLeft) },
    { proof: proof(7, maxRight, { ...maxLeft, select: 6 }) },
    { proof: proof(7, { ...maxRight, le: [6, 5] }, maxLeft) },
    { proof: proof(7, maxRight, { ...maxLeft, imageLe: [5, 6] }) },
    { proof: proof(7, { ...maxRight, input: "max_eq_right" }, maxLeft) },
    { proof: proof(7, maxRight, { ...maxLeft, output: "sup_of_le_right" }) },
  )
  reject(
    antiMax,
    { proof: valid },
    { proof: proof(7, { ...reverseMax.cases[0], imageLe: [5, 6] }, reverseMax.cases[1]) },
    { proof: proof(7, reverseMax.cases[0], { ...reverseMax.cases[1], output: "sup_of_le_left" }) },
  )
})

test("restricted min keeps the original membership order despite reversing the input comparison", () => {
  reject(
    onMin,
    { proof: proof(7, onRight, onLeft) },
    { proof: proof(8, { ...onRight, members: undefined }, onLeft) },
    { proof: proof(8, { ...onRight, members: [10, 9] }, onLeft) },
    { proof: proof(8, onRight, { ...onLeft, members: [9, 10] }) },
    { proof: proof(8, onRight, { ...onLeft, input: "inf_of_le_left" }) },
    { proof: proof(8, { ...onRight, output: "inf_of_le_right" }, onLeft) },
    { proof: onMaxProof },
  )
})

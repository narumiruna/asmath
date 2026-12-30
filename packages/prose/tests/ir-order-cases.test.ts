import assert from "node:assert/strict"
import test from "node:test"
import { casesProof, casesStatement, decodeCases } from "../src/ir-cases.ts"
import {
  decodeRearrangement,
  rearrangementProof,
  rearrangementStatement,
} from "../src/ir-rearrangement.ts"

const element = (name: string) => ({ kind: "element", domain: 0, name })
const pair = [{ kind: "type" }, { kind: "linearOrder", domain: 0 }, element("y"), element("x")]
const triple = [...pair, element("z")]
const min = (a: unknown, b: unknown) => ({ op: "min", order: 1, operands: [a, b] })
const max = (a: unknown, b: unknown) => ({ op: "max", order: 1, operands: [a, b] })

const split = {
  name: "Example.choose",
  kind: "extremumCases",
  binders: pair,
  args: [
    min(3, 2),
    [
      { select: 3, relation: "le", args: [3, 2] },
      { select: 2, relation: "lt", args: [2, 3] },
    ],
  ],
}
const checked = {
  rule: "checkedSplit",
  theorem: "le_or_gt",
  cases: [
    { lemma: "min_eq_left", select: 3 },
    { lemma: "min_eq_right", select: 2, weaken: "le_of_lt" },
  ],
}
const swap = {
  name: "Example.swap",
  kind: "extremumRearrangement",
  binders: triple,
  args: [min(min(3, 2), 4), min(min(3, 4), 2)],
}
const rewrite = {
  rule: "rewrite",
  steps: [
    { lemma: "min_assoc", arguments: [3, 2, 4] },
    { lemma: "min_comm", arguments: [2, 4] },
    { lemma: "min_assoc", arguments: [3, 4, 2], reverse: true },
  ],
}

test("the first case includes equality and only the strict case needs weakening", () => {
  const dual = {
    ...split,
    args: [
      max(3, 2),
      [
        { select: 3, relation: "le", args: [2, 3] },
        { select: 2, relation: "lt", args: [3, 2] },
      ],
    ],
    proof: {
      ...checked,
      cases: [
        { lemma: "max_eq_left", select: 3 },
        { lemma: "max_eq_right", select: 2, weaken: "le_of_lt" },
      ],
    },
  }
  const rows = [{ ...split, proof: checked }, dual, split]
  const decoded = rows.map(decodeCases)
  assert.deepEqual(decoded, rows)
  const intro = "Let y and x belong to a linearly ordered set. Then either "
  const statement = `${intro}min(x, y) = x and x ≤ y, or min(x, y) = y and y < x.`
  assert.deepEqual(decoded.map(casesStatement), [
    statement,
    `${intro}max(x, y) = x and y ≤ x, or max(x, y) = y and x < y.`,
    statement,
  ])
  const alternative =
    "For an alternative proof, independently checked by Lean, compare the two elements directly."
  assert.deepEqual(decoded.map(casesProof), [
    `${alternative} In a linear order, either x ≤ y or y < x. If x ≤ y, then min(x, y) = x. If y < x, then y ≤ x, so min(x, y) = y.`,
    `${alternative} In a linear order, either y ≤ x or x < y. If y ≤ x, then max(x, y) = x. If x < y, then x ≤ y, so max(x, y) = y.`,
    undefined,
  ])
  const forward = {
    ...split,
    args: [
      min(2, 3),
      [
        { select: 2, relation: "le", args: [2, 3] },
        { select: 3, relation: "lt", args: [3, 2] },
      ],
    ],
  }
  assert.equal(
    casesStatement(decodeCases(forward)),
    `${intro}min(y, x) = y and y ≤ x, or min(y, x) = x and x < y.`,
  )
})

test("rearrangement explains both intermediate terms and the direction of each rewrite", () => {
  const dual = {
    ...swap,
    args: [max(max(4, 3), 2), max(max(4, 2), 3)],
    proof: {
      rule: "rewrite",
      steps: [
        { lemma: "max_assoc", arguments: [4, 3, 2] },
        { lemma: "max_comm", arguments: [3, 2] },
        { lemma: "max_assoc", arguments: [4, 2, 3], reverse: true },
      ],
    },
  }
  const rows = [{ ...swap, proof: rewrite }, dual, swap]
  const decoded = rows.map(decodeRearrangement)
  assert.deepEqual(decoded, rows)
  const intro = "Let y, x, and z belong to a linearly ordered set. Then "
  const statement = `${intro}min(min(x, y), z) = min(min(x, z), y).`
  assert.deepEqual(decoded.map(rearrangementStatement), [
    statement,
    `${intro}max(max(z, x), y) = max(max(z, y), x).`,
    statement,
  ])
  assert.deepEqual(decoded.map(rearrangementProof), [
    "By associativity, min(min(x, y), z) = min(x, min(y, z)). By commutativity, we can swap y and z to get min(x, min(z, y)). Applying associativity in reverse gives min(min(x, z), y).",
    "By associativity, max(max(z, x), y) = max(z, max(x, y)). By commutativity, we can swap x and y to get max(z, max(y, x)). Applying associativity in reverse gives max(max(z, y), x).",
    undefined,
  ])
})

function reject(decode: (input: unknown) => unknown, row: object, ...changes: object[]) {
  assert.deepEqual(decode(row), row)
  for (const change of changes) {
    assert.throws(() => decode({ ...row, ...change }), JSON.stringify(change))
  }
}

test("both decoders require exact records and a single order with distinct element names", () => {
  for (const [decode, row] of [
    [decodeCases, split],
    [decodeRearrangement, swap],
  ] as const) {
    const { binders, args } = row
    reject(
      decode,
      row,
      { kind: "other" },
      { name: " " },
      { extra: true },
      { binders: binders.slice(0, -1) },
      { binders: [...binders, element("w")] },
      { binders: binders.with(0, { kind: "type", name: "T" }) },
      { binders: binders.with(1, { kind: "partialOrder", domain: 0 }) },
      { binders: binders.with(1, { kind: "linearOrder", domain: 1 }) },
      { binders: binders.with(2, { ...element("y"), domain: 1 }) },
      { args: [args[0]] },
      { args: [...args, args[1]] },
      { args: [{ ...args[0], order: 0 }, args[1]] },
      { args: [{ ...args[0], op: "sup" }, args[1]] },
      { proof: null },
      { proof: undefined },
    )
    for (const name of ["", "min", "max", "α", "x.y", "y"]) {
      reject(decode, row, { binders: binders.with(-1, element(name)) })
    }
  }
})

test("cases require the exact selection, direction and strictness even without a proof", () => {
  const [term, branches] = split.args
  assert(Array.isArray(branches))
  const [first, second] = branches
  reject(
    decodeCases,
    split,
    { args: [max(3, 2), branches] },
    { args: [min(2, 3), branches] },
    { args: [term, [second, first]] },
    { args: [term, [first]] },
    { args: [term, [{ ...first, relation: "lt" }, second]] },
    { args: [term, [first, { ...second, relation: "le" }]] },
    { args: [term, [{ ...first, args: [2, 3] }, second]] },
    { args: [term, [first, { ...second, args: [3, 2] }]] },
    { args: [term, [{ ...first, select: 2 }, second]] },
    { args: [term, [first, { ...second, select: 3 }]] },
    { args: [term, [first, { ...second, extra: true }]] },
  )
  for (const id of [1, 2, 3.5, 4, "3"]) {
    const left = { ...first, select: id, args: [id, 2] }
    const right = { ...second, args: [2, id] }
    reject(decodeCases, split, { args: [min(id, 2), [left, right]] })
  }
})

test("the checked split requires both directed lemmas and le_of_lt only on the right", () => {
  const [left, right] = checked.cases
  const invalid = [
    { rule: "reference" },
    { theorem: "le_total" },
    { extra: true },
    { cases: [left] },
    { cases: [right, left] },
    { cases: [{ ...left, lemma: "max_eq_left" }, right] },
    { cases: [left, { ...right, lemma: "Other.min_eq_right" }] },
    { cases: [{ ...left, select: 2 }, right] },
    { cases: [left, { ...right, select: 3 }] },
    { cases: [{ ...left, weaken: "le_of_lt" }, right] },
    { cases: [left, { lemma: right.lemma, select: right.select }] },
    { cases: [left, { ...right, weaken: "lt_of_le" }] },
  ]
  for (const change of invalid) {
    reject(decodeCases, split, { proof: { ...checked, ...change } })
  }
})

test("rearrangement requires three distinct elements and the same operation at every level", () => {
  const [lhs, rhs] = swap.args
  reject(
    decodeRearrangement,
    swap,
    { args: [min(max(3, 2), 4), rhs] },
    { args: [min({ ...min(3, 2), order: 0 }, 4), rhs] },
    { args: [min(3, min(2, 4)), rhs] },
    { args: [lhs, max(min(3, 4), 2)] },
    { args: [lhs, min(max(3, 4), 2)] },
    { args: [lhs, min(min(4, 3), 2)] },
    { args: [lhs, min({ ...min(3, 4), extra: true }, 2)] },
    { args: [lhs, { ...rhs, order: 0 }] },
    { args: [lhs, lhs] },
  )
  for (const id of [1, 2, 3, 4.5, 5, "4"]) {
    reject(decodeRearrangement, swap, { args: [min(min(3, 2), id), min(min(3, id), 2)] })
  }
})

test("rearrangement requires the three exact applications in order and only the last reversed", () => {
  const [first, middle, last] = rewrite.steps
  const invalid = [
    { rule: "reference" },
    { extra: true },
    { steps: [first, middle] },
    { steps: [first, middle, last, last] },
    { steps: [middle, first, last] },
    { steps: [{ ...first, lemma: "max_assoc" }, middle, last] },
    { steps: [first, { ...middle, lemma: "Other.min_comm" }, last] },
    { steps: [first, middle, { ...last, lemma: "max_assoc" }] },
    { steps: [{ ...first, arguments: [3, 4, 2] }, middle, last] },
    { steps: [first, { ...middle, arguments: [4, 2] }, last] },
    { steps: [first, middle, { ...last, arguments: [3, 2, 4] }] },
    { steps: [{ ...first, reverse: false }, middle, last] },
    { steps: [first, { ...middle, reverse: true }, last] },
    { steps: [first, middle, { lemma: last.lemma, arguments: last.arguments }] },
    { steps: [first, middle, { ...last, reverse: false }] },
  ]
  for (const change of invalid) {
    reject(decodeRearrangement, swap, { proof: { ...rewrite, ...change } })
  }
})

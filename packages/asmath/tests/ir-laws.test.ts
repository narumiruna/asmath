import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { decodeConclusions, extractFile, renderConclusion, renderProof } from "../src/ir.ts"

const element = (name: string) => ({ kind: "element", domain: 0, name })
const order = [{ kind: "type" }, { kind: "linearOrder", domain: 0 }]
const min = (a: unknown, b: unknown) => ({ op: "min", order: 1, operands: [a, b] })
const max = (a: unknown, b: unknown) => ({ op: "max", order: 1, operands: [a, b] })
const branch = (x: number, y: number, select: number) => ({ le: [x, y], select })

// Binder IDs are z = 2, x = 3, y = 4. All four citations take x, y, z.
const distribution = {
  name: "Example.spread",
  kind: "extremumDistribution",
  binders: [...order, element("z"), element("x"), element("y")],
  args: [max(3, min(4, 2)), min(max(3, 4), max(3, 2))],
}
const citation = { rule: "latticeDistribution", arguments: [3, 4, 2] }
const spread = {
  ...distribution,
  proof: { ...citation, lemma: "sup_inf_left", cases: [branch(4, 2, 4), branch(2, 4, 2)] },
}
const spreadRight = {
  ...distribution,
  args: [max(min(3, 4), 2), min(max(3, 2), max(4, 2))],
  proof: { ...citation, lemma: "sup_inf_right", cases: [branch(3, 4, 3), branch(4, 3, 4)] },
}
const dual = {
  ...distribution,
  args: [min(3, max(4, 2)), max(min(3, 4), min(3, 2))],
  proof: { ...citation, lemma: "inf_sup_left", cases: [branch(4, 2, 2), branch(2, 4, 4)] },
}
const dualRight = {
  ...distribution,
  args: [min(max(3, 4), 2), max(min(3, 2), min(4, 2))],
  proof: { ...citation, lemma: "inf_sup_right", cases: [branch(3, 4, 4), branch(4, 3, 3)] },
}

// The first operand is the second declared element.
const comparison = {
  name: "Example.chain",
  kind: "extremumComparison",
  binders: [...order, element("y"), element("x")],
  args: [min(3, 2), max(3, 2)],
}
const chain = { rule: "transitivity", theorem: "le_trans" }
const throughFirst = {
  ...comparison,
  proof: { ...chain, via: 3, premises: [{ lemma: "min_le_left" }, { lemma: "le_max_left" }] },
}
const throughSecond = {
  ...comparison,
  proof: { ...chain, via: 2, premises: [{ lemma: "min_le_right" }, { lemma: "le_max_right" }] },
}

test("distribution distinguishes the fixed slot and selects the smaller or larger operand", () => {
  const rows = [spread, spreadRight, dual, dualRight, distribution]
  const decoded = decodeConclusions(JSON.stringify(rows))
  assert.deepEqual(decoded, rows)
  const intro = "Let z, x, and y belong to a linearly ordered set. Then "
  const left = `${intro}max(x, min(y, z)) = min(max(x, y), max(x, z)).`
  assert.deepEqual(decoded.map(renderConclusion), [
    left,
    `${intro}max(min(x, y), z) = min(max(x, z), max(y, z)).`,
    `${intro}min(x, max(y, z)) = max(min(x, y), min(x, z)).`,
    `${intro}min(max(x, y), z) = max(min(x, z), min(y, z)).`,
    left,
  ])
  assert.deepEqual(decoded.map(renderProof), [
    "If y ≤ z, then min(y, z) = y and max(x, y) ≤ max(x, z), so both sides equal max(x, y). If z ≤ y, then min(y, z) = z and max(x, z) ≤ max(x, y), so both sides equal max(x, z). These cases cover every possibility.",
    "If x ≤ y, then min(x, y) = x and max(x, z) ≤ max(y, z), so both sides equal max(x, z). If y ≤ x, then min(x, y) = y and max(y, z) ≤ max(x, z), so both sides equal max(y, z). These cases cover every possibility.",
    "If y ≤ z, then max(y, z) = z and min(x, y) ≤ min(x, z), so both sides equal min(x, z). If z ≤ y, then max(y, z) = y and min(x, z) ≤ min(x, y), so both sides equal min(x, y). These cases cover every possibility.",
    "If x ≤ y, then max(x, y) = y and min(x, z) ≤ min(y, z), so both sides equal min(y, z). If y ≤ x, then max(x, y) = x and min(y, z) ≤ min(x, z), so both sides equal min(x, z). These cases cover every possibility.",
    undefined,
  ])
})

test("the min-to-max chain renders only the actual intermediate element", () => {
  const rows = [throughFirst, throughSecond, comparison]
  const decoded = decodeConclusions(JSON.stringify(rows))
  assert.deepEqual(decoded, rows)
  for (const row of decoded) {
    assert.equal(
      renderConclusion(row),
      "Let y and x belong to a linearly ordered set. Then min(x, y) ≤ max(x, y).",
    )
  }
  assert.deepEqual(decoded.map(renderProof), [
    "The minimum is at most x, and the maximum is at least x. Thus min(x, y) ≤ x ≤ max(x, y).",
    "The minimum is at most y, and the maximum is at least y. Thus min(x, y) ≤ y ≤ max(x, y).",
    undefined,
  ])
})

function reject(row: object, ...changes: object[]) {
  assert.deepEqual(decodeConclusions(JSON.stringify([row])), [row])
  for (const change of changes) {
    const json = JSON.stringify([{ ...row, ...change }])
    assert.throws(() => decodeConclusions(json), json)
  }
}

function rejectProof(row: { proof: object }, ...changes: object[]) {
  reject(row, ...changes.map((change) => ({ proof: { ...row.proof, ...change } })))
}

test("both laws require a single order, distinct element names and exact fields", () => {
  for (const row of [distribution, comparison]) {
    const { binders, args } = row
    reject(
      row,
      { name: " " },
      { extra: true },
      { binders: binders.slice(0, -1) },
      { binders: [...binders, element("w")] },
      { binders: binders.with(0, { kind: "type", domain: 0 }) },
      { binders: binders.with(1, { kind: "linearOrder", domain: 1 }) },
      { binders: binders.with(1, { kind: "partialOrder", domain: 0 }) },
      { binders: binders.with(2, { ...element("w"), domain: 1 }) },
      { args: [args[0]] },
      { args: [...args, args[1]] },
      { args: args.toReversed() },
      { args: [{ ...args[0], order: 0 }, args[1]] },
      { args: [args[0], { ...args[1], order: 0 }] },
      { args: [args[0], { ...args[1], extra: true }] },
      { proof: null },
    )
    for (const name of ["", "x", "min", "max", "w.x", "α"]) {
      reject(row, { binders: binders.with(2, element(name)) })
    }
  }
})

test("distribution checks both levels on both sides even without proof", () => {
  const [lhs, rhs] = distribution.args
  reject(
    distribution,
    { args: [max(3, max(4, 2)), rhs] },
    { args: [max(3, { ...min(4, 2), order: 0 }), rhs] },
    { args: [max(3, { ...min(4, 2), operands: [4, 2, 3] }), rhs] },
    { args: [max(3, min(2, 4)), rhs] },
    { args: [max(min(4, 2), 3), rhs] },
    { args: [lhs, min(max(3, 2), max(3, 4))] },
    { args: [lhs, min(max(3, 4), max(2, 3))] },
    { args: [lhs, min(min(3, 4), max(3, 2))] },
    { args: [lhs, min(max(3, 4), { ...max(3, 2), order: 2 })] },
    { args: [lhs, min({ ...max(3, 4), extra: true }, max(3, 2))] },
    { args: [lhs, min(max(3, 4), max(3, min(2, 4)))] },
    { args: [lhs, max(max(3, 4), max(3, 2))] },
  )
  for (const id of [1, 2, 3, 4.5, 5, "4"]) {
    reject(distribution, { args: [max(3, min(id, 2)), min(max(3, id), max(3, 2))] })
  }
})

test("distribution requires the exact citation and both directed cases with their selections", () => {
  const [first, second] = spread.proof.cases
  rejectProof(
    spread,
    { extra: true },
    { rule: "latticeMonotonicity" },
    { lemma: "Other.sup_inf_left" },
    { lemma: "sup_inf_right" },
    { lemma: "inf_sup_left" },
    { arguments: [3, 4] },
    { arguments: [3, 2, 4] },
    { arguments: [3, 4, 4] },
    { arguments: [3, 4, "2"] },
    { cases: undefined },
    { cases: [first] },
    { cases: [first, second, first] },
    { cases: [first, first] },
    { cases: [second, first] },
    { cases: [branch(4, 2, 2), second] },
    { cases: [first, branch(2, 4, 3)] },
    { cases: [first, { ...second, extra: true }] },
    { cases: spreadRight.proof.cases },
  )
  rejectProof(spreadRight, { lemma: "sup_inf_left" }, { cases: dualRight.proof.cases })
  rejectProof(dual, { lemma: "inf_sup_right" }, { cases: spread.proof.cases })
  rejectProof(dualRight, { lemma: "sup_inf_right" }, { cases: spreadRight.proof.cases })
})

test("comparison requires the same two operands in the same order", () => {
  const [low, high] = comparison.args
  reject(
    comparison,
    { args: [low, low] },
    { args: [high, high] },
    { args: [low, max(2, 3)] },
    { args: [min(2, 3), high] },
    { args: [low, max(3, min(3, 2))] },
    { args: [{ ...low, operands: [3] }, high] },
    { args: [low, { ...high, operands: [3, 2, 3] }] },
  )
  for (const id of [1, 2, 3.5, 4, "3"]) {
    reject(comparison, { args: [min(id, 2), max(id, 2)] })
  }
})

test("comparison ties both exact lemmas and their order to the via ID", () => {
  const [lower, upper] = throughFirst.proof.premises
  const [otherLower, otherUpper] = throughSecond.proof.premises
  rejectProof(
    throughFirst,
    { extra: true },
    { rule: "reference" },
    { theorem: "ge_trans" },
    { theorem: "Other.le_trans" },
    { premises: [lower] },
    { premises: [lower, upper, upper] },
    { premises: [upper, lower] },
    { premises: [lower, otherUpper] },
    { premises: [otherLower, upper] },
    { premises: [{ lemma: "Other.min_le_left" }, upper] },
    { premises: [lower, { ...upper, extra: true }] },
  )
  for (const via of [undefined, 1, 2, 3.5, 4, "3"]) rejectProof(throughFirst, { via })
  rejectProof(throughSecond, { via: 3 }, { premises: [lower, upper] })
})

const project = process.cwd()
const skip =
  !existsSync(resolve(project, "Mathlib/Order/MinMax.lean")) &&
  "Run from a trusted Mathlib checkout"

test("Lean distinguishes direct proofs, statements and unsupported laws", { skip }, () => {
  const source = readFileSync(
    new URL("../../asmath-lean/Tests/OrderLaws.lean", import.meta.url),
    "utf8",
  )
  const { rows } = extractFile(source, "AsMathOrderLaws.lean", project)
  const byName = new Map(
    rows.map(({ conclusion, incomplete }) => [conclusion.name, { conclusion, incomplete }]),
  )
  function check(id: string, goal: object, incomplete = false) {
    const name = `OrderLawChecks.${id}`
    assert.deepEqual(byName.get(name), { conclusion: { ...goal, name }, incomplete }, name)
  }
  check("spread", spread)
  check("spreadRight", spreadRight)
  check("dual", dual)
  check("dualRight", dualRight)
  check("throughFirst", throughFirst)
  check("throughSecond", throughSecond)
  check("viaMax", distribution)
  check("indirect", distribution)
  check("reversedChain", comparison)
  check("indirectBound", comparison)
  check("unfinished", distribution, true)
  check("unfinishedBound", comparison, true)
  for (const id of [
    "swapped",
    "repeated",
    "extra",
    "swappedBound",
    "repeatedBound",
    "extraBound",
    "mixedOrder",
    "otherRelation",
    "otherMin",
    "otherMax",
    "otherBound",
  ]) {
    check(id, { kind: "unsupported", args: [] })
  }
})

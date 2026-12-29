import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { decodeConclusions, extractFile, renderConclusion, renderProof } from "../src/ir.ts"

const kind = "extremumMonotonicity"
const order = [{ kind: "type" }, { kind: "linearOrder", domain: 0 }]
const element = (name: string) => ({ kind: "element", domain: 0, name })
const le = (...args: number[]) => ({ kind: "comparison", relation: "le", order: 1, args })
const term = (op: string, ...operands: number[]) => ({ op, order: 1, operands })
const cite = (lemma: string, ...ids: number[]) => ({
  rule: "latticeMonotonicity",
  lemma,
  arguments: ids,
})

// The right hypothesis comes first, but the citation takes the left one first.
const binders = [...order, ...["d", "a", "c", "b"].map(element), le(5, 2), le(3, 4)]
const low = term("max", 3, 5)
const high = term("max", 4, 2)
const max = { name: "MonotonicityChecks.reordered", kind, binders, args: [low, high] }
const min = { ...max, args: [term("min", 3, 5), term("min", 4, 2)] }
const sup = cite("sup_le_sup", 3, 4, 5, 2, 7, 6)
const inf = cite("inf_le_inf", 4, 3, 2, 5, 7, 6)

const fixed = {
  name: "MonotonicityChecks.fixedRight",
  kind,
  binders: [...order, ...["z", "x", "y"].map(element), le(3, 4)],
  args: [term("min", 3, 2), term("min", 4, 2)],
}
const left = { ...fixed, name: "Demo.left", args: [term("max", 2, 3), term("max", 2, 4)] }
const supLeft = cite("sup_le_sup_left", 3, 4, 5, 2)
const infRight = cite("inf_le_inf_right", 4, 3, 2, 5)

test("monotonicity uses binder order for introductions and operand order for the bounds", () => {
  const rows = [
    { ...max, proof: sup },
    { ...min, proof: inf },
    { ...left, proof: supLeft },
    { ...fixed, proof: infRight },
    fixed,
  ]
  const decoded = decodeConclusions(JSON.stringify(rows))
  assert.deepEqual(decoded, rows)
  assert.match(renderConclusion(decoded[0]) ?? "", /^Let d, a, c, and b /)
  const statement =
    "Let z, x, and y belong to a linearly ordered set. Suppose x ≤ y. Then min(x, z) ≤ min(y, z)."
  assert.deepEqual(decoded.slice(3).map(renderConclusion), [statement, statement])
  assert.deepEqual(decoded.map(renderProof), [
    "We have a ≤ c ≤ max(c, d) and b ≤ d ≤ max(c, d). Thus max(c, d) is an upper bound for a and b, so max(a, b) ≤ max(c, d).",
    "We have min(a, b) ≤ a ≤ c and min(a, b) ≤ b ≤ d. Thus min(a, b) is a lower bound for c and d, so min(a, b) ≤ min(c, d).",
    "We have z ≤ max(z, y) and x ≤ y ≤ max(z, y). Thus max(z, y) is an upper bound for z and x, so max(z, x) ≤ max(z, y).",
    "We have min(x, z) ≤ x ≤ y and min(x, z) ≤ z. Thus min(x, z) is a lower bound for y and z, so min(x, z) ≤ min(y, z).",
    undefined,
  ])
})

function reject(goal: object, ...changes: object[]) {
  assert.deepEqual(decodeConclusions(JSON.stringify([goal])), [goal])
  for (const change of changes) {
    const json = JSON.stringify([{ ...goal, ...change }])
    assert.throws(() => decodeConclusions(json), json)
  }
}

test("even unproved monotonicity requires one order and exactly the directed comparisons", () => {
  function binder(index: number, change: object) {
    return { binders: binders.with(index, { ...binders[index], ...change }) }
  }
  reject(
    max,
    { name: "  " },
    { extra: true },
    binder(0, { extra: true }),
    binder(1, { kind: "partialOrder" }),
    binder(1, { domain: 1 }),
    binder(2, { domain: 1 }),
    binder(6, { order: 0 }),
    binder(6, { relation: "lt" }),
    binder(6, { extra: true }),
    binder(6, le(2, 5)),
    binder(6, le(3, 4)),
    { binders: binders.slice(0, -1) },
    { binders: [...binders, le(3, 2)] },
    { args: [high, low] },
    { args: [term("max", 3, 3), high], binders: binders.with(6, le(3, 2)) },
    { args: [low, term("min", 4, 2)] },
    { args: [low, { ...high, order: 0 }] },
    { args: [{ ...low, extra: true }, high] },
  )
  for (const name of [undefined, "", "b", "min", "max", "x.y", "__x", "α"]) {
    reject(max, binder(2, { name }))
  }
  for (const operands of [[3], [3, 5, 2], [5, 3], [3, 6], [3, 4.5], [3, "5"]]) {
    reject(max, { args: [{ ...low, operands }, high] })
  }
  reject(
    fixed,
    { args: [fixed.args[0], term("min", 2, 4)] },
    { binders: fixed.binders.slice(0, -1) },
  )
})

test("monotonicity checks the fixed slot, direction and each applied binder in lemma order", () => {
  reject(
    max,
    { proof: null },
    { proof: { ...sup, extra: true } },
    { proof: { ...sup, rule: "latticeBound" } },
    { proof: { ...sup, lemma: "Other.sup_le_sup" } },
    { proof: { ...sup, lemma: "inf_le_inf" } },
    { proof: cite("sup_le_sup", 3, 4, 5, 2, 6, 7) },
    { proof: cite("sup_le_sup", 3, 4, 5, 2, 7) },
    { proof: cite("sup_le_sup", 5, 2, 3, 4, 6, 7) },
  )
  reject(min, { proof: cite("inf_le_inf", 3, 4, 5, 2, 7, 6) })
  reject(
    left,
    { proof: { ...supLeft, lemma: "sup_le_sup_right" } },
    { proof: cite("sup_le_sup_left", 3, 4, 2, 5) },
    { proof: cite("sup_le_sup_left", 3, 4, 5, 4) },
  )
  reject(
    fixed,
    { proof: { ...infRight, lemma: "inf_le_inf_left" } },
    { proof: cite("inf_le_inf_right", 3, 4, 2, 5) },
    { proof: cite("inf_le_inf_right", 4, 3, 5, 2) },
  )
})

const project = process.cwd()
const skip =
  !existsSync(resolve(project, "Mathlib/Order/MinMax.lean")) &&
  "Run from a trusted Mathlib checkout"

test("monotonicity follows the actual citation, not just the statement", { skip }, () => {
  const source = readFileSync(
    new URL("../../asmath-lean/Tests/Monotonicity.lean", import.meta.url),
    "utf8",
  )
  const { rows } = extractFile(source, "AsMathMonotonicity.lean", project)
  const unsupported = (name: string) => ({
    name: `MonotonicityChecks.${name}`,
    kind: "unsupported",
    args: [],
  })
  assert.deepEqual(
    rows.map(({ conclusion, incomplete }) => [conclusion, incomplete]),
    [
      [{ ...max, proof: sup }, false],
      [{ ...max, name: "MonotonicityChecks.viaMax" }, false],
      [{ ...fixed, proof: infRight }, false],
      [{ ...fixed, name: "MonotonicityChecks.indirect" }, false],
      [unsupported("extra"), false],
      [unsupported("customOp"), false],
      [unsupported("otherMax"), false],
      [unsupported("customConclusion"), false],
      [unsupported("customPremise"), false],
      [{ ...fixed, name: "MonotonicityChecks.unfinished" }, true],
      [unsupported("strict"), false],
    ],
  )
})

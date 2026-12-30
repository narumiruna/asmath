import assert from "node:assert/strict"
import { decodeOrderPrefix, type Element, type Extremum, type OrderPrefix } from "./ir-bound.ts"

type Local = 2 | 3 | 4 | 5
type Pair = [Local, Local]
type Term = Extremum<Pair>
type Comparison = { kind: "comparison"; order: 1; relation: "le"; args: Pair }
type Lemma = "sup_le_sup" | "inf_le_inf"

export type ExtremumMonotonicity = {
  name: string
  kind: "extremumMonotonicity"
  binders: [...OrderPrefix, Comparison] | [...OrderPrefix, Element, Comparison, Comparison]
  args: [Term, Term]
  proof?: {
    rule: "latticeMonotonicity"
    lemma: `${Lemma}${"" | "_left" | "_right"}`
    arguments: number[]
  }
}

function local(value: unknown): Local {
  assert(value === 2 || value === 3 || value === 4 || value === 5)
  return value
}

function operands(value: unknown): Pair {
  assert(Array.isArray(value) && value.length === 2)
  return [local(value[0]), local(value[1])]
}

function comparison(x: Local, y: Local): Comparison {
  return { kind: "comparison", order: 1, relation: "le", args: [x, y] }
}

export function decodeMonotonicity(input: unknown): ExtremumMonotonicity {
  const { value, name, args, binders, prefix, element } = decodeOrderPrefix(input, 6, 8)
  const triple: OrderPrefix = [...prefix, element(4)]
  const op: unknown = args[0]?.op
  assert(op === "max" || op === "min")
  const low = operands(args[0]?.operands)
  const high = operands(args[1]?.operands)
  const [a, b] = low
  const [c, d] = high
  const ids = new Set([...low, ...high])
  const max = op === "max"
  const lemma = max ? "sup_le_sup" : "inf_le_inf"
  const rule = "latticeMonotonicity"
  let expected: ExtremumMonotonicity["binders"]
  let proof: ExtremumMonotonicity["proof"]
  if (a === c || b === d) {
    assert(ids.size === 3 && !ids.has(5))
    const left = a === c
    const fixed = left ? a : b
    const change = left ? comparison(b, d) : comparison(a, c)
    const [x, y] = change.args
    expected = [...triple, change]
    proof = {
      rule,
      lemma: `${lemma}_${left ? "left" : "right"}`,
      arguments: max ? [x, y, 5, fixed] : [y, x, fixed, 5],
    }
  } else {
    assert(ids.size === 4)
    const left = comparison(a, c)
    const right = comparison(b, d)
    // Hypotheses can be declared in either order, but the lemma takes the left one first.
    const swapped = binders[6]?.args?.[0] === b
    expected = [...triple, element(5), swapped ? right : left, swapped ? left : right]
    proof = {
      rule,
      lemma,
      arguments: [...(max ? [a, c, b, d] : [c, a, d, b]), ...(swapped ? [7, 6] : [6, 7])],
    }
  }
  const row: ExtremumMonotonicity = {
    name,
    kind: "extremumMonotonicity",
    binders: expected,
    args: [
      { op, order: 1, operands: low },
      { op, order: 1, operands: high },
    ],
  }
  if ("proof" in value) row.proof = proof
  assert.deepEqual(value, row)
  return row
}

function terms({ binders, args }: ExtremumMonotonicity) {
  const names = binders.flatMap((b) => (b.kind === "element" ? [b.name] : []))
  const label = (id: Local) => names[id - 2]
  const [low, high] = args.map((term) => term.operands.map(label))
  const op = args[0].op
  const lhs = `${op}(${low.join(", ")})`
  const rhs = `${op}(${high.join(", ")})`
  return { names, label, low, high, lhs, rhs, goal: `${lhs} ≤ ${rhs}` }
}

export function monotonicityStatement(row: ExtremumMonotonicity): string {
  const { names, label, goal } = terms(row)
  const list = `${names.slice(0, -1).join(", ")}, and ${names.at(-1)}`
  const premises = row.binders.flatMap((b) =>
    b.kind === "comparison" ? [b.args.map(label).join(" ≤ ")] : [],
  )
  return `Let ${list} belong to a linearly ordered set. Suppose ${premises.join(" and ")}. Then ${goal}.`
}

export function monotonicityProof(row: ExtremumMonotonicity): string | undefined {
  if (!row.proof) return
  const { low, high, lhs, rhs, goal } = terms(row)
  const max = row.args[0].op === "max"
  const bound = max ? rhs : lhs
  const chains = low.map((x, i) => {
    const y = high[i]
    const fixed = row.args[0].operands[i] === row.args[1].operands[i]
    const step = fixed ? x : `${x} ≤ ${y}`
    return max ? `${step} ≤ ${bound}` : `${bound} ≤ ${step}`
  })
  const role = max ? "an upper" : "a lower"
  const pair = (max ? low : high).join(" and ")
  return `We have ${chains.join(" and ")}. Thus ${bound} is ${role} bound for ${pair}, so ${goal}.`
}

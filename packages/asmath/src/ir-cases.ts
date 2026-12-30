import assert from "node:assert/strict"
import { decodeOrderPrefix, type Extremum, type PairPrefix } from "./ir-bound.ts"

type Local = 2 | 3
type Branch<R extends "le" | "lt"> = { select: Local; relation: R; args: [Local, Local] }

export type ExtremumCases = {
  name: string
  kind: "extremumCases"
  binders: PairPrefix
  args: [Extremum<[Local, Local]>, [Branch<"le">, Branch<"lt">]]
  proof?: {
    rule: "checkedSplit"
    theorem: "le_or_gt"
    cases: [
      { lemma: `${Extremum["op"]}_eq_left`; select: Local },
      { lemma: `${Extremum["op"]}_eq_right`; select: Local; weaken: "le_of_lt" },
    ]
  }
}

export function decodeCases(input: unknown): ExtremumCases {
  const { value, name, args, prefix } = decodeOrderPrefix(input, 4)
  const op: unknown = args[0]?.op
  assert(op === "min" || op === "max")
  const a: unknown = args[0]?.operands?.[0]
  assert(a === 2 || a === 3)
  const b = a === 2 ? 3 : 2
  const [p, q]: [Local, Local] = op === "min" ? [a, b] : [b, a]
  const row: ExtremumCases = {
    name,
    kind: "extremumCases",
    binders: prefix,
    args: [
      { op, order: 1, operands: [a, b] },
      [
        { select: a, relation: "le", args: [p, q] },
        { select: b, relation: "lt", args: [q, p] },
      ],
    ],
  }
  if ("proof" in value) {
    row.proof = {
      rule: "checkedSplit",
      theorem: "le_or_gt",
      cases: [
        { lemma: `${op}_eq_left`, select: a },
        { lemma: `${op}_eq_right`, select: b, weaken: "le_of_lt" },
      ],
    }
  }
  assert.deepEqual(value, row)
  return row
}

function terms({ binders, args }: ExtremumCases) {
  const [term, [first, second]] = args
  const label = (id: Local) => binders[id].name
  const expr = `${term.op}(${term.operands.map(label).join(", ")})`
  const [p, q] = first.args.map(label)
  return {
    left: `${expr} = ${label(first.select)}`,
    right: `${expr} = ${label(second.select)}`,
    le: `${p} ≤ ${q}`,
    lt: `${q} < ${p}`,
    weakened: `${q} ≤ ${p}`,
  }
}

export function casesStatement(row: ExtremumCases): string {
  const [, , a, b] = row.binders
  const { left, right, le, lt } = terms(row)
  return `Let ${a.name} and ${b.name} belong to a linearly ordered set. Then either ${left} and ${le}, or ${right} and ${lt}.`
}

export function casesProof(row: ExtremumCases): string | undefined {
  if (!row.proof) return
  const { left, right, le, lt, weakened } = terms(row)
  return `For an alternative proof, independently checked by Lean, compare the two elements directly. In a linear order, either ${le} or ${lt}. If ${le}, then ${left}. If ${lt}, then ${weakened}, so ${right}.`
}

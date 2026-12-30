import assert from "node:assert/strict"
import { decodeOrderPrefix, type Extremum, type PairPrefix } from "./ir-bound.ts"

type Local = 2 | 3
type Term = Extremum<[Local, Local]>

export type ExtremumComparison = {
  name: string
  kind: "extremumComparison"
  binders: PairPrefix
  args: [Term, Term]
  proof?: {
    rule: "transitivity"
    theorem: "le_trans"
    via: Local
    premises:
      | [{ lemma: "min_le_left" }, { lemma: "le_max_left" }]
      | [{ lemma: "min_le_right" }, { lemma: "le_max_right" }]
  }
}

export function decodeComparison(input: unknown): ExtremumComparison {
  const { value, name, args, prefix } = decodeOrderPrefix(input, 4)
  const a: unknown = args[0]?.operands?.[0]
  assert(a === 2 || a === 3)
  const b = a === 2 ? 3 : 2
  const row: ExtremumComparison = {
    name,
    kind: "extremumComparison",
    binders: prefix,
    args: [
      { op: "min", order: 1, operands: [a, b] },
      { op: "max", order: 1, operands: [a, b] },
    ],
  }
  if ("proof" in value) {
    const { proof } = value
    assert(proof && typeof proof === "object" && "via" in proof)
    const { via } = proof
    assert(via === 2 || via === 3)
    row.proof = {
      rule: "transitivity",
      theorem: "le_trans",
      via,
      premises:
        via === a
          ? [{ lemma: "min_le_left" }, { lemma: "le_max_left" }]
          : [{ lemma: "min_le_right" }, { lemma: "le_max_right" }],
    }
  }
  assert.deepEqual(value, row)
  return row
}

function terms({ binders, args }: ExtremumComparison) {
  const label = (id: Local) => binders[id].name
  return args.map(({ op, operands }) => `${op}(${operands.map(label).join(", ")})`)
}

export function comparisonStatement(row: ExtremumComparison): string {
  const [, , a, b] = row.binders
  const [min, max] = terms(row)
  return `Let ${a.name} and ${b.name} belong to a linearly ordered set. Then ${min} ≤ ${max}.`
}

export function comparisonProof(row: ExtremumComparison): string | undefined {
  if (!row.proof) return
  const via = row.binders[row.proof.via].name
  const [min, max] = terms(row)
  return `The minimum is at most ${via}, and the maximum is at least ${via}. Thus ${min} ≤ ${via} ≤ ${max}.`
}

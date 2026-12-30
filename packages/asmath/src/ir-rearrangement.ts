import assert from "node:assert/strict"
import {
  decodeOrderPrefix,
  type Extremum,
  type Local,
  local,
  type OrderPrefix,
} from "./ir-bound.ts"

type Term = Extremum<[Extremum, Local]>
type Associate = { lemma: `${Extremum["op"]}_assoc`; arguments: [Local, Local, Local] }

export type ExtremumRearrangement = {
  name: string
  kind: "extremumRearrangement"
  binders: OrderPrefix
  args: [Term, Term]
  proof?: {
    rule: "rewrite"
    steps: [
      Associate,
      { lemma: `${Extremum["op"]}_comm`; arguments: [Local, Local] },
      Associate & { reverse: true },
    ]
  }
}

export function decodeRearrangement(input: unknown): ExtremumRearrangement {
  const { value, name, args, prefix, element } = decodeOrderPrefix(input, 5)
  const op: unknown = args[0]?.op
  assert(op === "min" || op === "max")
  const operands = args[0]?.operands
  const a = local(operands?.[0]?.operands?.[0])
  const b = local(operands?.[0]?.operands?.[1])
  const c = local(operands?.[1])
  assert(new Set([a, b, c]).size === 3)

  const term = (inner: Local, outer: Local): Term => ({
    op,
    order: 1,
    operands: [{ op, order: 1, operands: [a, inner] }, outer],
  })
  const row: ExtremumRearrangement = {
    name,
    kind: "extremumRearrangement",
    binders: [...prefix, element(4)],
    args: [term(b, c), term(c, b)],
  }
  if ("proof" in value) {
    row.proof = {
      rule: "rewrite",
      steps: [
        { lemma: `${op}_assoc`, arguments: [a, b, c] },
        { lemma: `${op}_comm`, arguments: [b, c] },
        { lemma: `${op}_assoc`, arguments: [a, c, b], reverse: true },
      ],
    }
  }
  assert.deepEqual(value, row)
  return row
}

function terms({ binders, args }: ExtremumRearrangement) {
  return args.map(({ op, operands: [inner, outer] }) => {
    const [a, b] = inner.operands.map((id) => binders[id].name)
    return `${op}(${op}(${a}, ${b}), ${binders[outer].name})`
  })
}

export function rearrangementStatement(row: ExtremumRearrangement): string {
  const [, , a, b, c] = row.binders
  const [lhs, rhs] = terms(row)
  return `Let ${a.name}, ${b.name}, and ${c.name} belong to a linearly ordered set. Then ${lhs} = ${rhs}.`
}

export function rearrangementProof(row: ExtremumRearrangement): string | undefined {
  if (!row.proof) return
  const [lhs, rhs] = terms(row)
  const { op } = row.args[0]
  const [a, b, c] = row.proof.steps[0].arguments.map((id) => row.binders[id].name)
  const first = `${op}(${a}, ${op}(${b}, ${c}))`
  const second = `${op}(${a}, ${op}(${c}, ${b}))`
  return `By associativity, ${lhs} = ${first}. By commutativity, we can swap ${b} and ${c} to get ${second}. Applying associativity in reverse gives ${rhs}.`
}

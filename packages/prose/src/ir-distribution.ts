import assert from "node:assert/strict"
import {
  decodeOrderPrefix,
  type Extremum,
  type Local,
  local,
  type OrderPrefix,
} from "./ir-bound.ts"

type Case = { le: [Local, Local]; select: Local }
type Left = Extremum<[Local, Extremum] | [Extremum, Local]>
type Right = Extremum<[Extremum, Extremum]>

export type ExtremumDistribution = {
  name: string
  kind: "extremumDistribution"
  binders: OrderPrefix
  args: [Left, Right]
  proof?: {
    rule: "latticeDistribution"
    lemma: `${"sup_inf" | "inf_sup"}_${"left" | "right"}`
    arguments: [Local, Local, Local]
    cases: [Case, Case]
  }
}

export function decodeDistribution(input: unknown): ExtremumDistribution {
  const { value, name, args, prefix, element } = decodeOrderPrefix(input, 5)
  const f: unknown = args[0]?.op
  assert(f === "max" || f === "min")
  const g = f === "max" ? "min" : "max"
  const operands = args[0]?.operands
  assert(Array.isArray(operands) && operands.length === 2)
  const [u, v] = operands
  const left = typeof u === "number"
  const fixed = local(left ? u : v)
  const pair = left ? v : u
  const x = local(pair?.operands?.[0])
  const y = local(pair?.operands?.[1])
  assert(new Set([fixed, x, y]).size === 3)

  const inner: Extremum = { op: g, order: 1, operands: [x, y] }
  const apply = (id: Local): Extremum => ({
    op: f,
    order: 1,
    operands: left ? [fixed, id] : [id, fixed],
  })
  const row: ExtremumDistribution = {
    name,
    kind: "extremumDistribution",
    binders: [...prefix, element(4)],
    args: [
      { op: f, order: 1, operands: left ? [fixed, inner] : [inner, fixed] },
      { op: g, order: 1, operands: [apply(x), apply(y)] },
    ],
  }
  if ("proof" in value) {
    row.proof = {
      rule: "latticeDistribution",
      lemma: `${f === "max" ? "sup_inf" : "inf_sup"}_${left ? "left" : "right"}`,
      arguments: left ? [fixed, x, y] : [x, y, fixed],
      cases: [
        { le: [x, y], select: g === "min" ? x : y },
        { le: [y, x], select: g === "min" ? y : x },
      ],
    }
  }
  assert.deepEqual(value, row)
  return row
}

function term(binders: OrderPrefix, expr: Local | Extremum | Left | Right): string {
  if (typeof expr === "number") return binders[expr].name
  const [a, b] = expr.operands
  return `${expr.op}(${term(binders, a)}, ${term(binders, b)})`
}

export function distributionStatement({ binders, args }: ExtremumDistribution): string {
  const [, , a, b, c] = binders
  const [lhs, rhs] = args.map((expr) => term(binders, expr))
  return `Let ${a.name}, ${b.name}, and ${c.name} belong to a linearly ordered set. Then ${lhs} = ${rhs}.`
}

export function distributionProof(row: ExtremumDistribution): string | undefined {
  const { binders, args, proof } = row
  if (!proof) return
  const [x, y] = proof.cases[0].le
  const inner = `${args[1].op}(${binders[x].name}, ${binders[y].name})`
  const [fx, fy] = args[1].operands.map((expr) => term(binders, expr))
  const image = (id: Local) => (id === x ? fx : fy)
  const cases = proof.cases.map(({ le: [low, high], select }) => {
    const condition = `${binders[low].name} ≤ ${binders[high].name}`
    const step = `${inner} = ${binders[select].name} and ${image(low)} ≤ ${image(high)}`
    return `If ${condition}, then ${step}, so both sides equal ${image(select)}.`
  })
  return `${cases.join(" ")} These cases cover every possibility.`
}

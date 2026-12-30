import assert from "node:assert/strict"
import type { Element } from "./ir-bound.ts"

type Op = "max" | "min"
type Id = 5 | 6 | 7
type Pair = [Id, Id]
type Image = { fn: 4; arg: Id }
type Prefix = [
  { kind: "type" },
  { kind: "type" },
  { kind: "linearOrder"; domain: 0 },
  { kind: "linearOrder"; domain: 1 },
  { kind: "function"; domain: 0; codomain: 1; name: string },
]
type Global = [
  ...Prefix,
  Element,
  Element,
  { kind: "monotone" | "antitone"; fn: 4; orders: [2, 3] },
]
type Restricted = [
  ...Prefix,
  { kind: "set"; domain: 0; name: string },
  Element,
  Element,
  { kind: "monotone"; fn: 4; orders: [2, 3]; set: 5 },
  { kind: "member"; set: 5; element: 6 },
  { kind: "member"; set: 5; element: 7 },
]
type Side = "right" | "left"
type Lemma = `${"sup_of_le" | "inf_of_le" | "max_eq" | "min_eq"}_${Side}`
type Branch = {
  le: Pair
  imageLe: Pair
  select: Id
  input: Lemma
  output: Lemma
  members?: [9, 10] | [10, 9]
}

export type ExtremumMap = {
  name: string
  kind: "extremumMap"
  binders: Global | Restricted
  args: [
    { fn: 4; arg: { op: Op; order: 2; operands: Pair } },
    { op: Op; order: 3; operands: [Image, Image] },
  ]
  proof?: {
    rule: "mapCases"
    theorem: "le_total"
    hypothesis: 7 | 8
    cases: [Branch, Branch]
  }
}

export function decodeMap(value: unknown): ExtremumMap {
  assert(
    value && typeof value === "object" && "name" in value && "args" in value && "binders" in value,
  )
  const { name, args, binders } = value
  assert(typeof name === "string" && name.trim().length > 0)
  assert(Array.isArray(args) && args.length === 2)
  assert(Array.isArray(binders) && (binders.length === 8 || binders.length === 11))
  const names = new Set(["max", "min"])
  const label = (index: number): string => {
    const name: unknown = binders[index]?.name
    assert(typeof name === "string" && /^_?[A-Za-z][A-Za-z0-9_']*$/.test(name) && !names.has(name))
    names.add(name)
    return name
  }
  const prefix: Prefix = [
    { kind: "type" },
    { kind: "type" },
    { kind: "linearOrder", domain: 0 },
    { kind: "linearOrder", domain: 1 },
    { kind: "function", domain: 0, codomain: 1, name: label(4) },
  ]
  const restricted = binders.length === 11
  const [x, y]: Pair = restricted ? [6, 7] : [5, 6]
  const a: Element = { kind: "element", domain: 0, name: label(x) }
  const b: Element = { kind: "element", domain: 0, name: label(y) }
  const reverse = !restricted && binders[7]?.kind === "antitone"
  const input: unknown = args[0]?.arg?.op
  assert(input === "max" || input === "min")
  const output = reverse ? (input === "max" ? "min" : "max") : input
  const row: ExtremumMap = {
    name,
    kind: "extremumMap",
    binders: restricted
      ? [
          ...prefix,
          { kind: "set", domain: 0, name: label(5) },
          a,
          b,
          { kind: "monotone", fn: 4, orders: [2, 3], set: 5 },
          { kind: "member", set: 5, element: 6 },
          { kind: "member", set: 5, element: 7 },
        ]
      : [...prefix, a, b, { kind: reverse ? "antitone" : "monotone", fn: 4, orders: [2, 3] }],
    args: [
      { fn: 4, arg: { op: input, order: 2, operands: [x, y] } },
      {
        op: output,
        order: 3,
        operands: [
          { fn: 4, arg: x },
          { fn: 4, arg: y },
        ],
      },
    ],
  }
  if ("proof" in value) {
    const lemma = (op: Op, side: Side): Lemma => {
      if (restricted) return `${op}_eq_${side}`
      return op === "max" ? `sup_of_le_${side}` : `inf_of_le_${side}`
    }
    const branch = (side: Side): Branch => {
      const right = side === "right"
      const [other, select] = right ? [x, y] : [y, x]
      const le: Pair = input === "max" ? [other, select] : [select, other]
      const result: Branch = {
        le,
        imageLe: reverse ? [le[1], le[0]] : le,
        select,
        input: lemma(input, side),
        output: lemma(output, side),
      }
      // Membership witnesses follow the application order before the dual cast, even for min.
      if (restricted) result.members = right ? [9, 10] : [10, 9]
      return result
    }
    row.proof = {
      rule: "mapCases",
      theorem: "le_total",
      hypothesis: restricted ? 8 : 7,
      cases: [branch("right"), branch("left")],
    }
  }
  assert.deepEqual(value, row)
  return row
}

function terms({ binders, args }: ExtremumMap) {
  const f = binders[4].name
  const set = binders[5].kind === "set" ? binders[5].name : undefined
  const reverse = binders[7].kind === "antitone"
  const label = (id: Id) => {
    const binder = binders[id]
    assert(binder.kind === "element")
    return binder.name
  }
  const image = (id: Id) => `${f}(${label(id)})`
  const [a, b] = args[0].arg.operands.map(label)
  const input = `${args[0].arg.op}(${a}, ${b})`
  const output = `${args[1].op}(${args[1].operands.map(({ arg }) => image(arg)).join(", ")})`
  return { f, set, reverse, label, image, a, b, input, output }
}

export function mapStatement(row: ExtremumMap): string {
  const { f, set, reverse, a, b, input, output } = terms(row)
  const assumption = set
    ? `Let ${f} be a function between linearly ordered sets. Suppose ${f} preserves order on a subset ${set} of its domain.`
    : `Let ${f} be an order-${reverse ? "reversing" : "preserving"} function between linearly ordered sets.`
  return `${assumption} For any ${a} and ${b} in ${set ?? "its domain"}, ${f}(${input}) = ${output}.`
}

export function mapProof(row: ExtremumMap): string | undefined {
  if (!row.proof) return
  const { f, set, reverse, label, image, a, b, input, output } = terms(row)
  const reason = set
    ? `Since ${a} and ${b} both lie in ${set}, ${f} preserves their order.`
    : `The function ${f} ${reverse ? "reverses" : "preserves"} order.`
  const cases = row.proof.cases.map(({ le, imageLe, select }) => {
    const comparison = le.map(label).join(" ≤ ")
    const mapped = imageLe.map(image).join(" ≤ ")
    return `If ${comparison}, then ${input} = ${label(select)} and ${mapped}. Thus ${f}(${input}) = ${image(select)} = ${output}.`
  })
  return `${reason} ${cases.join(" ")} Since the order is total, these cases cover all possibilities.`
}

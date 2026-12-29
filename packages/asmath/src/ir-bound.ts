import assert from "node:assert/strict"

export type Local = 2 | 3 | 4
export type Element = { kind: "element"; domain: 0; name: string }
type Lemma = { lemma: "le_max_left" | "le_max_right" | "min_le_left" | "min_le_right" }
type Hypothesis = { hypothesis: 5 }

export type PairPrefix = [{ kind: "type" }, { kind: "linearOrder"; domain: 0 }, Element, Element]
export type OrderPrefix = [...PairPrefix, Element]

export type OrderBound = {
  name: string
  kind: "orderBound"
  binders: [
    ...OrderPrefix,
    { kind: "bound"; order: 1; op: "max" | "min"; operands: [Local, Local]; bound: Local },
  ]
  args: [Local, Local]
  proof?: {
    rule: "transitivity"
    theorem: "le_trans" | "ge_trans"
    premises: [Lemma, Hypothesis] | [Hypothesis, Lemma]
  }
}

type Relation = "le" | "lt"
export type Extremum<Pair extends [unknown, unknown] = [Local, Local]> = {
  op: "max" | "min"
  order: 1
  operands: Pair
}

export type ExtremumBound = {
  name: string
  kind: "extremumBound"
  binders: [
    ...OrderPrefix,
    { kind: "comparison"; order: 1; relation: Relation; args: [Local, Local] },
  ]
  relation: Relation
  args: [Local, Extremum] | [Extremum, Local]
  proof?:
    | {
        rule: "latticeBound"
        lemma:
          | "le_sup_of_le_left"
          | "le_sup_of_le_right"
          | "inf_le_of_left_le"
          | "inf_le_of_right_le"
        hypothesis: 5
        comparison: Lemma["lemma"]
      }
    | {
        rule: "strictTransitivity"
        theorem: "LT.lt.trans_le" | "LT.lt.trans_le'"
        premises: [Hypothesis, Lemma]
      }
}

export function local(value: unknown): Local {
  assert(value === 2 || value === 3 || value === 4)
  return value
}

export function decodeOrderPrefix(value: unknown, ...lengths: number[]) {
  assert(
    value && typeof value === "object" && "name" in value && "args" in value && "binders" in value,
  )
  const { name, args, binders } = value
  assert(typeof name === "string" && name.trim().length > 0)
  assert(Array.isArray(args) && args.length === 2)
  assert(Array.isArray(binders) && lengths.includes(binders.length))
  const names = new Set(["max", "min"])
  const element = (index: number): Element => {
    const name: unknown = binders[index]?.name
    assert(typeof name === "string" && /^_?[A-Za-z][A-Za-z0-9_']*$/.test(name) && !names.has(name))
    names.add(name)
    return { kind: "element", domain: 0, name }
  }

  const prefix: PairPrefix = [
    { kind: "type" },
    { kind: "linearOrder", domain: 0 },
    element(2),
    element(3),
  ]
  return { value, name, args, binders, prefix, element }
}

function decodePrefix(input: unknown) {
  const { value, name, args, binders, prefix, element } = decodeOrderPrefix(input, 6)
  const triple: OrderPrefix = [...prefix, element(4)]
  return { value, name, args, prefix: triple, last: binders[5] }
}

function decodeRoles(op: unknown, operands: unknown, external: unknown, component: unknown) {
  assert(op === "max" || op === "min")
  assert(Array.isArray(operands) && operands.length === 2)
  const left = local(operands[0])
  const right = local(operands[1])
  const bound = local(external)
  assert(new Set([left, right, bound]).size === 3)
  const selected = local(component)
  assert(selected === left || selected === right)
  const max = op === "max"
  const side = selected === left ? "left" : "right"
  const lemma: Lemma = { lemma: max ? `le_max_${side}` : `min_le_${side}` }
  const term: Extremum = { op, order: 1, operands: [left, right] }
  return { term, bound, selected, max, side, lemma } as const
}

export function decodeBound(input: unknown): OrderBound {
  const { value, name, args, prefix, last } = decodePrefix(input)
  const { term, bound, selected, max, lemma } = decodeRoles(
    last?.op,
    last?.operands,
    last?.bound,
    args[last?.op === "max" ? 0 : 1],
  )
  const row: OrderBound = {
    name,
    kind: "orderBound",
    binders: [...prefix, { kind: "bound", order: 1, op: term.op, operands: term.operands, bound }],
    args: max ? [selected, bound] : [bound, selected],
  }
  if ("proof" in value) {
    const { proof } = value
    assert(proof && typeof proof === "object" && "theorem" in proof)
    const { theorem } = proof
    assert(theorem === "le_trans" || theorem === "ge_trans")
    const hypothesis: Hypothesis = { hypothesis: 5 }
    const lemmaFirst = max ? theorem === "le_trans" : theorem === "ge_trans"
    row.proof = {
      rule: "transitivity",
      theorem,
      premises: lemmaFirst ? [lemma, hypothesis] : [hypothesis, lemma],
    }
  }
  assert.deepEqual(value, row)
  return row
}

export function decodeExtremumBound(input: unknown): ExtremumBound {
  const { value, name, args, prefix, last } = decodePrefix(input)
  assert("relation" in value)
  const { relation } = value
  assert(relation === "le" || relation === "lt")
  const index = typeof args[0] === "number" ? 1 : 0
  const goal = args[index]
  const { term, bound, selected, max, side, lemma } = decodeRoles(
    goal?.op,
    goal?.operands,
    args[1 - index],
    last?.args?.[index],
  )
  const row: ExtremumBound = {
    name,
    kind: "extremumBound",
    binders: [
      ...prefix,
      { kind: "comparison", order: 1, relation, args: max ? [bound, selected] : [selected, bound] },
    ],
    relation,
    args: max ? [bound, term] : [term, bound],
  }
  if ("proof" in value) {
    row.proof =
      relation === "le"
        ? {
            rule: "latticeBound",
            lemma: max ? `le_sup_of_le_${side}` : `inf_le_of_${side}_le`,
            hypothesis: 5,
            comparison: lemma.lemma,
          }
        : {
            rule: "strictTransitivity",
            theorem: max ? "LT.lt.trans_le" : "LT.lt.trans_le'",
            premises: [{ hypothesis: 5 }, lemma],
          }
  }
  assert.deepEqual(value, row)
  return row
}

function terms({ binders, args }: OrderBound) {
  const { op, operands, bound } = binders[5]
  const a = binders[operands[0]].name
  const b = binders[operands[1]].name
  const c = binders[bound].name
  const max = op === "max"
  const hypothesis = max ? `max(${a}, ${b}) ≤ ${c}` : `${c} ≤ min(${a}, ${b})`
  const selected = binders[args[max ? 0 : 1]].name
  return { a, b, c, max, hypothesis, selected }
}

export function boundStatement(row: OrderBound): string {
  const { a, b, c, max, hypothesis, selected } = terms(row)
  const goal = max ? `${selected} ≤ ${c}` : `${c} ≤ ${selected}`
  return `Let ${a}, ${b}, and ${c} belong to a linearly ordered set. Suppose ${hypothesis}. Then ${goal}.`
}

export function boundProof(row: OrderBound): string | undefined {
  if (!row.proof) return
  const { max, hypothesis, selected } = terms(row)
  return max
    ? `The maximum is at least ${selected}. By the hypothesis, ${selected} ≤ ${hypothesis}.`
    : `The minimum is at most ${selected}. By the hypothesis, ${hypothesis} ≤ ${selected}.`
}

function extremumTerms({ binders, args, relation }: ExtremumBound) {
  const term = typeof args[0] === "object" ? args[0] : args[1]
  assert(typeof term === "object")
  const max = term.op === "max"
  const comparison = binders[5].args
  const a = binders[comparison[max ? 0 : 1]].name
  const selected = binders[comparison[max ? 1 : 0]].name
  const b = binders[term.operands[0]].name
  const c = binders[term.operands[1]].name
  const symbol = relation === "le" ? "≤" : "<"
  const hypothesis = max ? `${a} ${symbol} ${selected}` : `${selected} ${symbol} ${a}`
  const extremum = `${term.op}(${b}, ${c})`
  const goal = max ? `${a} ${symbol} ${extremum}` : `${extremum} ${symbol} ${a}`
  return { a, b, c, max, selected, hypothesis, extremum, goal }
}

export function extremumStatement(row: ExtremumBound): string {
  const { a, b, c, hypothesis, goal } = extremumTerms(row)
  return `Let ${a}, ${b}, and ${c} belong to a linearly ordered set. Suppose ${hypothesis}. Then ${goal}.`
}

export function extremumProof(row: ExtremumBound): string | undefined {
  if (!row.proof) return
  const { max, selected, hypothesis, extremum } = extremumTerms(row)
  return max
    ? `The maximum is at least ${selected}. By the hypothesis, ${hypothesis} ≤ ${extremum}.`
    : `The minimum is at most ${selected}. By the hypothesis, ${extremum} ≤ ${hypothesis}.`
}

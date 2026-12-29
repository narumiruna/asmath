import assert from "node:assert/strict"

type Local = 2 | 3 | 4
type Element = { kind: "element"; domain: 0; name: string }
type Lemma = { lemma: "le_max_left" | "le_max_right" | "min_le_left" | "min_le_right" }
type Hypothesis = { hypothesis: 5 }

export type OrderBound = {
  name: string
  kind: "orderBound"
  binders: [
    { kind: "type" },
    { kind: "linearOrder"; domain: 0 },
    Element,
    Element,
    Element,
    { kind: "bound"; order: 1; op: "max" | "min"; operands: [Local, Local]; bound: Local },
  ]
  args: [Local, Local]
  proof?: {
    rule: "transitivity"
    theorem: "le_trans" | "ge_trans"
    premises: [Lemma, Hypothesis] | [Hypothesis, Lemma]
  }
}

function local(value: unknown): Local {
  assert(value === 2 || value === 3 || value === 4)
  return value
}

export function decodeBound(value: unknown): OrderBound {
  assert(
    value && typeof value === "object" && "name" in value && "args" in value && "binders" in value,
  )
  const { name, args, binders } = value
  assert(typeof name === "string" && name.trim().length > 0)
  assert(Array.isArray(args) && args.length === 2)
  assert(Array.isArray(binders) && binders.length === 6)
  const names = new Set(["max", "min"])
  function element(name: unknown): Element {
    assert(typeof name === "string" && /^_?[A-Za-z][A-Za-z0-9_']*$/.test(name) && !names.has(name))
    names.add(name)
    return { kind: "element", domain: 0, name }
  }

  const op: unknown = binders[5]?.op
  const operands: unknown = binders[5]?.operands
  assert(op === "max" || op === "min")
  assert(Array.isArray(operands) && operands.length === 2)
  const left = local(operands[0])
  const right = local(operands[1])
  const bound = local(binders[5].bound)
  assert(new Set([left, right, bound]).size === 3)
  const max = op === "max"
  const selected = local(args[max ? 0 : 1])
  assert(selected === left || selected === right)
  const row: OrderBound = {
    name,
    kind: "orderBound",
    binders: [
      { kind: "type" },
      { kind: "linearOrder", domain: 0 },
      element(binders[2]?.name),
      element(binders[3]?.name),
      element(binders[4]?.name),
      { kind: "bound", order: 1, op, operands: [left, right], bound },
    ],
    args: max ? [selected, bound] : [bound, selected],
  }
  if ("proof" in value) {
    const { proof } = value
    assert(proof && typeof proof === "object" && "theorem" in proof)
    const { theorem } = proof
    assert(theorem === "le_trans" || theorem === "ge_trans")
    const side = selected === left ? "left" : "right"
    const lemma: Lemma = { lemma: max ? `le_max_${side}` : `min_le_${side}` }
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

import assert from "node:assert/strict"

type Operator = "max" | "min"
type Law<Op extends Operator> = {
  name: string
  kind: "orderIdempotence"
  binders: [{ kind: "type" }, { kind: "linearOrder"; domain: 0 }]
  args: [{ op: Op; order: 1 }]
  proof?: { rule: "self"; lemma: `${Op}_self`; definition: `${Op}_def` }
}

export type OrderIdempotence = Law<"max"> | Law<"min">

export function decodeIdempotence(value: unknown): OrderIdempotence {
  assert(value && typeof value === "object" && "name" in value && "args" in value)
  const { name, args } = value
  assert(typeof name === "string" && name.trim().length > 0)
  assert(Array.isArray(args) && args.length === 1)
  const arg: unknown = args[0]
  assert(arg && typeof arg === "object" && "op" in arg)
  assert(arg.op === "max" || arg.op === "min")

  const make = <Op extends Operator>(op: Op): Law<Op> => {
    const row: Law<Op> = {
      name,
      kind: "orderIdempotence",
      binders: [{ kind: "type" }, { kind: "linearOrder", domain: 0 }],
      args: [{ op, order: 1 }],
    }
    if ("proof" in value) {
      row.proof = { rule: "self", lemma: `${op}_self`, definition: `${op}_def` }
    }
    return row
  }
  const row = arg.op === "max" ? make("max") : make("min")
  assert.deepEqual(value, row)
  return row
}

export function idempotenceStatement(row: OrderIdempotence): string {
  return `For every element x of a linearly ordered set, ${row.args[0].op}(x, x) = x.`
}

export function idempotenceProof(row: OrderIdempotence): string | undefined {
  if (!row.proof) return
  const operation = row.args[0].op === "max" ? "maximum" : "minimum"
  return `The ${operation} selects one of its two arguments. Both arguments are x, so the result is x.`
}

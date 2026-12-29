import assert from "node:assert/strict"

export type Operand = string | { nat: string } | { add: Pair }
export type Pair = [Operand, Operand]
export type Hypothesis = { name: string; args: Pair }

function operand(value: unknown): Operand {
  if (typeof value === "string") return value
  assert(value && typeof value === "object" && Object.keys(value).length === 1)
  if ("nat" in value) {
    assert(typeof value.nat === "string" && /^(0|[1-9][0-9]*)$/.test(value.nat))
    return { nat: value.nat }
  }
  assert("add" in value)
  return { add: pair(value.add) }
}

export function pair(args: unknown): Pair {
  assert(Array.isArray(args) && args.length === 2)
  return [operand(args[0]), operand(args[1])]
}

export function expression(term: Operand): string {
  if (typeof term === "string") return term
  if ("nat" in term) return term.nat
  const [x, y] = term.add
  const nested = typeof y === "object" && "add" in y
  return `${expression(x)} + ${nested ? `(${expression(y)})` : expression(y)}`
}

export function inequality(args: Pair) {
  return args.map(expression).join(" ≤ ")
}

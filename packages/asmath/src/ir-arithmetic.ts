import assert from "node:assert/strict"
import { expression, inequality, type Operand, type Pair } from "./ir-terms.ts"

type Operation =
  | { kind: "divide"; source: string; divisor: string; result: string }
  | { kind: "combine"; left: string; right: string; m: string; n: string; result: string }

export type Arithmetic<T extends { args: Pair }> = {
  rule: "sumContradiction"
  premises: T[]
  operations: Operation[]
}

// Sign convention: sum of variable terms ≤ bound.
type Linear = { terms: Map<string, bigint>; bound: bigint }

function linear([lhs, rhs]: Pair, strict = false): Linear {
  const terms = new Map<string, bigint>()
  let bound = strict ? -1n : 0n
  function add(term: Operand, m: bigint) {
    if (typeof term === "string") terms.set(term, (terms.get(term) ?? 0n) + m)
    else if ("nat" in term) bound -= m * BigInt(term.nat)
    else for (const t of term.add) add(t, m)
  }
  add(lhs, 1n)
  add(rhs, -1n)
  return { terms, bound }
}

function gcd(a: bigint, b: bigint): bigint {
  while (b !== 0n) [a, b] = [b, a % b]
  return a < 0n ? -a : a
}

function normalize(form: Linear): bigint {
  let g = 0n
  for (const n of form.terms.values()) g = gcd(g, n)
  assert(g > 1n)
  for (const [x, n] of form.terms) form.terms.set(x, n / g)
  // JavaScript truncates toward zero, whereas the upper bound must round down.
  form.bound = form.bound / g - (form.bound % g < 0n ? 1n : 0n)
  return g
}

function describe({ terms, bound }: Linear) {
  const left: string[] = []
  const right: string[] = []
  for (const [x, n] of terms) {
    if (n === 0n) continue
    const side = n > 0n ? left : right
    const k = n < 0n ? -n : n
    side.push(k === 1n ? x : `${k} · ${x}`)
  }
  if (bound < 0n) left.push(String(-bound))
  if (bound > 0n) right.push(String(bound))
  return `${left.join(" + ") || "0"} ≤ ${right.join(" + ") || "0"}`
}

function weight(n: unknown) {
  assert(typeof n === "string" && /^[1-9][0-9]*$/.test(n))
  return BigInt(n)
}

export function decodeArithmetic<T extends { args: Pair }>(
  tree: unknown,
  goal: Pair,
  premise: (node: unknown) => T,
  spend: () => void,
): Arithmetic<T> {
  const premises: T[] = []
  const operations: Operation[] = []
  let negated = false

  function visit(node: unknown): { form: Linear; text: string } {
    spend()
    if (node === "negated") {
      assert(!negated)
      negated = true
      const [x, y] = goal.map(expression)
      return { form: linear([goal[1], goal[0]], true), text: `${y} + 1 ≤ ${x}` }
    }
    assert(node && typeof node === "object" && Object.keys(node).length === 1)
    if ("given" in node) {
      const h = premise(node.given)
      premises.push(h)
      return { form: linear(h.args), text: inequality(h.args) }
    }
    if ("divide" in node) {
      const d = node.divide
      assert(d && typeof d === "object" && "source" in d)
      const { form, text: source } = visit(d.source)
      const divisor = String(normalize(form))
      const text = describe(form)
      operations.push({ kind: "divide", source, divisor, result: text })
      return { form, text }
    }
    assert("combine" in node)
    const c = node.combine
    assert(c && typeof c === "object" && "m" in c && "n" in c && "left" in c && "right" in c)
    const m = weight(c.m)
    const n = weight(c.n)
    const left = visit(c.left)
    const right = visit(c.right)
    const terms = new Map<string, bigint>()
    for (const [x, k] of left.form.terms) terms.set(x, m * k)
    for (const [x, k] of right.form.terms) terms.set(x, (terms.get(x) ?? 0n) + n * k)
    const form = { terms, bound: m * left.form.bound + n * right.form.bound }
    const text = describe(form)
    operations.push({
      kind: "combine",
      left: left.text,
      right: right.text,
      m: String(m),
      n: String(n),
      result: text,
    })
    return { form, text }
  }

  const { form } = visit(tree)
  assert(negated && premises.length > 0 && form.bound < 0n)
  for (const k of form.terms.values()) assert.equal(k, 0n)
  return { rule: "sumContradiction", premises, operations }
}

function multiple(m: string, fact: string) {
  return m === "1" ? fact : `${m} times (${fact})`
}

export function renderArithmetic(proof: Arithmetic<{ args: Pair }>, goal: Pair) {
  const [left, right] = goal.map(expression)
  const { operations, premises } = proof
  const suppose = `Suppose ${right} < ${left}.`
  if (
    operations.every((op) => op.kind === "combine" && op.m === "1" && op.n === "1") &&
    operations.at(-1)?.result === "1 ≤ 0"
  ) {
    const facts = premises.map((h) => inequality(h.args)).join(" and ")
    return `${suppose} Adding ${facts} to this inequality and cancelling common terms gives 0 < 0, a contradiction.`
  }
  const steps = [suppose, `Then ${right} + 1 ≤ ${left}.`]
  for (const op of operations) {
    if (op.kind === "divide") {
      steps.push(`By integrality, dividing ${op.source} by ${op.divisor} gives ${op.result}.`)
    } else {
      steps.push(
        `Adding ${multiple(op.m, op.left)} and ${multiple(op.n, op.right)} gives ${op.result}.`,
      )
    }
  }
  return `${steps.join(" ")} This is a contradiction.`
}

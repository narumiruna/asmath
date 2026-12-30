import assert from "node:assert/strict"

type Application = { fn: number; point: number }
type Equality = [Application, Application]
type Role =
  | { kind: "type" }
  | { kind: "realFunction" | "set" | "element"; domain: number }
  | ({ kind: "minimum"; set: number; order: "Real.le" } & Application)
  | { kind: "equality"; args: Equality }
type Premise = { minimum: number; feasible: number }

export type MinimumEquality = {
  name: string
  kind: "minimumEquality"
  args: Equality
  binders: (Role & { name: string })[]
  proof?:
    | { rule: "assumption"; source: number }
    | { rule: "antisymmetry"; order: "Real.le"; premises: [Premise, Premise] }
}

export function decodeMinimum(value: unknown): MinimumEquality {
  assert(
    value && typeof value === "object" && "name" in value && "args" in value && "binders" in value,
  )
  assert(Array.isArray(value.binders))
  const { name, args, binders: raw } = value
  assert(typeof name === "string" && name.trim().length > 0)
  assert(Array.isArray(args) && args.length === 2)
  assert(raw.length === 7 || raw.length === 8)

  // Reconstruct the exact row in the supplied binder order. Only indices identify locals.
  const binders: MinimumEquality["binders"] = []
  const names = new Set<string>()
  function bind(index: number, role: Role) {
    assert(Number.isInteger(index) && index >= 0 && index < raw.length)
    const name = raw[index]?.name
    assert(typeof name === "string" && /^_?[A-Za-z][A-Za-z0-9_']*$/.test(name) && !names.has(name))
    names.add(name)
    binders[index] = { name, ...role }
  }

  const fn = raw.findIndex((b) => b.kind === "realFunction")
  const set = raw.findIndex((b) => b.kind === "set")
  bind(0, { kind: "type" })
  bind(fn, { kind: "realFunction", domain: 0 })
  bind(set, { kind: "set", domain: 0 })
  function minimum(point: number) {
    bind(point, { kind: "element", domain: 0 })
    const i = raw.findIndex((b) => b.kind === "minimum" && b.point === point)
    assert(i > fn && i > set && i > point)
    bind(i, { kind: "minimum", fn, point, set, order: "Real.le" })
    return i
  }

  const x = args[0].point
  const y = args[1].point
  const hx = minimum(x)
  const hy = minimum(y)
  const row: MinimumEquality = {
    name,
    kind: "minimumEquality",
    args: [
      { fn, point: x },
      { fn, point: y },
    ],
    binders,
  }
  const source = raw.findIndex((b) => b.kind === "equality")
  if (raw.length === 8) {
    assert(source > fn && source > x && source > y)
    bind(source, { kind: "equality", args: row.args })
  }
  if ("proof" in value) {
    const { proof } = value
    assert(proof && typeof proof === "object" && "rule" in proof)
    if (proof.rule === "assumption") {
      assert(source >= 0)
      row.proof = { rule: "assumption", source }
    } else {
      row.proof = {
        rule: "antisymmetry",
        order: "Real.le",
        premises: [
          { minimum: hx, feasible: hy },
          { minimum: hy, feasible: hx },
        ],
      }
    }
  }
  assert.deepEqual(value, row)
  return row
}

function terms({ binders, args: [left, right] }: MinimumEquality) {
  const f = binders[left.fn].name
  const x = binders[left.point].name
  const y = binders[right.point].name
  const set = binders.find((b) => b.kind === "set")
  assert(set)
  return { f, x, y, s: set.name, goal: `${f}(${x}) = ${f}(${y})` }
}

export function minimumStatement(row: MinimumEquality): string {
  const { f, x, y, s, goal } = terms(row)
  const domain = row.binders[0].name
  const given = row.binders.some((b) => b.kind === "equality") ? ` Also assume ${goal}.` : ""
  return `Let ${domain} be a set, ${f} : ${domain} → ℝ, and ${s} ⊆ ${domain}. Suppose ${x} ∈ ${s} and ${y} ∈ ${s} and both minimize ${f} over ${s}.${given} Then ${goal}.`
}

export function minimumProof(row: MinimumEquality): string | undefined {
  if (!row.proof) return
  const { f, x, y, s, goal } = terms(row)
  if (row.proof.rule === "assumption") return `The equality ${goal} is a hypothesis.`
  function bound(a: string, b: string) {
    return `Since ${a} minimizes ${f} over ${s} and ${b} ∈ ${s}, ${f}(${a}) ≤ ${f}(${b}).`
  }
  return `${bound(x, y)} ${bound(y, x)} By antisymmetry, ${goal}.`
}

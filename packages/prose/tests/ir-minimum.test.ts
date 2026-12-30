import assert from "node:assert/strict"
import test from "node:test"
import { decodeConclusions, renderConclusion, renderProof } from "../src/ir.ts"

const fx = { fn: 1, point: 3 }
const fy = { fn: 1, point: 4 }
const args = [fx, fy]
const binders = [
  { kind: "type", name: "X" },
  { kind: "realFunction", name: "f", domain: 0 },
  { kind: "set", name: "S", domain: 0 },
  { kind: "element", name: "x", domain: 0 },
  { kind: "element", name: "y", domain: 0 },
  { kind: "minimum", name: "hx", fn: 1, point: 3, set: 2, order: "Real.le" },
  { kind: "minimum", name: "hy", fn: 1, point: 4, set: 2, order: "Real.le" },
]
const goal = { name: "Optimlib.eq_of_mem_minimizers", kind: "minimumEquality", args, binders }
const forward = { minimum: 5, feasible: 6 }
const backward = { minimum: 6, feasible: 5 }
const proof = { rule: "antisymmetry", order: "Real.le", premises: [forward, backward] }
const equality = { kind: "equality", name: "sameValue", args }
const given = { ...goal, binders: [...binders, equality] }
const assumption = { rule: "assumption", source: 7 }

function decode(...rows: object[]) {
  return decodeConclusions(JSON.stringify(rows))
}

test("minimum equality states feasibility and compares values, not points", () => {
  const [derived, unexplained] = decode({ ...goal, proof }, goal)
  assert.equal(derived.name, goal.name)
  const statement = renderConclusion(derived) ?? ""
  assert.match(statement, /\bX\b/)
  assert.match(statement, /ℝ|real/i)
  assert.match(statement, /\bS\b/)
  assert.match(statement, /minim/i)
  assert.match(statement, /∈|belong|member|feasib|\bin S\b/i)
  assert.match(statement, /f\(x\) = f\(y\)/)
  assert.doesNotMatch(statement, /\bx\s*=\s*y\b/)
  assert.equal(renderConclusion(unexplained), statement)
  assert.equal(renderProof(unexplained), undefined)

  const explanation = renderProof(derived) ?? ""
  assert.match(explanation, /f\(x\) ≤ f\(y\).*f\(y\) ≤ f\(x\).*f\(x\) = f\(y\)/s)
  assert.match(explanation, /minim/i)
  assert.match(explanation, /antisymmetr/i)
  const feasibility = explanation.match(/∈|belong|member|feasib|\bin S\b/gi)
  assert.ok(feasibility && feasibility.length >= 2, explanation)
  assert.doesNotMatch(explanation, /\bx\s*=\s*y\b/)
})

function checkAssumption(explanation: string, equality: string) {
  assert.ok(explanation.includes(equality), explanation)
  assert.match(explanation, /hypothes|assum|given/i)
  assert.doesNotMatch(explanation, /[≤≥]|antisymmetr|inequalit/i)
}

test("an equality hypothesis explains the goal only when cited", () => {
  const [direct, unused, unexplained] = decode(
    { ...given, proof: assumption },
    { ...given, proof },
    given,
  )
  const statement = renderConclusion(direct) ?? ""
  assert.match(statement, /f\(x\) = f\(y\).*f\(x\) = f\(y\)/s)
  assert.equal(renderConclusion(unexplained), statement)
  assert.equal(renderProof(unexplained), undefined)
  checkAssumption(renderProof(direct) ?? "", "f(x) = f(y)")
  assert.match(renderProof(unused) ?? "", /f\(x\) ≤ f\(y\).*f\(y\) ≤ f\(x\)/s)
})

test("binder indices determine the operands, minimum projections and equality source", () => {
  const args = [
    { fn: 2, point: 4 },
    { fn: 2, point: 3 },
  ]
  const row = {
    name: "Demo.renamed",
    kind: "minimumEquality",
    args,
    binders: [
      { kind: "type", name: "D" },
      { kind: "set", name: "T", domain: 0 },
      { kind: "realFunction", name: "cost_2", domain: 0 },
      { kind: "element", name: "q", domain: 0 },
      { kind: "element", name: "p'", domain: 0 },
      { kind: "equality", name: "tie", args },
      { kind: "minimum", name: "hq", fn: 2, point: 3, set: 1, order: "Real.le" },
      { kind: "minimum", name: "hp", fn: 2, point: 4, set: 1, order: "Real.le" },
    ],
  }
  const premises = [
    { minimum: 7, feasible: 6 },
    { minimum: 6, feasible: 7 },
  ]
  const [derived, direct] = decode(
    { ...row, proof: { ...proof, premises } },
    { ...row, proof: { rule: "assumption", source: 5 } },
  )
  const statement = renderConclusion(derived) ?? ""
  assert.match(statement, /\bD\b/)
  assert.match(statement, /\bT\b/)
  assert.match(statement, /cost_2\(p'\) = cost_2\(q\)/)
  assert.match(
    renderProof(derived) ?? "",
    /cost_2\(p'\) ≤ cost_2\(q\).*cost_2\(q\) ≤ cost_2\(p'\)/s,
  )
  checkAssumption(renderProof(direct) ?? "", "cost_2(p') = cost_2(q)")
})

// Each change starts from a fresh JSON row. Undefined fields are omitted on the wire.
function reject(...changes: object[]) {
  for (const change of changes) {
    const json = JSON.stringify([{ ...goal, ...change }])
    assert.throws(() => decodeConclusions(json), json)
  }
}

function binder(index: number, change: object) {
  return { binders: binders.with(index, { ...binders[index], ...change }) }
}

test("minimum equality requires a closed row and exactly the declared binder roles", () => {
  reject(
    { name: "" },
    { name: undefined },
    { extra: true },
    { binders: undefined },
    { binders: binders.slice(0, -1) },
    { binders: [...binders.slice(0, -1), equality] },
    { binders: [...binders, { kind: "element", name: "z", domain: 0 }] },
    { binders: [...given.binders, { ...equality, name: "another" }] },
    binder(0, { domain: 0 }),
    binder(1, { kind: "function" }),
    binder(2, { kind: "element" }),
    binder(5, { kind: "maximum" }),
    binder(6, { feasible: 5 }),
  )
  for (const name of ["", "x", "hx", "1y", "_", "y.z", "«y.z»", "α", "y : X", "f(y)"]) {
    reject(binder(4, { name }))
  }
})

test("the goal and both minima must use distinct points of one domain, function and set", () => {
  reject(
    { args: undefined },
    { args: [fx] },
    { args: [fx, fy, fx] },
    { args: [fx, fx] },
    { args: [fx, { ...fy, fn: 2 }] },
    { args: [fx, { ...fy, point: 5 }] },
    { args: [fx, { ...fy, name: "y" }] },
    binder(1, { domain: undefined }),
    binder(2, { domain: 1 }),
    binder(4, { domain: 2 }),
    binder(5, { fn: 2 }),
    binder(5, { set: undefined }),
    binder(6, { set: 1 }),
    binder(6, { point: 3 }),
  )
  for (const point of [undefined, null, "4", "y", -1, 3.5, 7]) {
    reject({ args: [fx, { ...fy, point }] }, binder(6, { point }))
  }
})

test("a binder cannot use a point declared later even if all indices otherwise match", () => {
  const [X, f, S, x, y, hx, hy] = binders
  const args = [fx, { fn: 1, point: 5 }]
  reject(
    { args, binders: [X, f, S, x, { ...hy, point: 5 }, y, hx] },
    { args, binders: [X, f, S, x, { ...equality, args }, y, hx, { ...hy, point: 5 }] },
  )
})

test("both minima and antisymmetry must explicitly use the real order", () => {
  for (const order of [undefined, "Nat.le", "Real.lt", "Other.le"]) {
    reject(binder(5, { order }), binder(6, { order }), { proof: { ...proof, order } })
  }
  const order = "Nat.le"
  reject({
    binders: binders.map((b) => (b.kind === "minimum" ? { ...b, order } : b)),
    proof: { ...proof, order },
  })
})

test("antisymmetry needs both opposite projections in goal order", () => {
  reject(
    { args: [fy, fx], proof },
    { proof: null },
    { proof: { ...proof, rule: "transitivity" } },
    { proof: { ...proof, source: 5 } },
  )
  for (const premises of [
    undefined,
    [forward],
    [forward, backward, forward],
    [backward, forward],
    [forward, forward],
    [{ minimum: 5 }, backward],
    [forward, { feasible: 5 }],
    [{ ...forward, feasible: 5 }, backward],
    [forward, { ...backward, minimum: 5 }],
    [{ ...forward, minimum: "hx" }, backward],
    [forward, { ...backward, feasible: 3 }],
    [{ ...forward, extra: true }, backward],
  ]) {
    reject({ proof: { ...proof, premises } })
  }
})

test("assumption requires an indexed equality with exactly the goal operands", () => {
  reject({ proof: assumption })
  for (const source of [undefined, 5, 8, "7", "sameValue"]) {
    reject({ ...given, proof: { rule: "assumption", source } })
  }
  reject({ ...given, proof: { ...assumption, premises: [] } })
  for (const change of [
    { args: [fy, fx] },
    { args: [fx, fx] },
    { args: undefined },
    { source: 7 },
  ]) {
    const binders = [...goal.binders, { ...equality, ...change }]
    reject({ binders }, { binders, proof: assumption })
  }
})

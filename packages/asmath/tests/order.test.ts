import assert from "node:assert/strict"
import test from "node:test"
import { renderToString } from "katex"
import { orderCases } from "../src/order.ts"
import { type Declaration, parseSource, type Step } from "../src/source.ts"
import { type Goal, type Trace, traceProof } from "../src/trace.ts"

const variables =
  "variable {X Y : Type} [LinearOrder X] [LinearOrder Y] {g : X → Y} {T : Set X} {x y : X}"
const inputs = { X: "Type", inst: "LinearOrder X", x: "X", y: "X" }

function tactic(step: Step, before: Goal): Trace {
  const references = [...step.text.matchAll(/le_total|(?:min|max)_eq_(?:left|right)/g)].map((m) => {
    const start = { line: step.start.line, character: step.start.character + m.index }
    return {
      text: m[0],
      name: m[0],
      start,
      end: { ...start, character: start.character + m[0].length },
    }
  })
  return {
    step,
    before,
    after: [],
    terms: [],
    rewrites: [],
    provenance: { kind: "tactic", target: "goal", references },
  }
}

const choice = "min x y = x ∧ x ≤ y ∨ min x y = y ∧ y < x"
function select(target = choice, prefix = "", facts: Record<string, string> = {}) {
  const d = parseSource(`${prefix}\n${variables}\nlemma pick : ${target} := by grind`).at(-1)
  assert.ok(d)
  const t = tactic(d.steps[0], {
    target,
    facts: new Map(Object.entries({ ...inputs, ...facts })),
    branch: "",
  })
  return { d, t }
}

function math(trace: Trace[], d: Declaration) {
  const blocks = orderCases(trace, d)
  assert.ok(blocks)
  const expressions = blocks.flatMap((b) =>
    "display" in b
      ? [b.display]
      : "paragraph" in b
        ? b.paragraph.flatMap((r) => (typeof r === "string" ? [] : [r.math]))
        : [],
  )
  for (const expression of expressions) renderToString(expression, { throwOnError: true })
  return expressions
}

test("a linear order selects one endpoint, with equality covered by the weak comparison", () => {
  const { d, t } = select()
  assert.deepEqual(math([t], d), [
    "x \\le y",
    "y < x",
    "x \\le y",
    "\\min\\{x, y\\} = x",
    "y < x",
    "y \\le x",
    "\\min\\{x, y\\} = y",
  ])
  const dual = select("(max x y = x ∧ x ≥ y) ∨ (max x y = y ∧ y > x)")
  dual.t.before.target = "max x y = x ∧ y ≤ x ∨ max x y = y ∧ x < y"
  assert.deepEqual(math([dual.t], dual.d), [
    "y \\le x",
    "x < y",
    "y \\le x",
    "\\max\\{x, y\\} = x",
    "x < y",
    "x \\le y",
    "\\max\\{x, y\\} = y",
  ])
})

test("closed automation alone cannot validate a selection argument", () => {
  for (const bad of [
    choice.replace("y < x", "x < y"),
    choice.replace("y < x", "y > x"),
    choice.replace("x ≤ y", "x < y"),
    choice.replace("min x y = y", "min x y = x"),
    choice.replace("min x y = y", "max x y = y"),
    choice.replace("∨", "∧"),
    "min x y = x ∧ x ≤ y",
  ]) {
    const { d, t } = select(bad)
    assert.equal(orderCases([t], d), undefined, bad)
  }
  for (const { d, t } of [
    select(choice, "", { inst: "PartialOrder X" }),
    select(choice, "", { y: "Y" }),
    select(choice, "", { second: "Min X" }),
    select(choice, "", { min: "X → X → X" }),
    select(choice, "namespace Other\ndef min (x y : Nat) := x"),
    select(choice, `local notation "min" => other`),
  ])
    assert.equal(orderCases([t], d), undefined)
  const { d, t } = select()
  const stale = structuredClone(t)
  stale.step.start.line++
  assert.equal(orderCases([stale], d), undefined)
  assert.equal(orderCases([{ ...t, provenance: undefined }], d), undefined)
  assert.equal(orderCases([{ ...t, after: [t.before] }], d), undefined)
  assert.equal(orderCases([t], { ...d, conclusion: choice.replaceAll("min", "max") }), undefined)
})

const target = "g (max x y) = max (g x) (g y)"
const shared =
  "rcases le_total x y with r | r <;> simp only [max_eq_left, mono hy hx, r, max_eq_right, mono hx hy]"
function mapped(
  proof = shared,
  goal = target,
  property = "MonotoneOn g T",
  changes: Record<string, string> = {},
) {
  const on = property.includes("On")
  const assumptions = on ? "(hx : x ∈ T) (hy : y ∈ T)" : ""
  const [d] = parseSource(
    `${variables}\ntheorem renamed (mono : ${property}) ${assumptions} : ${goal} := by\n  ${proof}`,
  )
  const facts = new Map(
    Object.entries({
      ...inputs,
      Y: "Type",
      instY: "LinearOrder Y",
      g: "X → Y",
      mono: property,
      ...(on ? { T: "Set X", hx: "x ∈ T", hy: "y ∈ T" } : {}),
      ...changes,
    }),
  )
  const first = tactic(d.steps[0], { facts, target: goal, branch: "" })
  const goals = ["x ≤ y", "y ≤ x"].map((comparison, i) => ({
    target: goal,
    branch: i ? "inr" : "inl",
    facts: new Map(facts).set(i && d.steps.length > 1 ? "s" : "r", comparison),
  }))
  const trace = [first]
  if (d.steps.length === 1) {
    assert.ok(first.provenance)
    first.provenance.branches = goals
  } else {
    first.after = goals
    trace.push(...d.steps.slice(1).map((step, i) => tactic(step, structuredClone(goals[i]))))
  }
  return { d, trace }
}

test("set monotonicity uses both memberships and both comparisons, with the selected image in each case", () => {
  const { d, trace } = mapped()
  const values = math(trace, d)
  for (const s of [
    "x \\in T",
    "y \\in T",
    "x \\le y",
    "y \\le x",
    "g(x) \\le g(y)",
    "g(y) \\le g(x)",
    "\\max\\{x, y\\} = x",
    "\\max\\{x, y\\} = y",
  ])
    assert.ok(values.includes(s), s)
  assert.deepEqual(
    values.filter((s) => s.split("=").length === 3),
    ["y", "x"].map((x) => `g(\\max\\{x, y\\}) = g(${x}) = \\max\\{g(x), g(y)\\}`),
  )
})

const separate =
  "rcases le_total x y with r | s\n  · simp [r, mono hx hy r]\n  · simp [s, mono hy hx s]"
test("separate branches, reverse equality, minimum and order reversal", () => {
  const { d, trace } = mapped(separate, "(max (g x) (g y)) = (g (min x y))", "AntitoneOn g T")
  for (const t of trace)
    for (const state of [t.before, ...t.after]) state.target = "max (g x) (g y) = g (min x y)"
  const values = math(trace, d)
  assert.deepEqual(values.slice(-6), [
    "g(y) \\le g(x)",
    "g(\\min\\{x, y\\}) = g(x) = \\max\\{g(x), g(y)\\}",
    "y \\le x",
    "\\min\\{x, y\\} = y",
    "g(x) \\le g(y)",
    "g(\\min\\{x, y\\}) = g(y) = \\max\\{g(x), g(y)\\}",
  ])
  assert.equal(orderCases(trace.slice(0, 2), d), undefined)
  trace[2].before.facts.set("s", "x ≤ y")
  assert.equal(orderCases(trace, d), undefined)
  const global = mapped(
    "rcases le_total x y with r | r <;> simp [r, mono r]",
    target.replace("= max", "= min"),
    "Antitone g",
  )
  assert.ok(math(global.trace, global.d).includes("g(y) \\le g(x)"))
})

test("separate simp only branches need Lean's min and max references at each use", async () => {
  const goal = "g (max x y) = min (g x) (g y)"
  const source = `${variables}
theorem renamed (mono : Antitone g) : ${goal} := by
  rcases le_total x y with r | s
  · simp only [max_eq_right, r, mono r, min_eq_right]
  · simp only [s, min_eq_left, max_eq_left, mono s]`
  const [d] = parseSource(source)
  const [split, left, right] = d.steps
  const facts =
    "X Y : Type\ninst : LinearOrder X\ninstY : LinearOrder Y\ng : X → Y\nx y : X\nmono : Antitone g"
  const branches = [
    `case inl\n${facts}\nr : x ≤ y\n⊢ ${goal}`,
    `case inr\n${facts}\ns : y ≤ x\n⊢ ${goal}`,
  ]
  const probes: string[] = []
  async function check(missing?: string, shadowed?: string) {
    return traceProof(
      d,
      {
        async goals(p) {
          if (p === split.start) return [`${facts}\n⊢ ${goal}`]
          if (p === split.end) return branches
          if (p === left.start) return [branches[0]]
          if (p === right.start) return [branches[1]]
          return []
        },
        termGoal: async () => null,
        async hoverInfo(start) {
          const token = source.split("\n")[start.line].slice(start.character).match(/^\w+/)?.[0]
          if (!token) return null
          probes.push(token)
          if (token === missing) return null
          const name = token === shadowed ? `Other.${token}` : token
          return {
            range: { start, end: { ...start, character: start.character + token.length } },
            contents: { value: `\`\`\`lean\n${name}.{u} {α : Type u} [LinearOrder α]` },
          }
        },
      },
      1,
    )
  }
  assert.ok(math(await check(), d).includes("g(y) \\le g(x)"))
  assert.deepEqual(probes, [
    "le_total",
    "max_eq_right",
    "min_eq_right",
    "min_eq_left",
    "max_eq_left",
  ])
  assert.equal(orderCases(await check("max_eq_right"), d), undefined)
  assert.equal(orderCases(await check(undefined, "min_eq_left"), d), undefined)
})

test("unrelated simp steps do not trigger reference probes", async () => {
  const [d] = parseSource(`example : P := by
  simp only [max_eq_left]
  simp [min_eq_right]
  simp only [add_zero, mul_one]`)
  let probes = 0
  await traceProof(
    d,
    {
      goals: async (p) => [p === d.steps[0].start ? "⊢ P" : "case inl\n⊢ P"],
      termGoal: async () => null,
      async hoverInfo() {
        probes++
        return null
      },
    },
    1,
  )
  assert.equal(probes, 0)
})

test("reject a missing, changed or shadowed reference and mismatched branch evidence", () => {
  const { d, trace } = mapped()
  const [t] = trace
  const refs = t.provenance?.references
  const bs = t.provenance?.branches
  assert.ok(refs && bs)
  for (const r of refs) {
    const name = r.name
    r.name = `Other.${name}`
    assert.equal(orderCases(trace, d), undefined)
    r.name = name
  }
  for (const branches of [undefined, bs.slice(0, 1), [bs[0], bs[0]], bs.toReversed()]) {
    assert.equal(
      orderCases(
        [{ ...t, provenance: { kind: "tactic", target: "goal", references: refs, branches } }],
        d,
      ),
      undefined,
    )
  }
  bs[1].facts.set("r", "x ≤ y")
  assert.equal(orderCases(trace, d), undefined)
})

test("reject swapped inputs, wrong codomain, missing premises and applications from the other case", () => {
  const mismatches: Record<string, string>[] = [
    { hy: "y ∈ U" },
    { hx: "y ∈ T" },
    { hx: "y ∈ T", hy: "x ∈ T" },
    { g: "Y → X" },
    { T: "Set Y" },
    { instY: "LE Y" },
    { max: "X → X → X" },
    { le_total: "P" },
    { max_eq_left: "Q" },
    { MonotoneOn: "P" },
  ]
  for (const { trace, d } of [
    mapped(shared, target.replace("(g x) (g y)", "(g y) (g x)")),
    mapped(shared, target.replace("max x y", "max y x")),
    mapped(shared, target, "AntitoneOn g T"),
    mapped(shared.replace("mono hy hx", "mono hx hy")),
    mapped(shared.replace("max_eq_left, ", "")),
    mapped(shared.replace("mono hy hx, ", "")),
    mapped(separate.replace("mono hy hx s", "mono hx hy s")),
    ...mismatches.map((row) => mapped(shared, target, "MonotoneOn g T", row)),
  ])
    assert.equal(orderCases(trace, d), undefined, d.code)
})

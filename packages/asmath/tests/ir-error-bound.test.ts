import assert from "node:assert/strict"
import test from "node:test"
import { decodeErrorBound, errorBoundProof, errorBoundStatement } from "../src/ir-error-bound.ts"

const division = {
  name: "Example.renamed",
  kind: "errorBound",
  binders: [
    { kind: "nat", name: "k" },
    { kind: "real", name: "C" },
    { kind: "real", name: "ε" },
    { kind: "real", name: "r" },
    { kind: "positive", arg: 0 },
    { kind: "positive", arg: 2 },
    { kind: "le", args: [3, { div: [1, { cast: 0 }] }] },
    { kind: "le", args: [{ div: [1, 2] }, { cast: 0 }] },
  ],
  args: [3, 2],
}
const byDivision = {
  rule: "transitivity",
  theorem: "LE.le.trans",
  first: 6,
  steps: [
    { lemma: "div_le_iff₀'", direction: "mp", positive: 5, source: 7 },
    { lemma: "div_le_iff₀", direction: "mpr", positive: { lemma: "Nat.cast_pos", source: 4 } },
  ],
}
const geometric = {
  name: "Example.renamed",
  kind: "errorBound",
  binders: [
    { kind: "nat", name: "k" },
    { kind: "real", name: "C" },
    { kind: "real", name: "q" },
    { kind: "real", name: "ε" },
    { kind: "real", name: "r" },
    { kind: "positive", arg: 2 },
    { kind: "belowOne", arg: 2 },
    { kind: "positive", arg: 1 },
    { kind: "positive", arg: 3 },
    { kind: "le", args: [4, { mul: [{ pow: [2, 0] }, 1] }] },
    { kind: "le", args: [{ div: [{ log: { div: [3, 1] } }, { log: 2 }] }, { cast: 0 }] },
  ],
  args: [4, 3],
}
const byLogs = {
  rule: "transitivity",
  theorem: "LE.le.trans",
  first: 9,
  steps: [
    {
      lemma: "div_le_iff_of_neg",
      direction: "mp",
      negative: { lemma: "Real.log_neg", sources: [5, 6] },
      source: 10,
    },
    {
      lemma: "Real.pow_le_iff_le_log",
      direction: "mpr",
      base: 5,
      positive: { lemma: "div_pos", sources: [8, 7] },
    },
    { lemma: "le_div_iff₀", direction: "mp", positive: 7 },
  ],
}

test("division uses positive denominators but does not require a positive numerator", () => {
  const row = decodeErrorBound({ ...division, proof: byDivision })
  assert.equal(
    errorBoundStatement(row),
    "Let k be a positive natural number and let C, ε, and r be real numbers with ε > 0. If r ≤ C / k and C / ε ≤ k, then r ≤ ε.",
  )
  assert.equal(
    errorBoundProof(row),
    "Multiplying C / ε ≤ k by the positive number ε gives C ≤ ε · k. Since k is also positive, dividing by k gives C / k ≤ ε. Hence r ≤ C / k ≤ ε.",
  )
})

test("geometric decay allows zero iterations and reverses the inequality for a negative log", () => {
  const row = decodeErrorBound({ ...geometric, proof: byLogs })
  assert.equal(
    errorBoundStatement(row),
    "Let k be a nonnegative integer and let C, q, ε, and r be real numbers with 0 < q < 1, C > 0, and ε > 0. Write ln for the natural logarithm. If r ≤ (q^k) · C and ln(ε / C) / ln(q) ≤ k, then r ≤ ε.",
  )
  assert.equal(
    errorBoundProof(row),
    "Since 0 < q < 1, ln(q) < 0. Multiplying ln(ε / C) / ln(q) ≤ k by ln(q) reverses the inequality, giving k · ln(q) ≤ ln(ε / C). Since q, ε, and C are positive, so are q^k and ε / C. The natural logarithm is strictly increasing on positive numbers and ln(q^k) = k · ln(q), so the inequality is equivalent to q^k ≤ ε / C. Multiplying by the positive number C gives (q^k) · C ≤ ε. Hence r ≤ (q^k) · C ≤ ε.",
  )
})

test("both forms preserve renamed binders and omit proofs without evidence", () => {
  for (const [goal, proof, names, chain] of [
    [division, byDivision, ["_n", "A'", "tol", "x_1"], "x_1 ≤ A' / _n ≤ tol"],
    [geometric, byLogs, ["n", "M", "a", "d", "ε"], "ε ≤ (a^n) · M ≤ d"],
  ] as const) {
    const renamed = {
      ...goal,
      binders: goal.binders.map((b, i) => (i < names.length ? { ...b, name: names[i] } : b)),
    }
    const bare = decodeErrorBound(renamed)
    const proved = decodeErrorBound({ ...renamed, proof })
    assert.deepEqual(bare, renamed)
    assert.deepEqual(proved, { ...renamed, proof })
    assert.equal(errorBoundStatement(bare), errorBoundStatement(proved))
    assert.equal(errorBoundProof(bare), undefined)
    assert.ok(errorBoundProof(proved)?.endsWith(`Hence ${chain}.`))
    for (const name of names) assert.ok(errorBoundStatement(bare).includes(name))
  }
})

function reject(goal: object, ...changes: object[]) {
  for (const change of changes) {
    assert.throws(() => decodeErrorBound({ ...goal, ...change }), JSON.stringify(change))
  }
}

function binder(binders: object[], index: number, change: object) {
  return { binders: binders.with(index, { ...binders[index], ...change }) }
}

test("rows and numeric binders require exact shapes and distinct safe display names", () => {
  for (const data of [null, false, [], {}, "errorBound", { name: "T" }]) {
    assert.throws(() => decodeErrorBound(data))
  }
  for (const goal of [division, geometric]) {
    const { binders, args } = goal
    reject(
      goal,
      { name: " " },
      { name: 0 },
      { kind: "other" },
      { extra: true },
      { binders: null },
      { binders: binders.slice(1) },
      { binders: [...binders, binders[0]] },
      binder(binders, 0, { kind: "real" }),
      binder(binders, 1, { kind: "nat" }),
      binder(binders, 2, { extra: true }),
      { args: args.toReversed() },
      { args: [args[0]] },
      { args: [...args, 0] },
      { proof: undefined },
      { proof: null },
    )
    for (const name of [
      null,
      undefined,
      1,
      "",
      "k",
      "ε",
      "log",
      "ln",
      "α",
      "ε1",
      "x.y",
      "__x",
      "1x",
    ]) {
      reject(goal, binder(binders, 1, { name }))
    }
  }
})

test("division fixes both positivity premises, both quotients and the natural casts", () => {
  const { binders } = division
  reject(
    division,
    binder(binders, 4, { arg: 1 }),
    binder(binders, 5, { arg: 0 }),
    binder(binders, 6, { args: [3, { div: [1, 0] }] }),
    binder(binders, 6, { args: [3, { div: [1, { cast: 2 }] }] }),
    binder(binders, 7, { args: [{ div: [2, 1] }, { cast: 0 }] }),
    binder(binders, 7, { args: [{ div: [1, 2] }, 0] }),
    { args: geometric.args },
    { proof: byLogs },
  )
})

test("geometric bounds fix the signs, power, product, logarithm arguments and quotient", () => {
  const { binders } = geometric
  reject(
    geometric,
    binder(binders, 5, { arg: 0 }),
    binder(binders, 6, { kind: "positive" }),
    binder(binders, 6, { arg: 1 }),
    binder(binders, 7, { arg: 3 }),
    binder(binders, 8, { arg: 1 }),
    binder(binders, 9, { args: [4, { mul: [1, { pow: [2, 0] }] }] }),
    binder(binders, 9, { args: [4, { mul: [{ pow: [0, 2] }, 1] }] }),
    binder(binders, 10, { args: [{ div: [{ log: { div: [1, 3] } }, { log: 2 }] }, { cast: 0 }] }),
    binder(binders, 10, { args: [{ div: [{ log: 2 }, { log: { div: [3, 1] } }] }, { cast: 0 }] }),
    binder(binders, 10, { args: [{ div: [{ log: { div: [3, 1] } }, 2] }, { cast: 0 }] }),
    { args: division.args },
    { proof: byDivision },
  )
})

test("each transitivity proof requires every step in order and in the right direction", () => {
  for (const [goal, proof] of [
    [division, byDivision],
    [geometric, byLogs],
  ] as const) {
    const steps = [...proof.steps]
    for (const change of [
      { rule: "reference" },
      { theorem: "le_trans" },
      { first: proof.first + 1 },
      { extra: true },
      { steps: [] },
      { steps: [...steps, steps[0]] },
      { steps: steps.toReversed() },
    ]) {
      reject(goal, { proof: { ...proof, ...change } })
    }
    for (const [index, step] of steps.entries()) {
      const direction = step.direction === "mp" ? "mpr" : "mp"
      reject(goal, { proof: { ...proof, steps: steps.toSpliced(index, 1) } })
      for (const change of [{ direction }, { lemma: `Other.${step.lemma}` }, { extra: true }]) {
        reject(goal, { proof: { ...proof, steps: steps.with(index, { ...step, ...change }) } })
      }
    }
  }
})

test("proof steps must cite the exact witnesses for signs and inequalities", () => {
  const [multiply, divide] = byDivision.steps
  for (const steps of [
    [{ ...multiply, positive: 4 }, divide],
    [{ ...multiply, source: 6 }, divide],
    [multiply, { ...divide, positive: 4 }],
    [multiply, { ...divide, positive: { lemma: "Nat.cast_pos", source: 5 } }],
  ]) {
    reject(division, { proof: { ...byDivision, steps } })
  }
  const [reverse, power, scale] = byLogs.steps
  for (const steps of [
    [{ ...reverse, source: 9 }, power, scale],
    [{ ...reverse, negative: { lemma: "Real.log_neg", sources: [6, 5] } }, power, scale],
    [reverse, { ...power, base: 2 }, scale],
    [reverse, { ...power, positive: { lemma: "div_pos", sources: [7, 8] } }, scale],
    [reverse, { ...power, positive: { lemma: "div_pos", sources: [8, 7], extra: true } }, scale],
    [reverse, power, { ...scale, positive: 8 }],
  ]) {
    reject(geometric, { proof: { ...byLogs, steps } })
  }
})

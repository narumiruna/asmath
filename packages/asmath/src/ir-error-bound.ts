import assert from "node:assert/strict"

type Label = (index: number) => string

function division(name: string, label: Label, proved: boolean) {
  const proof = {
    rule: "transitivity",
    theorem: "LE.le.trans",
    first: 6,
    steps: [
      { lemma: "div_le_iff₀'", direction: "mp", positive: 5, source: 7 },
      { lemma: "div_le_iff₀", direction: "mpr", positive: { lemma: "Nat.cast_pos", source: 4 } },
    ],
  } as const
  return {
    name,
    kind: "errorBound",
    binders: [
      { kind: "nat", name: label(0) },
      { kind: "real", name: label(1) },
      { kind: "real", name: label(2) },
      { kind: "real", name: label(3) },
      { kind: "positive", arg: 0 },
      { kind: "positive", arg: 2 },
      { kind: "le", args: [3, { div: [1, { cast: 0 }] }] },
      { kind: "le", args: [{ div: [1, 2] }, { cast: 0 }] },
    ],
    args: [3, 2],
    ...(proved ? { proof } : {}),
  } as const
}

function geometric(name: string, label: Label, proved: boolean) {
  const proof = {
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
  } as const
  return {
    name,
    kind: "errorBound",
    binders: [
      { kind: "nat", name: label(0) },
      { kind: "real", name: label(1) },
      { kind: "real", name: label(2) },
      { kind: "real", name: label(3) },
      { kind: "real", name: label(4) },
      { kind: "positive", arg: 2 },
      { kind: "belowOne", arg: 2 },
      { kind: "positive", arg: 1 },
      { kind: "positive", arg: 3 },
      { kind: "le", args: [4, { mul: [{ pow: [2, 0] }, 1] }] },
      { kind: "le", args: [{ div: [{ log: { div: [3, 1] } }, { log: 2 }] }, { cast: 0 }] },
    ],
    args: [4, 3],
    ...(proved ? { proof } : {}),
  } as const
}

export type ErrorBound = ReturnType<typeof division> | ReturnType<typeof geometric>

export function decodeErrorBound(value: unknown): ErrorBound {
  assert(value && typeof value === "object" && "name" in value && "binders" in value)
  const { name, binders } = value
  assert(typeof name === "string" && name.trim().length > 0)
  assert(Array.isArray(binders) && (binders.length === 8 || binders.length === 11))
  const names = new Set(["log", "ln"])
  const label: Label = (index) => {
    const s: unknown = binders[index]?.name
    assert(typeof s === "string" && (s === "ε" || /^_?[A-Za-z][A-Za-z0-9_']*$/.test(s)))
    assert(!names.has(s))
    names.add(s)
    return s
  }
  const build = binders.length === 8 ? division : geometric
  const row = build(name, label, "proof" in value)
  assert.deepEqual(value, row)
  return row
}

function terms({ binders }: ErrorBound) {
  const k = binders[0].name
  const c = binders[1].name
  if (binders.length === 8) {
    return { k, c, epsilon: binders[2].name, r: binders[3].name }
  }
  const q = binders[2].name
  const epsilon = binders[3].name
  const r = binders[4].name
  const power = `${q}^${k}`
  const ratio = `${epsilon} / ${c}`
  return {
    k,
    c,
    q,
    epsilon,
    r,
    power,
    ratio,
    product: `(${power}) · ${c}`,
    count: `ln(${ratio}) / ln(${q}) ≤ ${k}`,
  }
}

export function errorBoundStatement(row: ErrorBound): string {
  const { k, c, q, epsilon, r, product, count } = terms(row)
  if (q === undefined) {
    return `Let ${k} be a positive natural number and let ${c}, ${epsilon}, and ${r} be real numbers with ${epsilon} > 0. If ${r} ≤ ${c} / ${k} and ${c} / ${epsilon} ≤ ${k}, then ${r} ≤ ${epsilon}.`
  }
  return `Let ${k} be a nonnegative integer and let ${c}, ${q}, ${epsilon}, and ${r} be real numbers with 0 < ${q} < 1, ${c} > 0, and ${epsilon} > 0. Write ln for the natural logarithm. If ${r} ≤ ${product} and ${count}, then ${r} ≤ ${epsilon}.`
}

export function errorBoundProof(row: ErrorBound): string | undefined {
  if (!row.proof) return
  const { k, c, q, epsilon, r, power, ratio, product, count } = terms(row)
  if (q === undefined) {
    return `Multiplying ${c} / ${epsilon} ≤ ${k} by the positive number ${epsilon} gives ${c} ≤ ${epsilon} · ${k}. Since ${k} is also positive, dividing by ${k} gives ${c} / ${k} ≤ ${epsilon}. Hence ${r} ≤ ${c} / ${k} ≤ ${epsilon}.`
  }
  return `Since 0 < ${q} < 1, ln(${q}) < 0. Multiplying ${count} by ln(${q}) reverses the inequality, giving ${k} · ln(${q}) ≤ ln(${ratio}). Since ${q}, ${epsilon}, and ${c} are positive, so are ${power} and ${ratio}. The natural logarithm is strictly increasing on positive numbers and ln(${power}) = ${k} · ln(${q}), so the inequality is equivalent to ${power} ≤ ${ratio}. Multiplying by the positive number ${c} gives ${product} ≤ ${epsilon}. Hence ${r} ≤ ${product} ≤ ${epsilon}.`
}

import { firstApplication } from "./evidence.ts"
import { sameGoal } from "./inference.ts"
import { parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import type { Declaration } from "./source.ts"
import type { Trace } from "./trace.ts"

function product(t: Trace, change: Trace | undefined, d: Declaration): Block[] | undefined {
  const app = firstApplication(t)
  if (!app || t.step.text !== `linarith only [${app.text}]`) return
  const { target, facts } = t.before
  const expansion = target.match(
    /^\(([^+*()]+) \+ ([^+*()]+)\) \* \(([^+*()]+) \+ ([^+*()]+)\) = (\S+) \+ \2 \* \4$/,
  )
  if (!expansion) return
  const [, a, b, c, e, n] = expansion
  if (facts.get(n) !== "ℝ" || app.type !== `${c} * ${b} + ${a} * ${e} = ${n} - ${a} * ${c}`) return
  const factors = [a, b, c, e]
  if (change) {
    // A product of updated real coordinates. Check the exact two fields,
    // index, point and increment on both sides before dropping .ofLp.
    const projection = app.text.match(/^(\S+)\.linearized (\S+)$/)
    const coords = factors.map((x) => x.match(/^(\S+)\.([xs])\.ofLp (\S+)$/))
    if (!projection || !coords[0] || !coords[1]) return
    const [, h, i] = projection
    const z = coords[0][1]
    const v = coords[1][1]
    const type = facts.get(z)?.match(/^LPPoint (\S+) (\S+)$/)
    const premise = facts.get(h)?.split(/\s+/)
    if (
      !type ||
      facts.get(v) !== facts.get(z) ||
      facts.get(i) !== type[1] ||
      premise?.length !== 5 ||
      premise[0] !== "LPNewtonDirection" ||
      premise.slice(2).join(" ") !== `${z} ${n} ${v}` ||
      !t.provenance?.references?.some(
        (r) => r.text === "linearized" && r.name === "Optimlib.LPNewtonDirection.linearized",
      ) ||
      factors.join(",") !== `${z}.x.ofLp ${i},${v}.x.ofLp ${i},${z}.s.ofLp ${i},${v}.s.ofLp ${i}` ||
      change.step.text !== `change (${z}.x ${i} + ${v}.x ${i}) * (${z}.s ${i} + ${v}.s ${i}) = _` ||
      change.before.target !==
        `(${z}.shift ${v}).x.ofLp ${i} * (${z}.shift ${v}).s.ofLp ${i} = ${n} + ${v}.x.ofLp ${i} * ${v}.s.ofLp ${i}` ||
      change.before.target.replaceAll(".ofLp", "") !== d.conclusion?.replace(/\s+/g, " ")
    )
      return
  } else if (
    facts.get(app.text) !== app.type ||
    factors.some((x) => facts.get(x) !== "ℝ") ||
    target !== d.conclusion
  )
    return
  const [x, u, y, v, value] = [...factors, n].map((s) => render(parts(s.replace(".ofLp", ""))))
  const mixed = `${y} \\cdot ${u} + ${x} \\cdot ${v}`
  const original = `${x} \\cdot ${y}`
  const residual = `${u} \\cdot ${v}`
  return [
    {
      paragraph: [
        change
          ? "Write each updated coordinate as its original value plus its increment. Expanding the product gives"
          : "Expand the product and group the two cross terms:",
      ],
    },
    { display: `(${x}+${u})(${y}+${v}) = ${original} + (${mixed}) + ${residual}.` },
    { paragraph: [change ? "The linearized equation gives" : "By hypothesis,"] },
    { display: `${mixed} = ${value} - ${original}.` },
    {
      paragraph: [
        "Substitution cancels ",
        { math: original },
        ", leaving ",
        { math: `${value} + ${residual}` },
        ".",
      ],
    },
  ]
}

function evenPower(t: Trace, d: Declaration): Block[] | undefined {
  const { facts, target } = t.before
  const match = target.match(/^(\S+) \^ (\S+) (≤|<) (\S+) \^ \2$/)
  if (!match || target !== d.conclusion || t.terms.length !== 1) return
  const [, b, n, op, a] = match
  const strict = op === "<"
  const name = strict ? "pow_lt_pow_left₀" : "pow_le_pow_left₀"
  const head = t.provenance?.head
  const even = t.step.text.match(/^simpa \[(\S+)\.neg_pow\] using /)?.[1]
  const h = [...facts.values()]
  if (
    !even ||
    facts.get(even) !== `Even ${n}` ||
    facts.get(n) !== "ℕ" ||
    !facts.has(a) ||
    facts.get(a) !== facts.get(b) ||
    !h.includes(`${a} ${op} ${b}`) ||
    !h.includes(`${b} ≤ 0`) ||
    (strict && !h.includes(`${n} ≠ 0`)) ||
    head?.kind !== "constant" ||
    head.name !== name ||
    !t.provenance?.references?.some((r) => r.name === "Even.neg_pow" && r.text === "neg_pow") ||
    t.terms[0] !== `(-${b}) ^ ${n} ${op} (-${a}) ^ ${n}`
  )
    return
  return [
    {
      paragraph: [
        "Negating reverses the comparison, so ",
        { math: render(parts(`0 ≤ -${b} ${op} -${a}`)) },
        ". ",
        ...(strict
          ? [
              "Since ",
              { math: render(parts(`${n} ≠ 0`)) },
              ", taking this power is strictly increasing on nonnegative elements.",
            ]
          : ["Taking a natural power preserves order on nonnegative elements."]),
        " Hence ",
        { math: render(parts(t.terms[0])) },
        ". As the exponent is even, both minus signs disappear.",
      ],
    },
  ]
}

function oddPower(t: Trace, split: Trace, close: Trace, d: Declaration): Block[] | undefined {
  const { target, facts } = t.before
  const match = target.match(/^(\S+) \^ (\S+) ≤ 0 ↔ \1 ≤ 0$/)
  const hypothesis = close.step.text.match(/^simp at (\S+)$/)?.[1]
  if (!match || !hypothesis || target !== d.conclusion) return
  const [, x, n] = match
  if (
    facts.get(hypothesis) !== `Odd ${n}` ||
    facts.get(n) !== "ℕ" ||
    ![...facts.values()].includes(`LinearOrder ${facts.get(x)}`) ||
    t.step.text !==
      `rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ${hypothesis}.pow_neg_iff, pow_eq_zero_iff]` ||
    t.rewrites.length !== 4 ||
    t.rewrites[0] !== `${x} ^ ${n} < 0 ∨ ${x} ^ ${n} = 0 ↔ ${x} ≤ 0` ||
    t.rewrites[1] !== `${x} ^ ${n} < 0 ∨ ${x} ^ ${n} = 0 ↔ ${x} < 0 ∨ ${x} = 0` ||
    t.rewrites[2] !== `${x} < 0 ∨ ${x} ^ ${n} = 0 ↔ ${x} < 0 ∨ ${x} = 0` ||
    t.rewrites[3] !== `${x} < 0 ∨ ${x} = 0 ↔ ${x} < 0 ∨ ${x} = 0` ||
    split.before.target !== `${n} ≠ 0` ||
    split.step.text !== "rintro rfl" ||
    close.before.target !== "False" ||
    close.before.facts.get(hypothesis) !== "Odd 0"
  )
    return
  const m = (s: string) => ({ math: render(parts(s)) })
  return [
    {
      paragraph: [
        "Since ",
        m(n),
        " is odd, it cannot be zero. An odd power is negative exactly when its base is negative, and a nonzero exponent gives ",
        m(`${x} ^ ${n} = 0 ↔ ${x} = 0`),
        ". These are precisely the two alternatives for a nonpositive number.",
      ],
    },
  ]
}

export function algebraArgument(trace: Trace[], d: Declaration): Block[] | undefined {
  if (
    !trace.length ||
    trace.length > 3 ||
    !trace.every(
      (t, i) =>
        t.provenance?.kind === "tactic" &&
        t.provenance.target === "goal" &&
        (i === trace.length - 1
          ? !t.after.length
          : t.after.length === 1 && sameGoal(t.after[0], trace[i + 1].before)),
    )
  )
    return
  if (trace.length === 3) return oddPower(trace[0], trace[1], trace[2], d)
  if (trace.length === 1 && trace[0].step.text.startsWith("simpa")) return evenPower(trace[0], d)
  return product(trace[trace.length - 1], trace.at(-2), d)
}

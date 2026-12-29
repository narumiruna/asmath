import { declaration } from "./declarations.ts"
import { matchesProof, symbol } from "./evidence.ts"
import { same, sameGoal } from "./inference.ts"
import { type Part, parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
import type { Trace } from "./trace.ts"

const identifier = (s: string) => /^[\p{L}_][\p{L}\p{M}\d_'₀-₉]*$/u.test(s) && s !== "_"
const flat = (s: string) => s.replace(/\s+/g, " ").trim()
const equal = (s: string | undefined, expected: string) => !!s && same(parts(s), parts(expected))
const math = (s: string) => render(parts(s))

// Check both the source binders and Lean's local context. Exclude competing
// instances: the adjoint and the inner products must use the same structures.
function typed(d: Declaration, t: Trace, spaces: string[], ...parameters: [string, string][]) {
  const { facts } = t.before
  const names = [...spaces, ...parameters.map(([name]) => name)]
  if (!names.every(identifier) || new Set(names).size !== names.length) return false
  const bindings = declaration(d)?.bindings
  if (
    bindings?.length !== facts.size ||
    bindings.some((b) => b.notation || (b.name && !facts.has(b.name)))
  )
    return false
  const args = new Map<string, Part[]>()
  const instances: Part[][] = []
  const header = parts(d.signature)
  const binders = d.context.filter((s) => /^variables?\s/.test(s)).flatMap((s) => parts(s).slice(1))
  for (const p of [...binders, ...header.slice(0, header.indexOf(":"))]) {
    if (typeof p === "string") return false
    const i = p.args.indexOf(":")
    const type = p.args.slice(i + 1)
    if (p.open === "[") instances.push(type)
    else {
      if (i < 1) return false
      for (const name of p.args.slice(0, i)) {
        if (typeof name !== "string") return false
        args.set(name, type)
      }
    }
  }
  const classes = spaces.flatMap((s) => [
    `NormedAddCommGroup ${s}`,
    `InnerProductSpace ℝ ${s}`,
    ...(spaces.length > 1 ? [`CompleteSpace ${s}`] : []),
  ])
  const checked = [...facts.values()]
  return (
    !args.has("ℝ") &&
    !args.has("EReal") &&
    !args.has("Set") &&
    facts.size === names.length + classes.length &&
    spaces.every((s) => args.get(s)?.[0] === "Type" && /^Type(?: |$)/.test(facts.get(s) ?? "")) &&
    classes.every(
      (c) => checked.includes(c) && instances.filter((xs) => same(xs, parts(c))).length === 1,
    ) &&
    parameters.every(([n, type]) => facts.get(n) === type && same(args.get(n) ?? [], parts(type)))
  )
}

function reference(t: Trace, text: string, name = text) {
  const refs = t.provenance?.references?.filter((r) => r.text === text)
  return (
    !!refs?.length && !t.before.facts.has(text.split(".")[0]) && refs.every((r) => r.name === name)
  )
}

// Reordering independent simplifications does not change the argument.
function simp(t: Trace, ...rules: [string, string?, string?][]) {
  const list = t.step.text
    .match(/^simp\s+only\s*\[([^\]]+)\]$/)?.[1]
    .split(",")
    .map(flat)
  return (
    list?.length === rules.length &&
    t.provenance?.references?.length === rules.length &&
    rules.every(
      ([item, name, text]) => list.includes(item) && reference(t, text ?? item.split(" ")[0], name),
    )
  )
}

function fresh(t: Trace, name: string) {
  return identifier(name) && !t.before.facts.has(name)
}

function paragraph(strings: TemplateStringsArray, ...math: string[]): Block {
  return { paragraph: strings.flatMap((s, i) => (i < math.length ? [s, { math: math[i] }] : [s])) }
}

function pointwise(t: Trace, d: Declaration, goal: string) {
  const m = goal.match(/^supportFunction (\S+) (\S+) ≤ ↑(\S+) ↔ ∀ (\S+) ∈ /)
  if (!m) return
  const [, S, x, b, u] = m
  const H = t.before.facts.get(x)
  const point = `∀ ${u} ∈ ${S}, ⟪${u}, ${x}⟫ ≤ ${b}`
  if (
    !H ||
    !fresh(t, u) ||
    !typed(d, t, [H], [S, `Set ${H}`], [x, H], [b, "ℝ"]) ||
    goal !== `supportFunction ${S} ${x} ≤ ↑${b} ↔ ${point}` ||
    !equal(d.conclusion, `supportFunction ${S} ${x} ≤ (${b} : EReal) ↔ ${point}`) ||
    !simp(
      t,
      ["supportFunction", "Optimlib.supportFunction"],
      ["iSup₂_le_iff"],
      ["EReal.coe_le_coe_iff"],
      [`real_inner_comm ${x}`],
    )
  )
    return
  return [
    paragraph`By definition, the support of ${render([S])} in direction ${render([x])} is the extended-real supremum ${math(`⨆ ${u} ∈ ${S}, ⟪${x}, ${u}⟫`)}. If the supremum is at most ${render([b])}, then every term is too, since the supremum is an upper bound. Conversely, if ${render([b])} bounds every term above, the least upper bound is at most ${render([b])}.`,
    paragraph`If ${render([S])} is empty, the supremum is minus infinity and the pointwise condition is vacuous. An unbounded set can still have finite support in direction ${render([x])}. No finite upper bound exists exactly when the inner products in that direction are unbounded above.`,
    paragraph`The embedding of the reals preserves and reflects order, and ${math(`⟪${x}, ${u}⟫ = ⟪${u}, ${x}⟫`)} by symmetry of the real inner product. This gives the stated pointwise bounds.`,
  ]
}

function adjoint(A: string) {
  return `{${render([A])}}^{*}`
}

function affine(t: Trace, d: Declaration, goal: string) {
  const m = goal.match(/^\(∀ (\S+) ∈ (\S+), ⟪(\S+) \+ (\S+) \S+, (\S+)⟫ ≤ (\S+)\) ↔ /)
  if (!m) return
  const [, u, S, a, A, x, b] = m
  const H = t.before.facts.get(x)
  const E = t.before.facts.get(S)?.match(/^Set (\S+)$/)?.[1]
  const lhs = `(∀ ${u} ∈ ${S}, ⟪${a} + ${A} ${u}, ${x}⟫ ≤ ${b})`
  const bound = `${b} - ⟪${a}, ${x}⟫`
  if (
    !H ||
    !E ||
    !fresh(t, u) ||
    !typed(d, t, [E, H], [a, H], [A, `${E} →L[ℝ] ${H}`], [S, `Set ${E}`], [x, H], [b, "ℝ"]) ||
    goal !==
      `${lhs} ↔ supportFunction ${S} ((ContinuousLinearMap.adjoint ${A}) ${x}) ≤ ↑(${bound})` ||
    !equal(
      d.conclusion,
      `${lhs} ↔ supportFunction ${S} (${A}.adjoint ${x}) ≤ (↑(${bound}) : EReal)`,
    ) ||
    !symbol(t, "adjoint", "ContinuousLinearMap.adjoint") ||
    !simp(
      t,
      ["supportFunction_le_coe_iff", "Optimlib.supportFunction_le_coe_iff"],
      [
        `${A}.adjoint_inner_right`,
        "ContinuousLinearMap.adjoint_inner_right",
        "adjoint_inner_right",
      ],
      ["inner_add_left"],
      ["le_sub_iff_add_le'"],
    )
  )
    return
  const direction = `${adjoint(A)} ${render([x])}`
  const term = `\\langle ${render([u])}, ${direction}\\rangle`
  return [
    paragraph`For ${math(`${u} ∈ ${S}`)}, additivity and the defining identity of the adjoint ${adjoint(A)} give`,
    {
      display: `${math(`⟪${a} + ${A} ${u}, ${x}⟫ = ⟪${a}, ${x}⟫ + ⟪${A} ${u}, ${x}⟫ = ⟪${a}, ${x}⟫`)} + ${term}.`,
    },
    paragraph`Subtracting the constant term gives ${`${term} \\le ${math(bound)}`} for every such ${render([u])}. By the pointwise criterion for a support bound, this is equivalent to bounding the support of ${render([S])} in direction ${direction} by ${math(bound)} in the extended reals.`,
  ]
}

function image(t: Trace, last: Trace, d: Declaration, goal: string) {
  const m = goal.match(
    /^\(fun (\S+) => (\S+) \+ (\S+) \S+\) '' Metric.closedBall 0 (\S+) ⊆ \{(\S+) \| ⟪(\S+), \S+⟫ ≤ (\S+)\} ↔ /,
  )
  if (
    !m ||
    t.after.length !== 1 ||
    !sameGoal(t.after[0], last.before) ||
    t.rewrites.length !== 2 ||
    !sameGoal({ ...t.before, target: t.rewrites[1] }, last.before) ||
    t.terms.length ||
    last.terms.length !== 1 ||
    last.rewrites.length
  )
    return
  const [, u, c, A, r, y, a, b] = m
  const H = t.before.facts.get(a)
  const E = t.before.facts.get(A)?.match(/^(\S+) →L\[ℝ\] /)?.[1]
  const hr = last.step.text.match(/\s(\S+)$/)?.[1]
  const z = flat(t.rewrites[0]).match(/^\(∀ (\S+) ∈ /)?.[1]
  const v = flat(t.rewrites[1]).match(/^\(∀ ⦃(\S+) : /)?.[1]
  const w = flat(last.terms[0]).match(/^\(∀ (\S+) ∈ /)?.[1]
  if (
    !H ||
    !E ||
    !hr ||
    !z ||
    !v ||
    !w ||
    ![u, y, z, v, w].every((n) => fresh(t, n)) ||
    !typed(
      d,
      t,
      [E, H],
      [c, H],
      [A, `${E} →L[ℝ] ${H}`],
      [a, H],
      [b, "ℝ"],
      [r, "ℝ"],
      [hr, `0 ≤ ${r}`],
    )
  )
    return
  const ball = `Metric.closedBall 0 ${r}`
  const set = `(fun ${u} => ${c} + ${A} ${u}) '' ${ball}`
  const half = `{${y} | ⟪${a}, ${y}⟫ ≤ ${b}}`
  const margin = `${r} * ‖(ContinuousLinearMap.adjoint ${A}) ${a}‖ ≤ ${b}`
  const rhs = `⟪${a}, ${c}⟫ + ${margin}`
  const reduced = `(∀ ⦃${v} : ${E}⦄, ${v} ∈ ${ball} → ${c} + ${A} ${v} ∈ ${half}) ↔ ${rhs}`
  if (
    goal !== `${set} ⊆ ${half} ↔ ${rhs}` ||
    !equal(d.conclusion, `${set} ⊆ ${half} ↔ ⟪${a}, ${c}⟫ + ${r} * ‖${A}.adjoint ${a}‖ ≤ ${b}`) ||
    !symbol(t, "Metric.closedBall") ||
    !symbol(t, "adjoint", "ContinuousLinearMap.adjoint") ||
    !equal(t.step.text, "rw [Set.subset_def, Set.forall_mem_image]") ||
    (t.provenance?.references?.length &&
      (t.provenance.references.length !== 2 ||
        !reference(t, "Set.subset_def") ||
        !reference(t, "Set.forall_mem_image"))) ||
    flat(t.rewrites[0]) !== `(∀ ${z} ∈ ${set}, ${z} ∈ ${half}) ↔ ${rhs}` ||
    flat(t.rewrites[1]) !== reduced ||
    !equal(
      last.step.text,
      `simpa only [Set.mem_ofPred_eq, real_inner_comm ${a}] using robustAffineBall_iff ${c} ${A} ${a} ${b} ${hr}`,
    ) ||
    last.provenance?.head?.kind !== "constant" ||
    last.provenance.head.name !== "Optimlib.robustAffineBall_iff" ||
    last.provenance.references?.length !== 3 ||
    !reference(last, "robustAffineBall_iff", "Optimlib.robustAffineBall_iff") ||
    !reference(last, "Set.mem_ofPred_eq") ||
    !reference(last, "real_inner_comm") ||
    flat(last.terms[0]) !==
      `(∀ ${w} ∈ ${ball}, ⟪${c} + ${A} ${w}, ${a}⟫ ≤ ${b}) ↔ ⟪${c}, ${a}⟫ + ${margin}`
  )
    return
  const point = `${c} + ${A} ${u}`
  return [
    paragraph`The image lies in the half-space exactly when ${math(`⟪${a}, ${point}⟫ ≤ ${b}`)} for every ${render([u])} with ${math(`‖${u}‖ ≤ ${r}`)}. By symmetry of the real inner product, this means ${math(`⟪${point}, ${a}⟫ ≤ ${b}`)} for all such ${render([u])}.`,
    paragraph`Since ${math(`0 ≤ ${r}`)}, we can apply the affine ball criterion with linear part ${render([A])}, adjoint ${adjoint(A)}, and normal ${render([a])}. It makes these bounds equivalent to`,
    {
      display: `${math(`⟪${c}, ${a}⟫ + ${r}`)} \\left\\lVert ${adjoint(A)} ${render([a])} \\right\\rVert \\le ${render([b])}.`,
    },
    paragraph`Symmetry again gives ${math(`⟪${c}, ${a}⟫ = ⟪${a}, ${c}⟫`)}.`,
  ]
}

export function supportArgument(trace: Trace[], d: Declaration): Block[] | undefined {
  if (
    !["theorem", "lemma", "example"].includes(d.kind) ||
    !d.conclusion ||
    trace.length > 2 ||
    !matchesProof(d, trace) ||
    trace[0].provenance?.head ||
    trace.some(
      (t) =>
        t.before.branch ||
        t.provenance?.kind !== "tactic" ||
        t.provenance.target !== "goal" ||
        t.provenance.branches?.length,
    )
  )
    return
  const [t, last] = trace
  const goal = flat(t.before.target)
  try {
    if (last) return image(t, last, d, goal)
    if (
      t.terms.length ||
      t.rewrites.length ||
      !symbol(t, "supportFunction", "Optimlib.supportFunction") ||
      // The support function has codomain EReal. Lean does not always
      // report a symbol for the parameterless type in the source cast.
      t.before.facts.has("EReal") ||
      ["supportFunction", "EReal"].some((name) => resolveName(d, name) || ambiguousName(d, name)) ||
      t.provenance?.symbols?.some((s) => s.text === "EReal" && s.name !== "EReal")
    )
      return
    return pointwise(t, d, goal) ?? affine(t, d, goal)
  } catch {
    // Incomplete delimiters in an edited signature or tactic.
    return
  }
}

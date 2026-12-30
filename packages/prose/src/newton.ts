import { declaration, fresh } from "./declarations.ts"
import { matchesProof } from "./evidence.ts"
import { same, sameGoal } from "./inference.ts"
import { type Part, parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
import type { Trace } from "./trace.ts"

const flat = (s: string) => s.replace(/\s+/g, " ").trim()
function say(strings: TemplateStringsArray, ...math: string[]): Block {
  return {
    paragraph: strings.flatMap((s, i) =>
      i < math.length ? [s, { math: render(parts(math[i])) }] : [s],
    ),
  }
}

// Check the section hypotheses too: they need not occur in the conclusion.
function context(d: Declaration, t: Trace) {
  const { facts } = t.before
  const entries = [...facts]
  const [h, neighborhood] = entries.find(([, type]) => type.startsWith("LPNeighborhood ")) ?? []
  if (!h || !neighborhood) return
  const [, A, b, c, mu, z] = neighborhood.split(" ")
  const point = facts.get(z)?.match(/^LPPoint (\S+) (\S+)$/)
  if (!point) return
  const [, i, Y] = point
  const E = `EuclideanSpace ℝ ${i}`
  const X = facts.get(c)
  const header = parts(d.signature)
  const colon = header.indexOf(":")
  const bindings = declaration(d)?.bindings
  if (
    !X ||
    !d.conclusion ||
    colon < 0 ||
    !same(header.slice(colon + 1), parts(d.conclusion)) ||
    bindings?.length !== facts.size ||
    bindings.some((x) => x.notation || (x.name && !facts.has(x.name)))
  )
    return
  const params = new Map<string, Part[]>()
  const classes = new Set([
    `Fintype ${i}`,
    `NormedAddCommGroup ${Y}`,
    `InnerProductSpace ℝ ${Y}`,
    `FiniteDimensional ℝ ${Y}`,
  ])
  const groups = d.context.flatMap((s) => (/^variables?\s/.test(s) ? parts(s).slice(1) : []))
  for (const p of [...groups, ...header.slice(0, colon)]) {
    if (typeof p === "string") return
    if (p.open === "[") {
      const type = p.args.join(" ")
      if (!classes.delete(type) || !entries.some(([, v]) => v === type)) return
      continue
    }
    const j = p.args.indexOf(":")
    if (j < 1) return
    for (const name of p.args.slice(0, j)) {
      if (typeof name !== "string" || !/^\p{L}[\p{L}\p{N}_']*$/u.test(name) || params.has(name))
        return
      params.set(name, p.args.slice(j + 1))
    }
  }
  const reserved =
    `LPNeighborhood LPNewtonDirection LPPoint Function.Surjective Fintype.card EuclideanSpace ℝ ℕ
    lpShortRatio lpShortDirection lpShortStep lpShortIterate NormedAddCommGroup InnerProductSpace FiniteDimensional`.split(
      /\s+/,
    )
  const notation = `local notation "${X}" => ${E}`
  if (
    classes.size ||
    reserved.some((n) => {
      const prior = resolveName(d, n)
      return (
        params.has(n.split(".")[0]) ||
        ambiguousName(d, n) ||
        (prior && (prior.namespace !== "Optimlib" || !/^lp/i.test(n)))
      )
    }) ||
    d.context.some((s) => !/^(open|variables?|include)\s/.test(s) && flat(s) !== notation) ||
    (X !== E && (params.has(X) || !d.context.some((s) => flat(s) === notation))) ||
    ![i, Y].every((n) => params.get(n)?.[0] === "Type" && /^Type(?: |$)/.test(facts.get(n) ?? ""))
  )
    return
  function typed(name: string, type: string, checked = type) {
    return facts.get(name) === checked && same(params.get(name) ?? [], parts(type))
  }
  const hA = entries.find(([n]) =>
    typed(n, `Function.Surjective ${A}`, `Function.Surjective ⇑${A}`),
  )?.[0]
  if (
    !hA ||
    !typed(A, `${E} →L[ℝ] ${Y}`, `${X} →L[ℝ] ${Y}`) ||
    !typed(b, Y) ||
    !typed(c, E, X) ||
    !typed(mu, "ℝ") ||
    !typed(z, point[0]) ||
    !typed(h, `LPNeighborhood ${A} ${b} ${c} ${mu} ${z}`)
  )
    return
  return { h, hA, A, b, c, mu, z, i, pointType: point[0], typed }
}

function resolved(t: Trace, expected: string, source?: Declaration) {
  const names = expected.split(/\s+/)
  const uses = source ? t.provenance?.symbols : t.provenance?.references
  const origin = source ? source.conclusionStart : t.step.start
  const lines = (source?.conclusion ?? t.step.text).split("\n")
  let previous = { line: -1, character: 0 }
  return (
    origin &&
    uses?.length === names.length &&
    uses.every(({ text, name, start, end }, i) => {
      if (
        start.line < previous.line ||
        (start.line === previous.line && start.character < previous.character)
      )
        return false
      previous = end
      const line = start.line - origin.line
      const col = start.character - (line === 0 ? origin.character : 0)
      return (
        name === names[i] &&
        (name === text || name.endsWith(`.${text}`)) &&
        !t.before.facts.has(text.split(".")[0]) &&
        end.line === start.line &&
        end.character === start.character + text.length &&
        col >= 0 &&
        lines[line]?.startsWith(text, col)
      )
    })
  )
}

export function newtonArgument(trace: Trace[], d: Declaration): Block[] | undefined {
  const [t, last] = trace
  if (
    !d.conclusion ||
    !/^(theorem|lemma|example)$/.test(d.kind) ||
    !matchesProof(d, trace) ||
    trace.length > 2 ||
    t.rewrites.length !== 2 ||
    trace.some(
      (s) =>
        s.before.branch ||
        s.terms.length ||
        s.provenance?.kind !== "tactic" ||
        s.provenance.target !== "goal" ||
        s.provenance.branches?.length,
    )
  )
    return
  let ctx: ReturnType<typeof context>
  try {
    ctx = context(d, t)
  } catch {
    return
  }
  if (!ctx) return
  const { h, hA, A, b, c, mu, z, i, typed } = ctx
  const { facts, target } = t.before
  const card = `Fintype.card ${i}`
  const ratio = `lpShortRatio (${card})`
  const used = new Set(facts.keys())
  const q = fresh("q", used)
  const [first, second] = t.rewrites.map(flat)
  if (!last) {
    const v = target.match(/\.shift (\S+)$/)?.[1]
    if (!v) return
    const hd = [...facts.keys()].find((name) =>
      typed(name, `LPNewtonDirection ${A} ${z} (${ratio} * ${mu}) ${v}`),
    )
    const shifted = `${z}.shift ${v}`
    if (
      !hd ||
      z === v ||
      !typed(v, ctx.pointType) ||
      flat(d.conclusion) !== target ||
      target !== `lpShortStep ${A} ${mu} ${z} = ${shifted}` ||
      flat(t.step.text) !==
        `rw [lpShortStep, (existsUnique_lpNewtonDirection ${hA} ${h}.x_pos ${h}.s_pos _).unique (${h}.direction ${hA}) ${hd}]` ||
      !resolved(t, "Optimlib.lpShortStep Optimlib.LPPoint.shift", d) ||
      !resolved(
        t,
        `Optimlib.lpShortStep Optimlib.existsUnique_lpNewtonDirection
        ExistsUnique.unique Optimlib.LPNeighborhood.direction`,
      ) ||
      first !== `${z}.shift (lpShortDirection ${A} ${mu} ${z}) = ${shifted}` ||
      second !== `${shifted} = ${shifted}`
    )
      return
    return [
      say`The neighborhood condition at ${z} makes every primal and slack coordinate positive. Together with surjectivity of ${A}, this guarantees a unique solution of the Newton system at each target.`,
      say`Write ${q} for the short-step ratio. Both the chosen direction and the given direction ${v} solve this system at target ${`${q} * ${mu}`}. By uniqueness they coincide, so the full step adds ${v} to ${z} componentwise.`,
    ]
  }
  const k = target.match(/^\(lpShortIterate \S+ \S+ \S+ (\S+)\)\.gap /)?.[1]
  if (!k || !typed(k, "ℕ")) return
  const point = `(lpShortIterate ${A} ${mu} ${z} ${k})`
  const power = `${ratio} ^ ${k}`
  const rhs = `${power} * (↑(${card}) * ${mu})`
  if (
    flat(d.conclusion) !== `${point}.gap ${b} ${c} = ${power} * (${card} * ${mu})` ||
    flat(target) !== `${point}.gap ${b} ${c} = ${rhs}` ||
    flat(t.step.text) !== `rw [LPPoint.gap, (${h}.iterate ${hA} ${k}).gap_eq]` ||
    !resolved(
      t,
      "Optimlib.lpShortIterate Optimlib.LPPoint.gap Optimlib.lpShortRatio Fintype.card Fintype.card",
      d,
    ) ||
    !resolved(
      t,
      "Optimlib.LPPoint.gap Optimlib.LPNeighborhood.iterate Optimlib.LPNeighborhood.gap_eq",
    ) ||
    first !== `⟪${c}, ${point}.x⟫ - ⟪${b}, ${point}.y⟫ = ${rhs}` ||
    second !== `↑(${card}) * (${power} * ${mu}) = ${rhs}` ||
    t.after.length !== 1 ||
    !sameGoal(t.after[0], last.before) ||
    !sameGoal({ ...t.before, target: t.rewrites[1] }, last.before) ||
    last.step.text !== "ring" ||
    last.rewrites.length
  )
    return
  const n = fresh("n", used)
  return [
    say`Let ${n} be the number of coordinates and ${q} the short-step ratio. The initial point ${z} lies in the neighborhood for ${mu}. Since ${A} is surjective, each step preserves neighborhood membership while multiplying the parameter by ${q}. After ${k} steps the parameter is therefore ${`${q} ^ ${k} * ${mu}`}.`,
    say`By the neighborhood gap identity, the primal–dual gap is ${n} times this parameter. Reordering the real factors gives`,
    { display: `${render(parts(`${n} * (${q} ^ ${k} * ${mu}) = ${q} ^ ${k} * (${n} * ${mu})`))}.` },
  ]
}

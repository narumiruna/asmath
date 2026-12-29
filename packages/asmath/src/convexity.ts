import { fresh } from "./declarations.ts"
import { matchesProof, samePosition } from "./evidence.ts"
import { same, sameGoal } from "./inference.ts"
import { type Part, parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
import type { Goal, Trace } from "./trace.ts"

const id = /^[\p{L}][\p{L}\p{N}_']*$/u
const words = (s: string) => s.trim().replace(/\s+/g, " ")
const display = (s: string) => ({ display: `${render(parts(s))}.` })
function say(strings: TemplateStringsArray, ...math: string[]): Block {
  const paragraph: (string | { math: string })[] = []
  strings.forEach((s, i) => {
    if (s) paragraph.push(s)
    if (i < math.length) paragraph.push({ math: render(parts(math[i])) })
  })
  return { paragraph }
}

// Check the same contract for a cited earlier lemma as for the current goal.
// In particular, convexity alone says nothing about cancelling positive scalars.
function contract(d: Declaration, goal?: Goal) {
  if (!d.conclusion || !/^(theorem|lemma|example)$/.test(d.kind)) return
  const claim = words(d.conclusion)
  const interval = claim.match(/^IsMinOn (\S+) \(Icc (\S+) (\S+)\) \2$/)
  const set = claim.match(/^IsMinOn (\S+) (\S+) (\S+)$/)
  const whole = claim.match(/^∀ (\S+), (\S+) (\S+) ≤ \2 \1$/)
  const f = interval?.[1] ?? set?.[1] ?? whole?.[2]
  const a = interval?.[2] ?? set?.[3] ?? whole?.[3]
  const b = interval?.[3]
  if (!f || !a) return
  const s = interval ? `(Icc ${a} ${b})` : (set?.[2] ?? "univ")
  const x = whole?.[1]
  const signature = parts(d.signature)
  const colon = signature.indexOf(":")
  if (colon < 0 || !same(signature.slice(colon + 1), parts(claim))) return
  const params = new Map<string, Part[]>()
  const instances: string[] = []
  const groups = d.context.flatMap((line) =>
    /^variables?\s/.test(line) ? parts(line).slice(1) : [],
  )
  for (const g of [...groups, ...signature.slice(0, colon)]) {
    if (typeof g === "string") return
    if (g.open === "[") {
      instances.push(g.args.join(" "))
      continue
    }
    const i = g.args.indexOf(":")
    if (i < 1) return
    for (const name of g.args.slice(0, i)) {
      if (typeof name !== "string" || !id.test(name) || params.has(name)) return
      params.set(name, g.args.slice(i + 1))
    }
  }
  const [E, arrow, B, extra] = params.get(f) ?? []
  if (extra || arrow !== "→" || typeof E !== "string" || typeof B !== "string") return
  const classes = [
    `AddCommGroup ${B}`,
    `PartialOrder ${B}`,
    `IsOrderedAddMonoid ${B}`,
    `Module ℝ ${B}`,
    `IsOrderedModule ℝ ${B}`,
    `PosSMulReflectLE ℝ ${B}`,
  ]
  if (!interval)
    classes.push(
      `AddCommGroup ${E}`,
      `TopologicalSpace ${E}`,
      `Module ℝ ${E}`,
      `IsTopologicalAddGroup ${E}`,
      `ContinuousSMul ℝ ${E}`,
    )
  const reserved = [
    ..."IsMinOn IsLocalMinOn IsLocalMin IsMinFilter ConvexOn Icc Ioc univ Set ℝ AffineMap.lineMap Continuous MapsTo one_pos".split(
      " ",
    ),
    ...classes.map((c) => c.split(" ")[0]),
  ]
  if (
    d.context.some((line) => !/^(open|variables?)\s/.test(line)) ||
    reserved.some((n) => params.has(n.split(".")[0]) || resolveName(d, n) || ambiguousName(d, n))
  )
    return
  const checked = goal && [...goal.facts.values()]
  if (classes.some((c) => !instances.includes(c) || (checked && !checked.includes(c)))) return
  for (const type of interval ? [B] : [E, B]) {
    if (
      params.get(type)?.[0] !== "Type" ||
      (goal && !/^Type( |$)/.test(goal.facts.get(type) ?? ""))
    )
      return
  }
  function typed(n: string, t: string) {
    return same(params.get(n) ?? [], parts(t)) && (!goal || goal.facts.get(n) === t)
  }
  function proof(t: string) {
    return [...params.keys()].find((n) => typed(n, t))
  }
  const feasible = interval ? proof(`${a} < ${b}`) : set ? proof(`${a} ∈ ${s}`) : undefined
  const local = proof(whole ? `IsLocalMin ${f} ${a}` : `IsLocalMinOn ${f} ${s} ${a}`)
  const convex = proof(`ConvexOn ℝ ${s} ${f}`)
  if (
    !local ||
    !convex ||
    (!whole && !feasible) ||
    !typed(f, `${E} → ${B}`) ||
    !typed(a, E) ||
    (b ? E !== "ℝ" || a === b || !typed(b, E) : set && !typed(s, `Set ${E}`)) ||
    (x && (!id.test(x) || params.has(x))) ||
    (goal &&
      (goal.branch ||
        goal.target !== (x ? `∀ (${x} : ${E}), ${f} ${a} ≤ ${f} ${x}` : claim) ||
        [...goal.facts].some(
          ([n, v]) =>
            !/^inst✝/.test(n) &&
            !typed(n, v) &&
            !(params.get(n)?.[0] === "Type" && /^Type( |$)/.test(v)),
        )))
  )
    return
  return { f, a, b, s, x, E, B, local, convex, feasible }
}

type Data = NonNullable<ReturnType<typeof contract>>

function cites(t: Trace, ...names: string[]) {
  const refs = t.provenance?.references
  return (
    refs?.length === names.length &&
    refs.every(({ name, text, start, end }, i) => {
      const line = start.line - t.step.start.line
      const col = start.character - (line ? 0 : t.step.start.character)
      const source = t.provenance?.kind === "term" ? t.step.text.slice(6) : t.step.text
      return (
        name === names[i] &&
        (name === text || name.endsWith(`.${text}`)) &&
        !t.before.facts.has(text.split(".")[0]) &&
        start.line === end.line &&
        end.character === start.character + text.length &&
        col >= 0 &&
        source.split("\n")[line]?.slice(col, col + text.length) === text
      )
    })
  )
}

function helper(d: Declaration, t: Trace, interval: boolean) {
  const ref = t.provenance?.references?.[0]
  if (!ref || ref.name !== ref.text) return
  const earlier = resolveName(d, ref.name)
  if (!earlier || [earlier.namespace, earlier.name].filter(Boolean).join(".") !== ref.name) return
  const result = contract(earlier)
  if (result && !result.x && !!result.b === interval) return ref.name
}

// Check every intermediate goal, including both continuations of the split.
function chain(steps: Trace[], ...branches: Trace[]) {
  return steps.every((t, i) => {
    const next = i + 1 === steps.length ? branches : [steps[i + 1]]
    return t.after.length === next.length && next.every((s, k) => sameGoal(t.after[k], s.before))
  })
}

// An inner proof ends with no goals. Resume the outer context with only the
// proved fact, never the rewrites or hypotheses private to that proof.
function state(
  t: Trace,
  base: Goal,
  target: string,
  add: Record<string, string> = {},
  remove: string[] = [],
  branch = base.branch,
) {
  const facts = new Map(base.facts)
  for (const n of remove) if (!facts.delete(n)) return false
  for (const [n, v] of Object.entries(add)) {
    if (!id.test(n) || facts.has(n)) return false
    facts.set(n, v)
  }
  return sameGoal(t.before, { target, branch, facts })
}

function intervalProof(
  ts: Trace[],
  { f, a, b, local, convex, feasible }: Data,
): Block[] | undefined {
  if (ts.length !== 11) return
  const [intro, reduce, rw, split, eq, near, inside, pick, weights, cancel, calc] = ts
  if (
    !chain([intro, reduce, rw, split], eq, near) ||
    eq.after.length ||
    !chain([near, inside, pick, weights, cancel, calc])
  )
    return
  const [, c, hc] = words(intro.step.text).split(" ")
  const lt = split.step.text.match(/\|\s*(\S+)\s*\)$/)?.[1]
  const names = (t: Trace) => t.step.text.match(/with\s*⟨([^⟩]+)⟩/)?.[1].split(/,\s*/) ?? []
  const [y, fy, hy] = names(pick)
  const [u, v, hu, hv, sum] = names(weights)
  const h1 = words(near.step.text).split(" ")[1]
  const h2 = words(inside.step.text).split(" ")[1]
  const locals = [c, hc, y, fy, hy, u, v, hu, hv, sum, h1, h2, lt]
  if (!lt || locals.some((n) => !n) || new Set(locals).size !== locals.length) return
  const target = `${f} ${a} ≤ ${f} ${c}`
  const filter = `IsMinFilter ${f} (𝓝[≥] ${a}) ${a}`
  const z = `${u} * ${a} + ${v} * ${c}`
  const lower = `${f} ${a} ≤ ${f} (${z})`
  const left = `${u} • ${f} ${a} + ${v} • ${f} ${a}`
  const right = `${u} • ${f} ${a} + ${v} • ${f} ${c}`
  if (
    !state(reduce, intro.before, `${c} ∈ {x | (fun x ↦ ${f} ${a} ≤ ${f} x) x}`, {
      [c]: "ℝ",
      [hc]: `${c} ∈ Icc ${a} ${b}`,
    }) ||
    !state(rw, reduce.before, target) ||
    rw.rewrites[0] !== `IsMinFilter ${f} (𝓝[Icc ${a} ${b}] ${a}) ${a}` ||
    rw.rewrites[1] !== filter ||
    !state(split, rw.before, target, { [local]: filter }, [local]) ||
    !split.step.text.includes(`${hc}.1.eq_or_lt`) ||
    !state(
      eq,
      split.before,
      `${f} ${a} ≤ ${f} ${a}`,
      { [hc]: `${a} ∈ Icc ${a} ${b}` },
      [c, hc],
      "inl",
    ) ||
    !cites(eq, "le_rfl") ||
    !state(near, split.before, target, { [lt]: `${a} < ${c}` }, [], "inr") ||
    near.terms[0] !== `𝓝[>] ${a} ≤ 𝓝[≥] ${a}` ||
    !state(inside, near.before, target, {
      [h1]: `∀ᶠ (${y} : ℝ) in 𝓝[>] ${a}, ${f} ${a} ≤ ${f} ${y}`,
    }) ||
    !state(pick, inside.before, target, {
      [h2]: `∀ᶠ (${y} : ℝ) in 𝓝[>] ${a}, ${y} ∈ Ioc ${a} ${c}`,
    }) ||
    !cites(pick, "Filter.Eventually.and", "Filter.Eventually.exists") ||
    !pick.step.text.includes(`(${h1}.and ${h2}).exists`) ||
    !state(weights, pick.before, target, {
      [y]: "ℝ",
      [fy]: `${f} ${a} ≤ ${f} ${y}`,
      [hy]: `${y} ∈ Ioc ${a} ${c}`,
    }) ||
    !cites(weights, "Convex.mem_Ioc", "Iff.mp") ||
    !weights.step.text.includes(`(Convex.mem_Ioc ${lt}).mp ${hy}`) ||
    !state(
      cancel,
      weights.before,
      target,
      {
        [u]: "ℝ",
        [v]: "ℝ",
        [hu]: `0 ≤ ${u}`,
        [hv]: `0 < ${v}`,
        [sum]: `${u} + ${v} = 1`,
        [fy]: lower,
        [hy]: `${z} ∈ Ioc ${a} ${c}`,
      },
      [y, fy, hy],
    ) ||
    !state(calc, cancel.before, `${left} ≤ ${right}`) ||
    calc.terms.length !== 3 ||
    calc.terms[0] !== `${left} = ${f} ${a}` ||
    calc.terms[1] !== lower ||
    calc.terms[2] !== `${f} (${z}) ≤ ${right}` ||
    !words(calc.step.text).endsWith(
      `:= ${convex}.2 (left_mem_Icc.2 ${feasible}.le) ${hc} ${hu} ${hv}.le ${sum}`,
    )
  )
    return
  return [
    say`Take ${`${c} ∈ [${a}, ${b}]`}. If ${`${c} = ${a}`}, the values coincide. Otherwise ${`${a} < ${c}`}. Since ${`${a} < ${b}`}, local minimality on the interval gives ${`${f} ${a} ≤ ${f} ${y}`} for all points ${y} sufficiently close to ${a} on the right. The reals have points arbitrarily close on that side, so choose such a point with ${`${a} < ${y} ≤ ${c}`}.`,
    say`Write ${`${y} = ${z}`} with ${`${u} ≥ 0`}, ${`${v} > 0`} and ${`${u} + ${v} = 1`}. Indeed, take ${`${v} = (${y} - ${a}) / (${c} - ${a})`} and ${`${u} = 1 - ${v}`}; the strict lower bound on ${y} makes ${v} positive. Using the sum of the weights, the bound at ${y} and convexity between ${a} and ${c}, we obtain`,
    display(`${left} = ${f} ${a} ≤ ${f} (${z}) ≤ ${right}`),
    say`Cancel ${`${u} • ${f} ${a}`} on both sides. Multiplication by a positive scalar reflects order, so cancelling ${v} gives ${target}.`,
  ]
}

function segment(
  ts: Trace[],
  d: Declaration,
  { f, a, s, E, B, local, convex, feasible }: Data,
): Block[] | undefined {
  if (ts.length !== 14) return
  const [
    intro,
    line,
    start,
    end,
    cont,
    maps,
    subset,
    near,
    rw,
    pull,
    minimum,
    apply,
    restrict,
    finish,
  ] = ts
  if (
    !chain([intro, line, start, end, cont, maps, subset]) ||
    !chain([near, rw, pull]) ||
    !chain([minimum, apply, restrict])
  )
    return
  const [, x, hx] = words(intro.step.text).split(" ")
  const [g, h0, h1, hc, hm, hn, hmin] = [line, start, end, cont, maps, near, minimum].map(
    (t) => words(t.step.text).split(" ")[1],
  )
  const target = `${x} ∈ {x | (fun x ↦ ${f} ${a} ≤ ${f} x) x}`
  const image = `MapsTo (⇑${g}) (Icc 0 1) ${s}`
  const fg = `(${f} ∘ ⇑${g})`
  const atZero = `IsLocalMinOn ${fg} (Icc 0 1) 0`
  const global = `IsMinOn ${fg} (Icc 0 1) 0`
  const atStart = `IsLocalMinOn ${f} ${s} (${g} 0)`
  const lemma = helper(d, apply, true)
  if (
    !lemma ||
    !state(line, intro.before, target, { [x]: E, [hx]: `${x} ∈ ${s}` }) ||
    !state(start, line.before, target, { [g]: `ℝ →ᵃ[ℝ] ${E} := AffineMap.lineMap ${a} ${x}` }) ||
    !state(end, start.before, target, { [h0]: `${g} 0 = ${a}` }) ||
    !state(cont, end.before, target, { [h1]: `${g} 1 = ${x}` }) ||
    !state(maps, cont.before, target, { [hc]: `Continuous ⇑${g}` }) ||
    maps.terms[0] !== "Set ℝ" ||
    !state(subset, maps.before, image) ||
    !cites(subset, "Set.mapsTo_iff_image_subset", "segment_eq_image_lineMap") ||
    !words(subset.step.text).endsWith(`using ${convex}.1.segment_subset ${feasible} ${hx}`) ||
    !state(near, maps.before, target, { [hm]: image }) ||
    !state(rw, near.before, atZero) ||
    rw.rewrites[0] !== atStart ||
    !state(pull, rw.before, atZero, { [local]: atStart }, [local]) ||
    words(rw.step.text) !== `rw [← ${h0}] at ${local}` ||
    pull.terms[0] !== "0 ∈ Icc 0 1" ||
    !cites(pull, "IsLocalMinOn.comp_continuousOn", "Set.left_mem_Icc") ||
    !words(pull.step.text).startsWith(
      `exact ${local}.comp_continuousOn ${hm} ${hc}.continuousOn `,
    ) ||
    !state(minimum, near.before, target, { [hn]: atZero }) ||
    !state(apply, minimum.before, global) ||
    !cites(apply, lemma) ||
    words(apply.step.text) !== `refine ${lemma} one_pos ${hn} ?_` ||
    !state(restrict, apply.before, `ConvexOn ℝ (Icc 0 1) ${fg}`) ||
    !cites(restrict, "ConvexOn.comp_affineMap", "ConvexOn.subset", "convex_Icc") ||
    !words(restrict.step.text).startsWith(`exact (${convex}.comp_affineMap ${g}).subset ${hm} `) ||
    restrict.terms[0] !== `ConvexOn ℝ (⇑${g} ⁻¹' ${s}) ${fg}` ||
    restrict.terms[1] !== "Convex ℝ (Icc 0 1)" ||
    !state(finish, minimum.before, target, { [hmin]: global }) ||
    !cites(finish, "Function.comp_apply", "Set.mem_ofPred_eq", "Set.right_mem_Icc") ||
    !words(finish.step.text).startsWith(`simpa only [${h0}, ${h1}, `) ||
    finish.provenance?.head?.kind !== "local" ||
    finish.provenance.head.name !== hmin ||
    finish.terms[0] !== `1 ∈ {x | (fun x ↦ ${fg} 0 ≤ ${fg} x) x}` ||
    ![near, minimum].every((t) => t.terms[0] === `ℝ → ${B}` && t.terms[1] === "Set ℝ")
  )
    return
  const t = fresh("t", new Set(finish.before.facts.keys()))
  return [
    say`Fix ${`${x} ∈ ${s}`} and join ${a} to ${x} by the affine path`,
    display(`${g} ${t} = (1 - ${t}) • ${a} + ${t} • ${x}`),
    say`For ${`0 ≤ ${t} ≤ 1`} the coefficients are nonnegative and sum to one. Both endpoints belong to ${s}, so convexity of the set keeps the entire segment inside it.`,
    say`Continuity of addition and scalar multiplication makes ${g} continuous. Since ${`${g} 0 = ${a}`}, it sends a neighborhood of zero in ${"[0, 1]"} into the relative neighborhood of ${a} where ${f} is bounded below by ${`${f} ${a}`}. Thus ${`${f} ∘ ${g}`} has a local minimum at zero.`,
    say`The path preserves convex combinations, so convexity of ${f} on ${s} makes the composite convex on ${"[0, 1]"}. Since ${"0 < 1"}, the interval result makes this local minimum global. Evaluating at the other endpoint gives`,
    display(`${f} ${a} = ${f} (${g} 0) ≤ ${f} (${g} 1) = ${f} ${x}`),
  ]
}

function whole(t: Trace, d: Declaration, { f, a, x, E, local, convex }: Data): Block[] | undefined {
  const lemma = helper(d, t, false)
  if (
    !lemma ||
    !x ||
    !cites(t, lemma, "Set.mem_univ", "IsLocalMin.isLocalMinOn", "Set.mem_univ") ||
    words(d.body) !==
      `fun ${x} => (${lemma} (mem_univ ${a}) (${local}.isLocalMinOn univ) ${convex}) (mem_univ ${x})` ||
    t.terms.length !== 4 ||
    t.terms[0] !== `IsMinOn ${f} univ ${a}` ||
    t.terms[1] !== `${a} ∈ univ` ||
    t.terms[2] !== `IsLocalMinOn ${f} univ ${a}` ||
    t.terms[3] !== `${x} ∈ univ`
  )
    return
  return [
    say`Take ${`${x} ∈ ${E}`}. Restricting to the whole space leaves the neighborhoods of ${a} unchanged, so the minimum is still local there. The whole space contains both points and ${f} is convex on it. The convex-set result therefore makes ${a} a global minimizer, giving ${`${f} ${a} ≤ ${f} ${x}`}.`,
  ]
}

export function convexMinimum(trace: Trace[], d: Declaration): Block[] | undefined {
  if (![1, 11, 14].includes(trace.length) || !/^(IsMinOn |∀ )/.test(trace[0].before.target)) return
  const data = contract(d, trace[0].before)
  if (!data || !matchesProof(d, trace)) return
  if (data.x) {
    if (!d.end || !samePosition(trace[0].step.end, d.end) || trace[0].provenance?.target !== "term")
      return
    return whole(trace[0], d, data)
  }
  if (trace.some((t) => t.provenance?.kind !== "tactic" || t.provenance.target !== "goal")) return
  if (words(d.body.replace(/·/g, " ")) !== words(`by ${d.steps.map((s) => s.text).join(" ")}`))
    return
  return data.b ? intervalProof(trace, data) : segment(trace, d, data)
}

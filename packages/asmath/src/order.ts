import { builtin, declaration, monotonicity } from "./declarations.ts"
import { comparison, same, sameGoal } from "./inference.ts"
import { type Part, parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
import type { Goal, Trace } from "./trace.ts"

type Facts = Goal["facts"]
type Extremum = "min" | "max"
type Law = { law: string; f: string; set?: string; anti: boolean }
type Context = { facts: Facts; orders: Set<string>; laws: Law[] }

function ungroup(xs: Part[]) {
  while (xs.length === 1 && typeof xs[0] === "object" && xs[0].open === "(") xs = xs[0].args
  return xs
}

function pair(xs: Part[], op: string) {
  const items = ungroup(xs)
  const i = items.indexOf(op)
  if (i <= 0 || i !== items.lastIndexOf(op) || i === items.length - 1) return
  return [ungroup(items.slice(0, i)), ungroup(items.slice(i + 1))]
}

function name(x: Part | undefined): x is string {
  return typeof x === "string" && /^[\p{L}_][\p{L}\p{M}\d_'₀-₉]*$/u.test(x) && x !== "_"
}

function extreme(op: Extremum, left: string, right: string) {
  return `\\${op}\\{${left}, ${right}\\}`
}

function paragraph(strings: TemplateStringsArray, ...math: string[]): Block {
  return {
    paragraph: strings.flatMap((s, i) => (i < math.length ? [s, { math: math[i] }] : [s])),
  }
}

// A second order or an independent min/max operation need not agree with the
// LinearOrder. Restrict the argument to a single order on each carrier.
function ordered(facts: Facts, type: string) {
  const orders = [...facts.values()].filter(
    (s) =>
      /^(LinearOrder|PartialOrder|Preorder|LE|LT|Min|Max) /.test(s) &&
      s.slice(s.indexOf(" ") + 1) === type,
  )
  return name(type) && orders.length === 1 && orders[0] === `LinearOrder ${type}`
}

// Match named assumptions against the source bindings, not just similarly
// printed hypotheses in the goal. Keep only the fragment needed below.
function corroborated(d: Declaration, facts: Facts) {
  const context: Context = { facts: new Map(), orders: new Set(), laws: [] }
  const statement = declaration(d)
  if (statement?.content.kind !== "claim") return
  for (const { name, type, instance } of statement.bindings) {
    if (!type) continue
    if (type.kind === "ref" && type.binding && facts.get(name) === type.name)
      context.facts.set(name, type.name)
    if (type.kind === "binary" && type.left.kind === "ref" && type.right.kind === "ref") {
      const op = type.op === "->" ? "→" : type.op
      const expected = `${type.left.name} ${op} ${type.right.name}`
      if (facts.get(name) === expected) context.facts.set(name, expected)
    }
    if (type.kind !== "apply" || !type.args.every((x) => x.kind === "ref")) continue
    const args = type.args.map((x) => x.name)
    if (
      instance &&
      builtin(type.head, "LinearOrder") &&
      args.length === 1 &&
      ordered(facts, args[0])
    ) {
      context.orders.add(args[0])
      continue
    }
    const expected = [type.head.name, ...args].join(" ")
    if (facts.get(name) !== expected) continue
    if (builtin(type.head, "Set")) context.facts.set(name, expected)
    const mono = monotonicity(type)
    if (mono) context.laws.push({ law: name, f: args[0], set: args[1], anti: !mono.increasing })
  }
  return context
}

function domain({ facts, orders }: Context, a: string, b: string) {
  const type = facts.get(a)
  if (a !== b && type && facts.get(b) === type && orders.has(type)) return type
}

// Reconstruct the alternatives independently of the automation. For an
// ordered pair x ≤ y the minimum selects x and the maximum selects y.
function alternative(xs: Part[]) {
  const conjunction = pair(xs, "∧")
  if (!conjunction) return
  const eq = comparison(conjunction[0])
  const cmp = comparison(conjunction[1])
  if (eq?.op !== "=" || !cmp || !["≤", "≥", "<", ">"].includes(cmp.op)) return
  const [op, a, b, ...extra] = ungroup(eq.left)
  if ((op !== "min" && op !== "max") || !name(a) || !name(b) || extra.length) return
  const [lo, hi] = ["≥", ">"].includes(cmp.op) ? [cmp.right, cmp.left] : [cmp.left, cmp.right]
  const first = same(lo, [a]) && same(hi, [b])
  if (!first && !(same(lo, [b]) && same(hi, [a]))) return
  const [x, y] = first ? [a, b] : [b, a]
  const selected = op === "min" ? x : y
  if (!same(eq.right, [selected])) return
  const strict = cmp.op === "<" || cmp.op === ">"
  return { op, a, b, x, y, strict, selected } as const
}

function alternatives(target: string) {
  const arms = pair(parts(target), "∨")
  if (!arms) return
  const [p, q] = arms.map(alternative)
  if (
    !p ||
    !q ||
    p.op !== q.op ||
    p.a !== q.a ||
    p.b !== q.b ||
    p.x !== q.y ||
    p.strict === q.strict
  )
    return
  return p.strict ? [q, p] : [p, q]
}

function selection(ctx: Context, target: string, conclusion: string) {
  const cases = alternatives(target)
  const stated = alternatives(conclusion)
  if (!cases || !stated) return
  const [{ op, a, b, x, y, selected }, other] = cases
  const [source] = stated
  if (op !== source.op || a !== source.a || b !== source.b || x !== source.x || !domain(ctx, x, y))
    return
  const weak = render([x, "≤", y])
  const strict = render([y, "<", x])
  const term = extreme(op, render([a]), render([b]))
  const value = `${term} = ${render([selected])}`
  const second = `${term} = ${render([other.selected])}`
  return [
    paragraph`In a linear order, either ${weak} or ${strict}.`,
    op === "min"
      ? paragraph`If ${weak}, then ${value} by the definition of the minimum.`
      : paragraph`If ${weak}, then ${value} by the definition of the maximum.`,
    paragraph`Otherwise ${strict}, hence ${render([y, "≤", x])} and ${second}.`,
  ]
}

function reference(t: Trace, symbol: string) {
  if (t.before.facts.has(symbol)) return false
  return t.provenance?.references?.some((r) => r.text === symbol && r.name === symbol)
}

type Mapping = Law & {
  input: Extremum
  output: Extremum
}

function mapping(
  ctx: Context,
  target: string,
  conclusion: string,
  a: string,
  b: string,
): Mapping | undefined {
  const { facts, orders, laws } = ctx
  const source = domain(ctx, a, b)
  if (!source) return
  const eq = comparison(target)
  const stated = comparison(conclusion)
  if (
    eq?.op !== "=" ||
    stated?.op !== "=" ||
    !same(eq.left, stated.left) ||
    !same(eq.right, stated.right)
  )
    return
  for (const { law, f, set, anti } of laws) {
    if (!name(law) || !name(f) || (set && (!name(set) || facts.get(set) !== `Set ${source}`)))
      continue
    const [from, arrow, to, ...rest] = parts(facts.get(f) ?? "")
    if (from !== source || arrow !== "→" || !name(to) || !orders.has(to) || rest.length) continue
    for (const input of ["min", "max"] as const) {
      const output = anti ? (input === "min" ? "max" : "min") : input
      const left = `${f} (${input} ${a} ${b})`
      const right = `${output} (${f} ${a}) (${f} ${b})`
      if (
        (same(eq.left, parts(left)) && same(eq.right, parts(right))) ||
        (same(eq.left, parts(right)) && same(eq.right, parts(left)))
      ) {
        return { law, f, set, anti, input, output }
      }
    }
  }
}

type Branch = { x: string; y: string; h: string; selected: string }

// Check the actual arguments of each use of the order hypothesis. In a shared
// simplification the two partial applications must cover opposite directions.
function simplified(
  t: Trace,
  text: string,
  m: Mapping,
  branches: Branch[],
  a: string,
  facts: Facts,
) {
  const [simp, ...args] = parts(text)
  const only = args[0] === "only"
  if (only) args.shift()
  const [list] = args
  if (simp !== "simp" || args.length !== 1 || typeof list !== "object" || list.open !== "[")
    return false
  const items: Part[][] = [[]]
  for (const token of list.args) {
    if (token === ",") items.push([])
    else items[items.length - 1].push(token)
  }
  const h = branches[0].h
  if (/^(min|max)_eq_(left|right)$/.test(h)) return false
  const required = new Set([h])
  const applications = new Set(branches.map((c) => c.x))
  for (const { selected } of branches) {
    const side = selected === a ? "left" : "right"
    if (only) for (const op of [m.input, m.output]) required.add(`${op}_eq_${side}`)
  }
  for (const item of items) {
    const [head, ...actual] = ungroup(item)
    if (!name(head)) return false
    if (head !== m.law) {
      if (actual.length || !required.delete(head) || (head !== h && !reference(t, head)))
        return false
      continue
    }
    if (actual.at(-1) === h) {
      if (m.set && branches.length > 1) return false
      actual.pop()
    } else if (!m.set) return false
    if (!m.set) {
      if (actual.length || !applications.size) return false
      applications.clear()
      continue
    }
    const [hx, hy] = actual
    if (actual.length !== 2 || !name(hx) || !name(hy)) return false
    const branch = branches.find(
      ({ x, y }) => facts.get(hx) === `${x} ∈ ${m.set}` && facts.get(hy) === `${y} ∈ ${m.set}`,
    )
    if (!branch || !applications.delete(branch.x)) return false
  }
  return !required.size && !applications.size
}

function mapCases(trace: Trace[], conclusion: string, ctx: Context): Block[] | undefined {
  const [split] = trace
  const [start, shared, ...extra] = split.step.text.split("<;>")
  const splitCase = start
    .trim()
    .match(/^rcases\s+le_total\s+(\S+)\s+(\S+)\s+with\s+(\S+)\s*\|\s*(\S+)$/)
  if (!splitCase || extra.length || !reference(split, "le_total")) return
  const [, a, b, h, k] = splitCase
  if (![a, b, h, k].every(name)) return
  const m = mapping(ctx, split.before.target, conclusion, a, b)
  if (!m) return
  const branches = [
    { x: a, y: b, h },
    { x: b, y: a, h: k },
  ].map((c) => ({ ...c, selected: m.input === "min" ? c.x : c.y }))
  const goals = shared ? split.provenance?.branches : split.after
  if (goals?.length !== 2) return
  for (const [i, { x, y, h }] of branches.entries()) {
    const facts = new Map(split.before.facts)
    if (facts.has(h)) return
    facts.set(h, `${x} ≤ ${y}`)
    if (!sameGoal(goals[i], { facts, target: split.before.target, branch: i ? "inr" : "inl" }))
      return
  }
  if (shared) {
    if (
      trace.length !== 1 ||
      h !== k ||
      split.after.length ||
      !simplified(split, shared, m, branches, a, ctx.facts)
    )
      return
  } else {
    if (trace.length !== 3) return
    for (const [i, branch] of branches.entries()) {
      const t = trace[i + 1]
      if (
        !sameGoal(goals[i], t.before) ||
        t.after.length ||
        !simplified(t, t.step.text, m, [branch], a, ctx.facts)
      )
        return
    }
  }
  const { set, anti } = m
  const f = render([m.f])
  const image = (x: string) => `${f}(${render([x])})`
  const input = extreme(m.input, render([a]), render([b]))
  const output = extreme(m.output, image(a), image(b))
  const blocks: Block[] = [
    paragraph`By totality, either ${render([a, "≤", b])} or ${render([b, "≤", a])}.`,
  ]
  if (set) {
    const first = render([a, "∈", set])
    const second = render([b, "∈", set])
    blocks.push(
      anti
        ? paragraph`Since ${first} and ${second}, we can use the order reversal of ${f} on ${render([set])}.`
        : paragraph`Since ${first} and ${second}, we can use the monotonicity of ${f} on ${render([set])}.`,
    )
  }
  for (const { x, y, selected } of branches) {
    const cmp = render([x, "≤", y])
    const value = `${input} = ${render([selected])}`
    const [lo, hi] = anti ? [y, x] : [x, y]
    const bound = `${image(lo)} \\le ${image(hi)}`
    blocks.push(
      anti
        ? paragraph`If ${cmp}, then ${value}. Order reversal gives ${bound}. Thus`
        : paragraph`If ${cmp}, then ${value}. By monotonicity, ${bound}. Thus`,
      { display: `${f}(${input}) = ${image(selected)} = ${output}` },
    )
  }
  return blocks
}

export function orderCases(trace: Trace[], d: Declaration): Block[] | undefined {
  const first = trace[0]
  if (
    !first ||
    !d.conclusion ||
    !/^(grind$|rcases\s+le_total\s)/.test(first.step.text) ||
    first.before.branch ||
    trace.length !== d.steps.length
  )
    return
  if (
    trace.some(
      ({ step, provenance }, i) =>
        provenance?.kind !== "tactic" ||
        provenance.target !== "goal" ||
        step.text !== d.steps[i].text ||
        step.start.line !== d.steps[i].start.line ||
        step.start.character !== d.steps[i].start.character,
    )
  )
    return
  const symbols = [
    "min",
    "max",
    "LinearOrder",
    "Monotone",
    "Antitone",
    "MonotoneOn",
    "AntitoneOn",
    "Set",
  ]
  if (
    symbols.some((s) => first.before.facts.has(s) || resolveName(d, s) || ambiguousName(d, s)) ||
    d.context.some((s) => /\b(?:notation|infix[lr]?|prefix|postfix|renaming)\b/.test(s))
  )
    return
  try {
    const ctx = corroborated(d, first.before.facts)
    if (!ctx) return
    if (first.step.text === "grind") {
      if (trace.length !== 1 || first.after.length) return
      return selection(ctx, first.before.target, d.conclusion)
    }
    return mapCases(trace, d.conclusion, ctx)
  } catch {
    return
  }
}

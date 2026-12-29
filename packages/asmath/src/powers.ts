import { type Binding, builtin, declaration, fresh, refers } from "./declarations.ts"
import { goal, matchesProof, samePosition } from "./evidence.ts"
import { same, sameGoal } from "./inference.ts"
import type { LeanClient } from "./lean.ts"
import { parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName, type Step } from "./source.ts"
import type { Goal, Trace } from "./trace.ts"

type Client = Pick<LeanClient, "goals" | "termGoal"> & Partial<Pick<LeanClient, "hoverInfo">>
type Facts = [string, string][]
const classes = ["Semiring", "LinearOrder", "IsStrictOrderedRing", "ExistsAddOfLE"]
const id = /^[\p{L}][\p{L}\p{N}_']*$/u
const eq = (x: string, y: string) => same(parts(x), parts(y))
const bound = (a: string, b: string, n: string, power = n) =>
  `(${a} + ${b}) ^ ${power} ≤ 2 ^ (${n} - 1) * (${a} ^ ${power} + ${b} ^ ${power})`

function application(b: Binding, head: string, arg: Binding) {
  const t = b.type
  return (
    t?.kind === "apply" && builtin(t.head, head) && t.args.length === 1 && refers(t.args[0], arg)
  )
}
function nonneg(fact: Binding, base: Binding) {
  const t = fact.type
  return (
    fact.explicit &&
    t?.kind === "binary" &&
    t.op === "≤" &&
    builtin(t.left, "0") &&
    refers(t.right, base)
  )
}

// There must be one carrier, with exactly the indicated structure. In particular
// the order and the powers must not come from independent local instances.
function inputs(d: Declaration, form: "recursive" | "even" | "square") {
  if (
    !/^(lemma|theorem)$/.test(d.kind) ||
    !d.conclusion ||
    /\b(sorry|admit)\b/.test(d.body) ||
    d.context.some((s) => /\b(notation|infix[lr]?|prefix|postfix|renaming)\b/.test(s))
  )
    return
  const stmt = declaration(d)
  if (stmt?.content.kind !== "claim") return
  const { bindings } = stmt
  const named = bindings.filter((b) => !b.instance)
  const [r, x, y, h, j] = named
  if (
    named.length !== (form === "square" ? 3 : 5) ||
    bindings.length !== named.length + classes.length ||
    named.some((v) => !id.test(v.name)) ||
    new Set(named.map((v) => v.name)).size !== named.length
  )
    return
  if (!x.type || !y.type || !refers(x.type, r) || !refers(y.type, r)) return
  if (!builtin(r.type, "Type") && !(r.type?.kind === "raw" && same(r.type.tokens, ["Type", "*"])))
    return
  for (const c of classes) if (!bindings.some((b) => b.instance && application(b, c, r))) return
  const [a, b] = [x.name, y.name]
  const c = stmt.content.conclusion
  const n = c.kind === "binder" ? c.variable.name : h?.name
  if (form === "square")
    return eq(d.conclusion, `(${a} + ${b}) ^ 2 ≤ 2 * (${a} ^ 2 + ${b} ^ 2)`)
      ? { a, b, r: r.name, n: "2", hx: "", hy: "" }
      : undefined
  if (!id.test(n) || [a, b, r.name, j.name].includes(n)) return
  if (form === "recursive") {
    if (
      c.kind !== "binder" ||
      c.op !== "∀" ||
      n === h.name ||
      c.variable.restricted ||
      (c.variable.type && !builtin(c.variable.type, "ℕ")) ||
      !same(parts(d.conclusion).slice(3), parts(bound(a, b, n)))
    )
      return
    if (!nonneg(h, x) || !nonneg(j, y)) return
  } else if (
    !builtin(h.type, "ℕ") ||
    !application(j, "Even", h) ||
    !eq(d.conclusion, bound(a, b, n))
  )
    return
  return { a, b, n, r: r.name, hx: h.name, hy: j.name }
}

type Inputs = NonNullable<ReturnType<typeof inputs>>
function valid(g: Goal, { a, b, r }: Inputs, locals: Facts) {
  const f = g.facts
  return (
    f.size === 3 + classes.length + locals.length &&
    /^Type(?: \S+)?$/.test(f.get(r) ?? "") &&
    f.get(a) === r &&
    f.get(b) === r &&
    classes.every((c) => [...f.values()].includes(`${c} ${r}`)) &&
    locals.every(([k, v]) => f.get(k) === v)
  )
}

function at(step: Step, i: number) {
  const lines = step.text.slice(0, i).split("\n")
  return {
    line: step.start.line + lines.length - 1,
    character: lines[lines.length - 1].length + (lines.length === 1 ? step.start.character : 0),
  }
}
function slice(step: Step, i: number, j = step.text.length): Step {
  return { text: step.text.slice(i, j), start: at(step, i), end: at(step, j) }
}
function groups(s: Step, re: RegExp) {
  const captures = s.text.match(re)?.indices?.slice(1)
  if (captures?.every((range) => range !== undefined))
    return captures.map(([i, j]) => slice(s, i, j))
}

// Only four linked rows, each with its own justification. Do not split on
// named arguments within applications or on hypotheses in nested tactics.
function rows(calc: Step, links: string[]) {
  const starts = [...calc.text.matchAll(/^[ \t]*_\s*([≤=])\s*([^:\n]+?)\s*:=\s*/gm)]
  if (starts.length !== 4 || calc.text.slice(0, starts[0].index).trim() !== "calc") return
  const result: Step[] = []
  for (const [i, m] of starts.entries()) {
    const rhs = links[i].split(` ${m[1]} `)[1]
    if (!rhs || (i === 3 ? m[2] !== "_" : !eq(m[2], rhs))) return
    const end = calc.text.slice(0, starts[i + 1]?.index).trimEnd().length
    result.push(slice(calc, m.index + m[0].length, end))
  }
  return result
}
type Probe = {
  step: Step
  target: string
  locals: Facts
  branch?: string
  term?: boolean
  self?: string
}
type Plan = {
  v: Inputs
  steps: Step[]
  targets: string[]
  locals: Facts[]
  rewrites: string[]
  links: string[]
  probes: Probe[]
  blocks: Block[]
}
function paragraph(strings: TemplateStringsArray, ...expressions: string[]): Block {
  return {
    paragraph: strings.flatMap((s, i) =>
      i < expressions.length ? [s, { math: render(parts(expressions[i])) }] : [s],
    ),
  }
}
const display = (s: string): Block => ({ display: render(parts(s)) })

// Imported proof rules must not resolve to a replacement in this file.
// The only other supported sources are the two corroborated bounds below.
function shadowed(d: Declaration, allowed: string[] = []) {
  const names = new Set(d.body.match(/[\p{L}][\p{L}\p{N}_'.]*/gu))
  for (const name of names) {
    if (!allowed.includes(name) && (ambiguousName(d, name) || resolveName(d, name))) return true
  }
  return false
}

function recursive(d: Declaration): Plan | undefined {
  if (
    !d.bodyStart ||
    !d.end ||
    d.steps.length ||
    !d.body.startsWith("|") ||
    !id.test(d.name) ||
    resolveName(d, d.name) ||
    ambiguousName(d, d.name)
  )
    return
  const v = inputs(d, "recursive")
  if (!v) return
  const { a, b, n, hx, hy } = v
  const body = { text: d.body, start: d.bodyStart, end: d.end }
  if (!samePosition(at(body, d.body.length), d.end)) return
  const pattern = groups(
    body,
    /^\|\s*0\s*=>\s*(by\s+simp)\s*\|\s*1\s*=>\s*(by\s+simp)\s*\|\s*(\S+)\s*\+\s*2\s*=>\s*(by\s+rw\s*\[\s*pow_succ\s*\]\s+(calc\s+.*))$/ds,
  )
  if (!pattern) return
  const [zero, one, index, step, calc] = pattern
  const k = index.text
  if (!id.test(k) || [k, d.name].some((s) => [a, b, v.r, hx, hy].includes(s)) || k === d.name)
    return
  const p = `(${k} + 1)`
  const q = `(${k} + 2)`
  const sum = `(${a} + ${b})`
  const factor = `2 ^ ${k}`
  const lower = `${sum} ^ ${p}`
  const upper = `${factor} * (${a} ^ ${p} + ${b} ^ ${p})`
  const pure = `${a} ^ ${q} + ${b} ^ ${q}`
  const mixed = `${a} ^ ${p} * ${b} + ${b} ^ ${p} * ${a}`
  const paired = `${a} ^ ${p} * ${a} + ${b} ^ ${p} * ${b}`
  const expand = `${factor} * (${pure} + (${mixed}))`
  const pair = `${factor} * (${pure} + (${paired}))`
  const rhs = `2 ^ (${k} + 2 - 1) * (${pure})`
  const links = [
    `${lower} * ${sum} ≤ ${upper} * ${sum}`,
    `${upper} * ${sum} = ${expand}`,
    `${expand} ≤ ${pair}`,
    `${pair} = ${rhs}`,
  ]
  const proof = rows(calc, links)
  if (
    !proof ||
    !/^by\s+rw\s*\[[^;\]]+\]$/.test(proof[1].text) ||
    !/^by\s+simp only\s*\[[^;\]]+\];\s*rfl$/.test(proof[3].text)
  )
    return
  const first = groups(
    proof[0],
    /^mul_le_mul_of_nonneg_right\s+\((\S+\s+\S+\s+\S+\s+\([^()]+\))\)\s*<\|\s*(add_nonneg\s+\S+\s+\S+)$/d,
  )
  const cases = groups(
    proof[2],
    /^by\s+gcongr[^\n]+\s+·\s*exact\s+(pow_nonneg\s+zero_le_two\s+_)\s+obtain\s+(\S+)\s*\|\s*(\S+)\s*:=\s*(le_total\s+\S+\s+\S+)\s+·\s*(exact\s+mul_add_mul_le_mul_add_mul\s+\((by\s+gcongr)\)\s+\S+)\s+·\s*(exact\s+mul_add_mul_le_mul_add_mul'\s+\((by\s+gcongr)\)\s+\S+)$/d,
  )
  if (
    !first ||
    !cases ||
    shadowed(d) ||
    !eq(first[0].text, `${d.name} ${hx} ${hy} ${p}`) ||
    !eq(first[1].text, `add_nonneg ${hx} ${hy}`)
  )
    return
  const [pos, l, r, total, left, le, right, ge] = cases
  if (
    !eq(total.text, `le_total ${a} ${b}`) ||
    !id.test(l.text) ||
    !id.test(r.text) ||
    l.text === r.text ||
    !left.text.endsWith(` ${l.text}`) ||
    !right.text.endsWith(` ${r.text}`)
  )
    return
  const base: Facts = [
    [hx, `0 ≤ ${a}`],
    [hy, `0 ≤ ${b}`],
  ]
  const locals: Facts = [...base, [k, "ℕ"]]
  const self = `0 ≤ ${a} → 0 ≤ ${b} → ∀ (${n} : ℕ), ${bound(a, b, n)}`
  const probes: Probe[] = [
    { step: calc, target: `${lower} * ${sum} ≤ ${rhs}`, locals },
    { step: proof[0], target: links[0], locals, term: true },
    { step: first[0], target: `${lower} ≤ ${upper}`, locals, term: true, self },
    { step: first[1], target: `0 ≤ ${a} + ${b}`, locals, term: true },
    { step: pos, target: `0 ≤ ${factor}`, locals, term: true },
    { step: total, target: `${a} ≤ ${b} ∨ ${b} ≤ ${a}`, locals, term: true },
  ]
  for (const [step, power, fact, x, y, branch] of [
    [left, le, l, a, b, "h₂.inl"],
    [right, ge, r, b, a, "h₂.inr"],
  ] as const) {
    const context: Facts = [...locals, [fact.text, `${x} ≤ ${y}`]]
    probes.push(
      { step, target: `${mixed} ≤ ${paired}`, locals: context, branch },
      {
        step: slice(step, step.text.match(/^exact\s+/)?.[0].length ?? 0),
        target: `${mixed} ≤ ${paired}`,
        locals: context,
        term: true,
      },
      { step: power, target: `${x} ^ ${p} ≤ ${y} ^ ${p}`, locals: context },
    )
  }
  return {
    v,
    steps: [zero, one, step],
    targets: [bound(a, b, "0"), bound(a, b, "1"), `${sum} ^ ${q} ≤ ${rhs}`],
    locals: [base, base, locals],
    rewrites: [probes[0].target],
    links,
    probes,
    blocks: [
      paragraph`Use induction on the exponent. At zero, ${"0 - 1 = 0"} in the natural numbers. We need only ${"1 ≤ 1 + 1"}, since ${"0 ≤ 1"}. At one, both sides equal ${`${a} + ${b}`}.`,
      paragraph`For the step to ${`${k} + 2`}, assume the bound at ${`${k} + 1`}. Since ${`0 ≤ ${a} + ${b}`}, multiplying on the right gives`,
      display(links[0]),
      paragraph`Expand the product on the right, keeping ${factor} on the left. The pure terms sum to ${pure}. The mixed terms satisfy`,
      display(`${mixed} ≤ ${paired}`),
      paragraph`Indeed, if ${`${a} ≤ ${b}`}, then ${`${a} ^ ${p} ≤ ${b} ^ ${p}`} because both bases are nonnegative. If ${`${b} ≤ ${a}`}, both comparisons reverse. In either case the two-term rearrangement inequality pairs the larger power with the larger base.`,
      paragraph`Since ${`0 ≤ ${factor}`}, this replacement preserves the bound. The paired sum is another copy of ${pure}, so the coefficient becomes ${`${factor} * 2 = 2 ^ ${p}`}.`,
    ],
  }
}

function even(d: Declaration): Plan | undefined {
  if (
    d.steps.length !== 3 ||
    !d.steps[2].text.startsWith("calc") ||
    !d.steps[0].text.startsWith("obtain")
  )
    return
  const v = inputs(d, "even")
  if (!v) return
  const { a, b, n, r, hy } = v
  const [obtain, rw, calc] = d.steps
  const match = obtain.text.match(/^obtain\s+⟨([^,]+),\s*rfl⟩\s*:=\s*(\S+)$/)
  if (!match || match[2] !== hy || !eq(rw.text, "rw [← two_mul, pow_mul]")) return
  const k = match[1]
  if (!id.test(k) || [a, b, r, hy].includes(k)) return
  const sum = `(${a} + ${b}) ^ 2`
  const squares = `(${a} ^ 2 + ${b} ^ 2)`
  const factor = `2 ^ ${k}`
  const first = `(${sum}) ^ ${k}`
  const upper = `(2 * ${squares}) ^ ${k}`
  const expand = `${factor} * ${squares} ^ ${k}`
  const inner = `2 ^ (${k} - 1) * ((${a} ^ 2) ^ ${k} + (${b} ^ 2) ^ ${k})`
  const paired = `${factor} * (${inner})`
  const last = (z: string) => `2 ^ (2 * ${z} - 1) * (${a} ^ (2 * ${z}) + ${b} ^ (2 * ${z}))`
  const links = [
    `${first} ≤ ${upper}`,
    `${upper} = ${expand}`,
    `${expand} ≤ ${paired}`,
    `${paired} = ${last(k)}`,
  ]
  const proof = rows(calc, links)
  if (!proof) return
  const square = groups(proof[0], /^pow_le_pow_left₀\s+\((sq_nonneg\s+_)\)\s+(\S+)\s+_$/d)
  const commute = groups(proof[1], /^by\s+rw\s*\[Commute.mul_pow\];\s*(simp\s*\[[^\]]+\])$/d)
  const general = groups(
    proof[2],
    /^mul_le_mul_of_nonneg_left\s+\((\S+\s+\((sq_nonneg\s+_)\)\s+\((sq_nonneg\s+_)\)\s+_)\)\s*<\|\s*(pow_nonneg\s+\(zero_le_two\s+\(α\s*:=\s*\S+\)\)\s+_)$/d,
  )
  const cases = groups(
    proof[3],
    /^by\s+simp only\s*\[[^\]]+\]\s+(cases\s+\S+)\s+·\s*(rfl)\s+·\s*(simp\s*\[Nat.two_mul\])$/d,
  )
  if (
    !square ||
    !commute ||
    !general ||
    !cases ||
    !eq(cases[0].text, `cases ${k}`) ||
    shadowed(d, [reference(square[1]).name, reference(general[0]).name]) ||
    general[3].text.match(/:=\s*(\S+?)\)/)?.[1] !== r
  )
    return
  for (const [step, form] of [
    [square[1], "square"],
    [general[0], "recursive"],
  ] as const) {
    const source = resolveName(d, reference(step).name)
    if (!source || !inputs(source, form)) return
  }
  const locals: Facts = [[k, "ℕ"]]
  const term = (step: Step, target: string): Probe => ({ step, target, term: true, locals })
  const probes = [
    term(proof[0], links[0]),
    term(proof[2], links[2]),
    term(square[0], `0 ≤ ${sum}`),
    term(square[1], `${sum} ≤ 2 * ${squares}`),
    term(general[0], `${squares} ^ ${k} ≤ ${inner}`),
    term(general[1], `0 ≤ ${a} ^ 2`),
    term(general[2], `0 ≤ ${b} ^ 2`),
    term(general[3], `0 ≤ ${factor}`),
  ]
  const combined = (z: string, base = z) =>
    `2 ^ (${base} + (${base} - 1)) * (${a} ^ (2 * ${z}) + ${b} ^ (2 * ${z})) = ${last(z)}`
  probes.push(
    { step: commute[0], target: `Commute 2 ${squares}`, locals, branch: "h" },
    { step: cases[0], target: combined(k), locals },
    { step: cases[1], target: combined("0"), locals: [], branch: "zero" },
    {
      step: cases[2],
      target: combined("(n✝ + 1)", "n✝ + 1"),
      locals: [["n✝", "ℕ"]],
      branch: "succ",
    },
  )
  // The witness may reuse the exponent's spelling after substitution. Give
  // it a fresh name in the article so the two powers remain distinct.
  const m = fresh("k", new Set([a, b, n, r]))
  const power = `2 ^ ${m}`
  return {
    v,
    steps: d.steps,
    targets: [bound(a, b, n), bound(a, b, `${k} + ${k}`, `(${k} + ${k})`), `${first} ≤ ${last(k)}`],
    locals: [
      [
        [n, "ℕ"],
        [hy, `Even ${n}`],
      ],
      locals,
      locals,
    ],
    rewrites: [bound(a, b, `2 * ${k}`, `(2 * ${k})`), `${first} ≤ ${last(k)}`],
    links,
    probes,
    blocks: [
      paragraph`Write ${`${n} = 2 * ${m}`} with ${`${m} ∈ ℕ`}. Expand the square without commuting the factors:`,
      display(`${sum} = ${squares} + (${a} * ${b} + ${b} * ${a})`),
      paragraph`Whether ${`${a} ≤ ${b}`} or ${`${b} ≤ ${a}`}, the rearrangement inequality bounds the mixed products without any sign assumptions:`,
      display(`${a} * ${b} + ${b} * ${a} ≤ ${a} * ${a} + ${b} * ${b}`),
      paragraph`Adding ${squares} to both sides and using nonnegativity of squares gives the square bound`,
      display(`0 ≤ ${sum} ≤ 2 * ${squares}`),
      paragraph`Raising nonnegative elements to the power ${m} preserves order. Multiplication by ${"2"} on either side doubles an element, so ${"2"} commutes with ${squares}. Thus`,
      display(
        `(${a} + ${b}) ^ (2 * ${m}) ≤ (2 * ${squares}) ^ ${m} = ${power} * ${squares} ^ ${m}`,
      ),
      paragraph`Apply the bound for nonnegative summands to the squares ${`${a} ^ 2`} and ${`${b} ^ 2`}:`,
      display(`${squares} ^ ${m} ≤ 2 ^ (${m} - 1) * ((${a} ^ 2) ^ ${m} + (${b} ^ 2) ^ ${m})`),
      paragraph`Multiply on the left by the nonnegative factor ${power}. The powers of the squares have exponent ${`2 * ${m}`} on the original bases. The exponents of ${"2"} add to ${`${m} + (${m} - 1)`}. For ${`${m} = 0`} this and ${`2 * ${m} - 1`} are both zero by natural subtraction; for ${`0 < ${m}`} they agree by ordinary addition.`,
    ],
  }
}

type Span = Pick<Step, "start" | "end">
function sameRange(a: Span, b: Span) {
  return samePosition(a.start, b.start) && samePosition(a.end, b.end)
}
async function checked(step: Step, client: Client, version: number, term = false, closed = false) {
  if (term) {
    const result = await client.termGoal(step.start, version)
    if (result && sameRange(result.range, step)) return goal(result.goal)
    return
  }
  const raw = await client.goals(step.start, version)
  if (raw?.length !== 1 || (closed && (await client.goals(step.end, version))?.length !== 0)) return
  return goal(raw[0])
}

function reference(step: Step) {
  const text = step.text.split(/\s/)[0]
  return { name: text, text, start: step.start, end: at(step, text.length) }
}

type Proof = NonNullable<Trace["provenance"]>
// Each application needs both the exact type of this use and a resolution
// of its head. A recursive hypothesis hovers as a local function, not a
// polymorphic global declaration. Never accept one in place of the other.
async function augment(plan: Plan, client: Client, version: number): Promise<Proof | undefined> {
  const branches: Goal[] = []
  const references: NonNullable<Proof["references"]> = []
  const premises: string[] = []
  for (const { step, target, term, locals, branch, self } of plan.probes) {
    const g = await checked(step, client, version, term, !!branch)
    if (!g || g.branch !== (branch ?? "") || !valid(g, plan.v, locals) || !eq(g.target, target))
      return
    if (!term) {
      branches.push(g)
      continue
    }
    const ref = reference(step)
    if (g.facts.has(ref.text)) return
    const hover = await client.hoverInfo?.(step.start, version)
    if (!hover?.range || !sameRange(hover.range, ref)) return
    const signature = hover.contents.value.match(/^```lean\s+([\s\S]+?)\r?\n```/)?.[1]
    if (
      !signature ||
      (self ? !eq(signature, `${ref.text} : ${self}`) : !signature.startsWith(`${ref.text}.{`))
    )
      return
    references.push(ref)
    premises.push(g.target)
  }
  return { kind: "tactic", target: "goal", branches, references, premises }
}

function confirms(plan: Plan, trace: Trace[], equations: boolean) {
  for (const [i, t] of trace.entries()) {
    const s = plan.steps[i]
    if (
      t.provenance?.kind !== "tactic" ||
      t.provenance.target !== "goal" ||
      t.step.text !== s.text ||
      !sameRange(t.step, s) ||
      t.before.branch ||
      !valid(t.before, plan.v, plan.locals[i]) ||
      !eq(t.before.target, plan.targets[i])
    )
      return false
    if (equations || i === 2) {
      if (t.after.length) return false
    } else if (t.after.length !== 1 || !sameGoal(t.after[0], trace[i + 1].before)) return false
  }
  const { terms, provenance } = trace[2]
  const rewrites = trace[equations ? 2 : 1].rewrites
  if (
    terms.length !== 4 ||
    !terms.every((x, i) => eq(x, plan.links[i])) ||
    rewrites.length !== plan.rewrites.length ||
    !rewrites.every((x, i) => eq(x, plan.rewrites[i]))
  )
    return false
  const { branches = [], premises = [], references = [] } = provenance ?? {}
  let i = 0
  let j = 0
  for (const probe of plan.probes) {
    if (probe.term) {
      const ref = references[i]
      const expected = reference(probe.step)
      if (
        !ref ||
        ref.text !== expected.text ||
        ref.name !== expected.name ||
        !sameRange(ref, expected) ||
        !eq(premises[i++], probe.target)
      )
        return false
    } else {
      const g = branches[j++]
      if (
        !g ||
        !valid(g, plan.v, probe.locals) ||
        g.branch !== (probe.branch ?? "") ||
        !eq(g.target, probe.target)
      )
        return false
    }
  }
  return i === references.length && i === premises.length && j === branches.length
}

export async function powerEquations(
  d: Declaration,
  client: Client,
  version: number,
): Promise<Trace[] | undefined> {
  try {
    const plan = recursive(d)
    if (!plan) return
    const trace: Trace[] = []
    for (const [i, step] of plan.steps.entries()) {
      // The final calculation row ends at the end of the successor branch.
      const before = await checked(step, client, version, false, i < 2)
      if (!before || !valid(before, plan.v, plan.locals[i]) || !eq(before.target, plan.targets[i]))
        return
      trace.push({
        step,
        before,
        after: [],
        terms: [],
        rewrites: [],
        provenance: { kind: "tactic", target: "goal" },
      })
    }
    const proofs = rows(plan.probes[0].step, plan.links)
    if (!proofs || !samePosition(proofs[3].end, plan.steps[2].end)) return
    // The application starting the calculation is checked with its head below.
    for (const [i, proof] of proofs.entries()) {
      if (!i) continue
      const row = await checked(proof, client, version, false, true)
      if (!row || !valid(row, plan.v, plan.locals[2]) || !eq(row.target, plan.links[i])) return
      trace[2].terms.push(row.target)
    }
    const evidence = await augment(plan, client, version)
    if (!evidence?.branches || !evidence.premises) return
    trace[2].terms.unshift(evidence.premises[0])
    trace[2].provenance = evidence
    trace[2].rewrites = [evidence.branches[0].target]
    if (confirms(plan, trace, true)) return trace
  } catch {
    // An incomplete buffer or unavailable cursor cannot justify a branch.
  }
}

export async function powerCases(
  trace: Trace[],
  d: Declaration,
  client: Client,
  version: number,
): Promise<void> {
  if (trace.length !== 3 || !trace[2].provenance || !matchesProof(d, trace)) return
  try {
    const plan = even(d)
    if (!plan) return
    // Never retain evidence if a new snapshot lacks a required query.
    delete trace[2].provenance.branches
    const evidence = await augment(plan, client, version)
    if (evidence) Object.assign(trace[2].provenance, evidence)
  } catch {
    // Keep the ordinary trace intact if nested evidence is unavailable.
  }
}

export function powerArgument(trace: Trace[], d: Declaration): Block[] | undefined {
  if (trace.length !== 3) return
  try {
    const equations = d.body.startsWith("|")
    const plan = equations ? recursive(d) : even(d)
    if (plan && confirms(plan, trace, equations)) return plan.blocks
  } catch {
    // Unparsed or incomplete math is not a match.
  }
}

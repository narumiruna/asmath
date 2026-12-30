import { at, goal, samePosition as same } from "./evidence.ts"
import type { LeanClient, Position } from "./lean.ts"
import { powerCases, powerEquations } from "./powers.ts"
import type { Declaration, Step } from "./source.ts"

export type Goal = { branch: string; facts: Map<string, string>; target: string }
type Reference = { text: string; name: string; start: Position; end: Position }
export type Trace = {
  step: Step
  before: Goal
  after: Goal[]
  rewrites: string[]
  terms: string[]
  provenance?: {
    kind: "term" | "tactic"
    target: "declaration" | "term" | "goal"
    references?: Reference[]
    symbols?: Reference[]
    application?: Step & { type: string }
    branches?: Goal[]
    usingHover?: boolean
    premises?: string[]
    head?: { kind: "constant" | "local" | "unknown"; name: string }
  }
}

type Failure = (at: Position) => void
type Queries = Pick<LeanClient, "goals" | "termGoal"> & Partial<Pick<LeanClient, "hoverInfo">>

// Bound outstanding Lean requests without cutting a calculation short.
async function batches<T, R>(items: T[], query: (item: T) => Promise<R>) {
  const results: R[] = []
  for (let i = 0; i < items.length; i += 8) {
    results.push(...(await Promise.all(items.slice(i, i + 8).map(query))))
  }
  return results
}

// A comma in a rewrite list is a cursor position after one rewrite, even
// when the whole tactic closes the goal. Ignore commas in its arguments.
function rewrites(step: Step) {
  const positions: Position[] = []
  if (!/^rwa?\s*\[/.test(step.text)) return positions
  let depth = 0
  for (const t of step.text.matchAll(/[()[\]{}⟨⟩,]/g)) {
    if (depth === 1 && (t[0] === "," || t[0] === "]")) positions.push(at(step, t.index))
    if ("([{⟨".includes(t[0])) depth++
    if (")]}⟩".includes(t[0])) depth--
  }
  return positions
}

// Probe proof heads, including nested arguments and projections, not every
// identifier in a tactic. A qualified name and a receiver followed by a field
// look alike in source; Lean's exact hover range distinguishes them.
async function references(
  step: Step,
  before: Goal,
  client: Queries,
  version: number,
  direct: boolean,
  standalone = false,
) {
  const lists = /^(?:rw|rwa|linarith)\s|^simp\s+(?:only\s*)?\[/.test(step.text)
  const proofHeads = direct || /\b(?:exact|apply|refine|rcases|simpa)\b/.test(step.text)
  const orderCase = /^in[lr]$/.test(before.branch) && /^simp\s+only\s*\[/.test(step.text)
  if (!proofHeads && !orderCase && !(lists && standalone)) return []
  const heads = step.text.matchAll(
    /(?:\b(?:exact|apply|refine|rcases|using|from)\s+|(?:=>|[⟨([,])\s*(?:←\s*)?|\)\.|^)(?=([\p{L}_][\p{L}\p{N}_']*(?:\.[\p{L}_][\p{L}\p{N}_']*)*))/gu,
  )
  const refs = await batches([...heads], async (m) => {
    const token = m[1]
    const offset = m.index + m[0].length
    if (!proofHeads && !standalone && !/^(min|max)_eq_(left|right)$/.test(token)) return []
    if ((!direct && !offset) || /^(?:fun|by|_|exact|apply|refine|rcases)$/.test(token)) return []
    return resolveToken(step, token, offset, before, client, version)
  })
  return refs.flat()
}

async function resolveToken(
  step: Step,
  token: string,
  offset: number,
  before: Goal,
  client: Queries,
  version: number,
) {
  const result: Reference[] = []
  const stop = offset + token.length
  while (offset < stop) {
    const start = at(step, offset)
    const dot = step.text.indexOf(".", offset)
    const next = dot < 0 ? stop : Math.min(dot, stop)
    const part = step.text.slice(offset, next)
    if (!before.facts.has(part)) {
      const hover = await client.hoverInfo?.(start, version).catch(() => null)
      const range = hover?.range
      if (range && same(range.start, start) && range.end.line === start.line) {
        const end = offset + range.end.character - start.character
        // A local variable's hover is just "name : type", never a
        // declaration signature with universes or parameters.
        const name = hover.contents.value.match(/^```lean\s+([^\s{]+?)(?=\.\{|\s+[{[(])/u)?.[1]
        const text = step.text.slice(offset, end)
        if (
          name &&
          end >= next &&
          (end === stop || (end < stop && step.text[end] === ".")) &&
          (name === text || name.endsWith(`.${text}`))
        ) {
          result.push({ text, name, ...range })
          offset = end + 1
          continue
        }
      }
    }
    offset = next + 1
  }
  return result
}

async function symbols(d: Declaration, before: Goal, client: Queries, version: number) {
  const { conclusion: text, conclusionStart: start } = d
  if (!text || !start || !client.hoverInfo) return []
  const step = { text, start, end: start }
  const tokens = [
    ...text.matchAll(/[\p{L}_][\p{L}\p{N}_']*(?:\.[\p{L}_][\p{L}\p{N}_']*)*/gu),
  ].filter(([token]) => token.length > 1 && !before.facts.has(token) && token !== "fun")
  if (tokens.length > 48) return []
  const uses = await batches(tokens, (match) =>
    resolveToken(step, match[0], match.index, before, client, version),
  )
  // Unresolved occurrences must not borrow another use's binding.
  const unresolved = new Set(tokens.filter((_, i) => !uses[i].length).map(([token]) => token))
  return uses.flat().filter((ref) => !unresolved.has(ref.text))
}

function evidence(step: Step, before: Goal, refs: Reference[], direct = false) {
  const prefix = direct ? "" : step.text.match(/^(?:(?:exact|apply)\s+|simpa\b.*?\busing\s+)/s)?.[0]
  if (prefix === undefined) return
  const term = step.text.slice(prefix.length)
  // A head inside a parenthesized receiver need not prove the conclusion.
  if (term.startsWith("(") && term.includes(").")) return
  const match = term.match(/^[\s(]*([\p{L}_][\p{L}\p{N}_'.]*)/u)
  if (!match) return
  const name = match[1]
  if (before.facts.has(name)) return { kind: "local" as const, name }
  const pos = at(step, prefix.length + match[0].length - name.length)
  const resolved = refs.find((r) => same(pos, r.start) && r.text === name)
  return resolved
    ? { kind: "constant" as const, name: resolved.name }
    : { kind: "unknown" as const, name }
}

type Subterms = { terms: string[]; usingHover?: boolean }

async function usingTerm(
  step: Step,
  offset: number,
  client: Queries,
  version: number,
): Promise<Subterms> {
  const start = at(step, offset)
  const term = await client.termGoal(start, version)
  if (!term || !same(term.range.start, start)) return { terms: [] }
  if (same(term.range.end, step.end)) {
    const type = goal(term.goal).target
    return { terms: type && !type.includes("?m.") ? [type] : [] }
  }
  // For "receiver.field" the term goal may stop at the receiver. Lean
  // hovers the full application on the dot or, with arguments, the space
  // after the field. Never take the field's signature or the receiver type.
  for (const m of step.text.matchAll(/\.[\p{L}_][\p{L}\p{N}_']*/gu)) {
    if (m.index < offset || !same(at(step, m.index), term.range.end)) continue
    const end = m.index + m[0].length
    const cursor = /\s/.test(step.text[end] ?? "") ? end : m.index
    const hover = await client.hoverInfo?.(at(step, cursor), version).catch(() => null)
    if (!hover?.range || !same(hover.range.start, start) || !same(hover.range.end, step.end)) break
    const type = hover.contents.value
      .match(/^```lean\r?\n([\s\S]*?)\r?\n```(?:\r?\n|$)/)?.[1]
      .trim()
    if (type && !type.includes("?m.")) return { terms: [type], usingHover: true }
  }
  return { terms: [] }
}

// For the first supplied equality, keep its instantiated type. In particular,
// the type of the local receiver of a projection is not the equality it proves.
async function application(step: Step, client: Queries, version: number) {
  if (step.text.includes(",") && !(step.text.startsWith("rw") && step.text.includes("image")))
    return
  const list = step.text.match(
    /^(?:rw|linarith\s+only)\s*\[\s*(?:←\s*)?([\p{L}_][\p{L}\p{N}_'.]*(?:\s+[\p{L}_][\p{L}\p{N}_']*)*)\s*(?:,|\]$)/u,
  )
  if (!list) return
  const text = list[1]
  const offset = step.text.indexOf(text, step.text.indexOf("[") + 1)
  const end = at(step, offset + text.length)
  const { terms } = await usingTerm({ ...step, end }, offset, client, version)
  const [type] = terms
  if (type) return { text, type, start: at(step, offset), end }
}

async function subterms(
  step: Step,
  client: Queries,
  version: number,
  termProof = false,
): Promise<Subterms> {
  const calc = /^calc\b/.test(step.text)
  const using = step.text.match(/^simpa\b.*?\busing\s+/s)
  if (using) return usingTerm(step, using[0].length, client, version)
  if (!termProof && !calc && !/^(exact|apply|have|refine|obtain)\b/.test(step.text))
    return { terms: [] }
  // A named argument such as (α := R) inside a row is not a new equality.
  let depth = 0
  const matches = [...step.text.matchAll(calc ? /[()[\]{}⟨⟩]|:=\s*/g : /\(/g)].filter((m) => {
    if (!calc) return true
    if (m[0].startsWith(":=")) return depth === 0
    depth += "([{⟨".includes(m[0]) ? 1 : -1
    return false
  })
  const terms = await batches(matches, async (m) => {
    const offset = m.index + (calc ? m[0].length : 0)
    const pos = at(step, offset)
    const raw =
      calc && /^by\b/.test(step.text.slice(offset))
        ? (await client.goals(pos, version))?.[0]
        : (await client.termGoal(pos, version))?.goal
    return raw && goal(raw).target
  })
  // Missing a row or an argument must not shift later evidence into its slot.
  return { terms: terms.every((x): x is string => !!x && !x.includes("?m.")) ? terms : [] }
}

export async function traceProof(
  d: Declaration,
  client: Queries,
  version: number,
  fail?: Failure,
): Promise<Trace[]> {
  const trace: Trace[] = []
  const unavailable = (pos: Position) => {
    fail?.(pos)
    return []
  }
  if (!d.steps.length && d.bodyStart && d.body && !/^by\b/.test(d.body)) {
    if (d.body.startsWith("|"))
      return (await powerEquations(d, client, version)) ?? unavailable(d.bodyStart)
    const step = { start: d.bodyStart, end: d.bodyStart, text: d.body }
    step.end = at(step, d.body.length)
    const term = await client.termGoal(step.start, version)
    if (!term) return unavailable(step.start)
    const before = goal(term.goal)
    const provenance: NonNullable<Trace["provenance"]> = { kind: "term", target: "term" }
    // At the start of "(h).symm", Lean reports only the type of h.
    // Use the declared conclusion rather than mistaking h for the whole proof.
    if (term.range.end.line !== step.end.line || term.range.end.character !== step.end.character) {
      if (!d.conclusion) return unavailable(step.start)
      before.target = d.conclusion
      provenance.target = "declaration"
    }
    if (!before.target) return unavailable(step.start)
    const [{ terms }, refs] = await Promise.all([
      subterms(step, client, version, true),
      references(step, before, client, version, true),
    ])
    provenance.references = refs
    if (d.conclusion?.includes("⊆") || d.conclusion?.includes("Nonempty"))
      provenance.symbols = await symbols(d, before, client, version)
    provenance.head = evidence(step, before, refs, true)
    if (!/^calc\b/.test(d.body)) step.text = `exact ${d.body}`
    return [{ step, before, after: [], rewrites: [], terms, provenance }]
  }
  for (const step of d.steps) {
    const positions = rewrites(step)
    const split = /^rcases\b/.test(step.text) ? step.text.indexOf("<;>") : -1
    const [before, after, intermediate, { terms, usingHover }, branches] = await Promise.all([
      client.goals(step.start, version),
      client.goals(step.end, version),
      batches(positions, (p) => client.goals(p, version)),
      subterms(step, client, version),
      split < 0 ? undefined : client.goals(at(step, split), version),
    ])
    if (!before?.length || !after) return unavailable(step.start)
    const initial = goal(before[0])
    if (!initial.target) return unavailable(step.start)
    const subject = step.text.match(/\]\s+at\s+(\S+)$/)?.[1]
    const results = intermediate.map((gs) => {
      if (!gs?.length) return undefined
      const state = goal(gs[0])
      return subject ? state.facts.get(subject) : state.target
    })
    const standalone = d.steps.length === 1 && !after.length
    const [refs, names, applied] = await Promise.all([
      references(
        step,
        initial,
        client,
        version,
        false,
        standalone ||
          (d.steps.length === 2 &&
            ((!trace.length && /^rw\b/.test(step.text)) ||
              (!after.length && /^linarith\s+only\b/.test(step.text)))),
      ),
      !trace.length && d.steps.length <= 2 && /^(?:simp|simpa|rw)\b/.test(step.text)
        ? symbols(d, initial, client, version)
        : undefined,
      d.steps.length <= 2 && (!after.length || (!trace.length && step.text.includes("image")))
        ? application(step, client, version)
        : undefined,
    ])
    const premises =
      usingHover && refs.some((ref) => ref.name === "Filter.Tendsto.mul_const")
        ? (
            await batches([...step.text.matchAll(/\(/g)], async (match) => {
              const term = await client.termGoal(at(step, match.index), version)
              return term ? goal(term.goal).target : ""
            })
          ).filter((target) => target && !target.includes("?m."))
        : undefined
    trace.push({
      step,
      before: initial,
      after: after.map(goal),
      provenance: {
        kind: "tactic",
        target: "goal",
        head: evidence(step, initial, refs),
        references: refs,
        symbols: names,
        application: applied,
        usingHover,
        premises,
        branches: branches?.map(goal),
      },
      terms,
      rewrites: results.every((s): s is string => !!s) ? results : [],
    })
  }
  if (!trace.length) return unavailable(d.bodyStart ?? d.position)
  if (trace.some((t) => /^calc\b/.test(t.step.text))) await powerCases(trace, d, client, version)
  return trace
}

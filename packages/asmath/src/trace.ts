import type { LeanClient, Position } from "./lean.ts"
import type { Declaration, Step } from "./source.ts"

export type Goal = { branch: string; facts: Map<string, string>; target: string }
export type Trace = {
  step: Step
  before: Goal
  after: Goal[]
  rewrites: string[]
  terms: string[]
  provenance?: {
    kind: "term" | "tactic"
    target: "declaration" | "term" | "goal"
    head?: { kind: "constant" | "local" | "unknown"; name: string }
  }
}

type Failure = (at: Position) => void

function goal(raw: string): Goal {
  const [context, target] = raw.split("⊢ ")
  const facts = new Map<string, string>()
  for (const line of context.replace(/\n +/g, " ").split("\n")) {
    const i = line.indexOf(" : ")
    if (i < 0) continue
    for (const name of line.slice(0, i).split(" ")) facts.set(name, line.slice(i + 3))
  }
  return { branch: context.match(/^case (\S+)/)?.[1] ?? "", facts, target: target?.trim() ?? "" }
}

function at(step: Step, offset: number): Position {
  const lines = step.text.slice(0, offset).split("\n")
  const line = step.start.line + lines.length - 1
  const character = lines.at(-1)!.length + (lines.length === 1 ? step.start.character : 0)
  return { line, character }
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

// A printed short name can denote a local hypothesis or a different namespace.
// Only ask Lean about heads for which the answer changes the mathematical reason.
async function evidence(
  step: Step,
  before: Goal,
  client: LeanClient,
  version: number,
  direct = false,
) {
  const prefix = direct ? "" : step.text.match(/^(?:(?:exact|apply)\s+|simpa\b.*?\busing\s+)/s)?.[0]
  if (prefix === undefined) return
  const term = step.text.slice(prefix.length)
  const match = term.match(/^[\s(]*([\p{L}_][\p{L}\p{N}_'.]*)/u)
  if (!match) return
  const name = match[1]
  if (before.facts.has(name)) return { kind: "local" as const, name }
  if (
    !/^(?:(?:Nat|Int|Real)\.)?(?:add_comm|mul_comm|le_antisymm|sq_nonneg|sup_inf_(?:left|right)|le_sup_of_le_(?:left|right)|sup_le_sup(?:_left|_right)?|iInf₂_le)$/.test(
      name,
    )
  )
    return
  const pos = at(step, prefix.length + match[0].length - name.length)
  const hover = await client.hover(pos, version).catch(() => null)
  const resolved = hover?.match(/^```lean\s+([^\s{]+?)(?:\.\{|\s)/)?.[1]
  if (!resolved) return { kind: "unknown" as const, name }
  return { kind: "constant" as const, name: resolved }
}

async function subterms(step: Step, client: LeanClient, version: number, termProof = false) {
  const calc = /^calc\b/.test(step.text)
  const using = step.text.match(/^simpa\b.*?\busing\s+/s)
  if (using) {
    const term = await client.termGoal(at(step, using[0].length), version)
    const end = term?.range.end
    return term && end?.line === step.end.line && end.character === step.end.character
      ? [goal(term.goal).target]
      : []
  }
  if (!termProof && !calc && !/^(exact|apply|have|refine|obtain)\b/.test(step.text)) return []
  // A named argument such as (α := R) inside a row is not a new equality.
  let depth = 0
  const matches = [...step.text.matchAll(calc ? /[()[\]{}⟨⟩]|:=\s*/g : /\(/g)].filter((m) => {
    if (!calc) return true
    if (m[0].startsWith(":=")) return depth === 0
    depth += "([{⟨".includes(m[0]) ? 1 : -1
    return false
  })
  if (matches.length > 32) return []
  const terms = await Promise.all(
    matches.map(async (m) => {
      const offset = m.index + (calc ? m[0].length : 0)
      const pos = at(step, offset)
      const raw =
        calc && /^by\b/.test(step.text.slice(offset))
          ? (await client.goals(pos, version))?.[0]
          : (await client.termGoal(pos, version))?.goal
      return raw && goal(raw).target
    }),
  )
  const usable = terms.filter((x): x is string => !!x && !x.includes("?m."))
  return calc && usable.length !== terms.length ? [] : usable
}

export async function traceProof(
  d: Declaration,
  client: LeanClient,
  version: number,
  fail?: Failure,
): Promise<Trace[]> {
  const trace: Trace[] = []
  const unavailable = (pos: Position) => {
    fail?.(pos)
    return []
  }
  if (!d.steps.length && d.bodyStart && d.body && !/^by\b/.test(d.body)) {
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
    const [terms, head] = await Promise.all([
      subterms(step, client, version, true),
      evidence(step, before, client, version, true),
    ])
    provenance.head = head
    if (!/^calc\b/.test(d.body)) step.text = `exact ${d.body}`
    return [{ step, before, after: [], rewrites: [], terms, provenance }]
  }
  for (const step of d.steps) {
    const positions = rewrites(step)
    if (positions.length > 32) return unavailable(step.start)
    const [before, after, intermediate, terms] = await Promise.all([
      client.goals(step.start, version),
      client.goals(step.end, version),
      Promise.all(positions.map((p) => client.goals(p, version))),
      subterms(step, client, version),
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
    trace.push({
      step,
      before: initial,
      after: after.map(goal),
      provenance: {
        kind: "tactic",
        target: "goal",
        head: await evidence(step, initial, client, version),
      },
      terms,
      rewrites: results.every((s): s is string => !!s) ? results : [],
    })
  }
  if (!trace.length) return unavailable(d.bodyStart ?? d.position)
  return trace
}

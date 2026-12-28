import type { LeanClient, Position } from "./lean.ts"
import type { Declaration, Step } from "./source.ts"

export type Goal = { branch: string; facts: Map<string, string>; target: string }
export type Trace = {
  step: Step
  before: Goal
  after: Goal[]
  rewrites: string[]
  terms: string[]
}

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

// Lean reports no tactic goals inside a calc row. Read the expected type of
// each row's proof instead, so placeholders such as "_" have actual values.
function groupCalculations(steps: Step[]) {
  const grouped: Step[] = []
  for (const s of steps) {
    const previous = grouped.at(-1)
    if (
      previous &&
      /^calc\b/.test(previous.text) &&
      s.start.character > previous.start.character &&
      s.start.line > previous.end.line
    ) {
      previous.text +=
        "\n".repeat(s.start.line - previous.end.line) + " ".repeat(s.start.character) + s.text
      previous.end = s.end
    } else grouped.push({ ...s })
  }
  return grouped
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
  const matches = [...step.text.matchAll(calc ? /:=\s*/g : /\(/g)]
  if (calc && matches.length > 32) return []
  const terms = await Promise.all(
    matches.slice(0, 32).map(async (m) => {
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

export async function traceProof(d: Declaration, client: LeanClient, version: number) {
  const trace: Trace[] = []
  if (!d.steps.length && d.bodyStart && d.body && !/^by\b/.test(d.body)) {
    const step = { start: d.bodyStart, end: d.bodyStart, text: d.body }
    step.end = at(step, d.body.length)
    const term = await client.termGoal(step.start, version)
    if (!term) return []
    const before = goal(term.goal)
    // At the start of "(h).symm", Lean reports only the type of h.
    // Use the declared conclusion rather than mistaking h for the whole proof.
    if (term.range.end.line !== step.end.line || term.range.end.character !== step.end.character) {
      if (!d.conclusion) return []
      before.target = d.conclusion
    }
    const terms = await subterms(step, client, version, true)
    if (!/^calc\b/.test(d.body)) step.text = `exact ${d.body}`
    return [{ step, before, after: [], rewrites: [], terms }]
  }
  for (const step of groupCalculations(d.steps)) {
    const [before, after, intermediate, terms] = await Promise.all([
      client.goals(step.start, version),
      client.goals(step.end, version),
      Promise.all(
        rewrites(step)
          .slice(0, 32)
          .map((p) => client.goals(p, version)),
      ),
      subterms(step, client, version),
    ])
    if (!before?.length || !after) return []
    const subject = step.text.match(/\]\s+at\s+(\S+)$/)?.[1]
    const results = intermediate.map((gs) => {
      if (!gs?.length) return undefined
      const state = goal(gs[0])
      return subject ? state.facts.get(subject) : state.target
    })
    trace.push({
      step,
      before: goal(before[0]),
      after: after.map(goal),
      terms,
      rewrites: results.every((s): s is string => !!s) ? results : [],
    })
  }
  return trace
}

import type { Position } from "./lean.ts"
import type { Declaration, Step } from "./source.ts"
import type { Goal, Trace } from "./trace.ts"

export function goal(raw: string): Goal {
  const [context, target] = raw.split("⊢ ")
  const facts = new Map<string, string>()
  for (const line of context.replace(/\n +/g, " ").split("\n")) {
    const i = line.indexOf(" : ")
    if (i < 0) continue
    for (const name of line.slice(0, i).split(" ")) facts.set(name, line.slice(i + 3))
  }
  return { branch: context.match(/^case (\S+)/)?.[1] ?? "", facts, target: target?.trim() ?? "" }
}

export function at(step: Step, offset: number): Position {
  const lines = step.text.slice(0, offset).split("\n")
  const line = step.start.line + lines.length - 1
  const character = lines[lines.length - 1].length + (lines.length === 1 ? step.start.character : 0)
  return { line, character }
}

export function firstApplication(t: Trace) {
  const app = t.provenance?.application
  if (!app) return
  const offset = t.step.text.indexOf(app.text, t.step.text.indexOf("[") + 1)
  if (
    offset >= 0 &&
    samePosition(app.start, at(t.step, offset)) &&
    samePosition(app.end, at(t.step, offset + app.text.length))
  )
    return app
}

export function samePosition(a: Position, b: Position) {
  return a.line === b.line && a.character === b.character
}

export function symbol(t: Trace, text: string, name = text) {
  const uses = t.provenance?.symbols?.filter((ref) => ref.text === text)
  return (
    !!uses?.length &&
    !t.before.facts.has(text.split(".")[0]) &&
    uses.every((ref) => ref.name === name)
  )
}

// A shorter list can be the prefix of a different proof, not a closed argument.
export function matchesProof(d: Declaration, trace: Trace[]) {
  if (!trace.length || trace.at(-1)?.after.length) return false
  if (!d.steps.length) {
    const [t] = trace
    return (
      trace.length === 1 &&
      t.provenance?.kind === "term" &&
      !!d.bodyStart &&
      samePosition(t.step.start, d.bodyStart) &&
      t.step.text === `exact ${d.body}`
    )
  }
  return (
    trace.length === d.steps.length &&
    trace.every(({ step }, i) => {
      const source = d.steps[i]
      return (
        step.text === source.text &&
        samePosition(step.start, source.start) &&
        samePosition(step.end, source.end)
      )
    })
  )
}

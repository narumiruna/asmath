import { builtin, declaration, type Expr, refers } from "./declarations.ts"
import { finiteResult, structuralStatement } from "./equations.ts"
import { sameGoal } from "./inference.ts"
import { render } from "./math.ts"
import type { Block } from "./paper.ts"
import type { Declaration } from "./source.ts"
import type { Trace } from "./trace.ts"

/** Check each constructor against its defining equation and its own induction hypotheses. */
export function finiteInduction(trace: Trace[], d: Declaration): Block[] | undefined {
  const [split, ...branches] = trace
  if (!split?.step.text.startsWith("induction ") || trace.length !== d.steps.length) return
  const stmt = declaration(d)
  const application = stmt && finiteResult(stmt)
  if (application?.kind !== "apply" || !application.head.definition) return
  const fn = application.head.definition
  const [arg] = application.args
  const equations = structuralStatement(fn)?.content
  if (
    arg.kind !== "ref" ||
    !arg.binding ||
    equations?.kind !== "equations" ||
    equations.cases.length !== branches.length ||
    split.before.branch ||
    split.before.target !== `${arg.name}.${fn.name}.Finite` ||
    split.step.text !== `induction ${arg.name} with` ||
    split.after.length !== 1 ||
    !sameGoal(split.before, split.after[0]) ||
    trace.some((t, i) => t.step.text !== d.steps[i].text || t.provenance?.target !== "goal")
  )
    return
  const blocks: Block[] = [
    { paragraph: ["We argue by structural induction on ", { math: render([arg.name]) }, "."] },
  ]
  const remaining = new Map(equations.cases.map((c) => [c.constructor.name, c]))
  for (const t of branches) {
    const { branch, target, facts } = t.before
    const c = remaining.get(branch)
    if (!c || t.after.length) return
    remaining.delete(branch)
    const [pattern, term, extra] = t.step.text.split(/\s*=>\s*exact\s+/)
    const [bar, name, ...names] = pattern.split(/\s+/)
    if (bar !== "|" || name !== branch || !term || extra !== undefined) return
    const suffix = `.${fn.name}.Finite`
    if (!target.endsWith(suffix)) return
    const subject = target.slice(0, -suffix.length)
    const [head, ...fields] = subject.replace(/^\((.*)\)$/, "$1").split(/\s+/)
    if (
      head !== name ||
      fields.length !== c.args.length ||
      new Set(fields).size !== fields.length ||
      fields.some((field, i) => !facts.has(field) || (names[i] !== "_" && names[i] !== field))
    )
      return
    const recursive = c.args.filter((a) => a.type === equations.domain)
    const hypotheses = names.slice(fields.length)
    if (hypotheses.length !== recursive.length) return
    const { value } = c
    const reason = (constant: string) => t.provenance?.references?.some((r) => r.name === constant)
    let text: string
    if (builtin(value, "∅") && !recursive.length && term === "Set.finite_empty" && reason(term)) {
      text = "the resulting set is empty and therefore finite."
    } else if (value.kind === "singleton" && !recursive.length && reason("Set.finite_singleton")) {
      const i = c.args.findIndex((a) => refers(value.element, a))
      if (i < 0 || term !== `Set.finite_singleton ${fields[i]}`) return
      text = "the resulting set is a singleton and therefore finite."
    } else if (
      value.kind === "binary" &&
      value.op === "∪" &&
      recursive.length === 2 &&
      reason("Set.Finite.union")
    ) {
      const { args } = c
      function child(e: Expr, index: number) {
        const a = recursive[index]
        return (
          e.kind === "apply" &&
          e.head.definition === fn &&
          e.args.length === 1 &&
          refers(e.args[0], a) &&
          facts.get(hypotheses[index]) === fields[args.indexOf(a)] + suffix
        )
      }
      if (
        !child(value.left, 0) ||
        !child(value.right, 1) ||
        term !== `${hypotheses[0]}.union ${hypotheses[1]}`
      )
        return
      text = "the two subtrees give finite sets by the induction hypotheses. Their union is finite."
    } else return
    blocks.push({ paragraph: ["In the ", { math: render([name]) }, ` case, ${text}`] })
  }
  if (!remaining.size) return blocks
}

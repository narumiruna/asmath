import {
  application,
  builtin,
  compatible,
  declaration,
  type Expr,
  minimizer,
  refers,
  resolvedDefinition,
} from "./declarations.ts"
import { sameGoal } from "./inference.ts"
import type { Declaration } from "./source.ts"
import type { Trace } from "./trace.ts"

// An infimum over a different set, or of a different objective, does not
// characterize these minimizers even when its value has the same type.
function objective(e: Expr) {
  const def = resolvedDefinition(e)
  if (e.kind !== "apply" || e.args.length !== 2 || def?.content.kind !== "definition") return
  const [fn, set] = e.args
  if (fn.kind !== "ref" || !fn.binding || set.kind !== "ref") return
  const [f, s, extra] = def.bindings.filter((b) => b.explicit)
  const { result, value } = def.content
  if (
    !f ||
    !s ||
    extra ||
    !compatible(f, s) ||
    f.type?.kind !== "binary" ||
    !builtin(f.type.right, "ℝ") ||
    fn.binding.type?.kind !== "binary" ||
    !["→", "->"].includes(fn.binding.type.op) ||
    fn.binding.type.left.kind !== "ref" ||
    !builtin(fn.binding.type.right, "ℝ") ||
    !builtin(result, "EReal") ||
    value.kind !== "binder" ||
    value.op !== "⨅" ||
    !value.variable.restricted ||
    !value.variable.type ||
    !refers(value.variable.type, s)
  )
    return
  const body = value.body
  const term =
    body.kind === "binary" && body.op === ":" && builtin(body.right, "EReal") ? body.left : body
  if (!application(term, f, value.variable)) return
  return {
    value: e.head.name,
    fn: fn.binding,
    set,
    domain: fn.binding.type.left,
    formalDomain: f.type.left,
  }
}

function emptyProof(d: Declaration, t: Trace, lhs: Expr) {
  const data = objective(lhs)
  if (!data || !builtin(data.set, "∅")) return
  const { value, fn, domain, formalDomain } = data
  const f = fn.name
  const { facts, target, branch } = t.before
  const type = domain.binding?.name ?? domain.name
  // The empty set has no local type to check. Get its domain from the
  // objective, allowing a polymorphic definition but not a different fixed type.
  if (
    formalDomain.kind !== "ref" ||
    formalDomain.ambiguous ||
    domain.ambiguous ||
    (!formalDomain.binding &&
      (domain.binding ||
        formalDomain.name !== domain.name ||
        formalDomain.definition !== domain.definition)) ||
    (domain.binding ? !/^Type(?: |$)/.test(facts.get(type) ?? "") : facts.has(type)) ||
    facts.get(f) !== `${type} → ℝ` ||
    facts.has(value) ||
    target !== `${value} ${f} ∅ = ⊤`
  )
    return
  // Lean reports no subterms for simp. Require the closed goal at the
  // simplification that unfolds this very definition.
  const [step] = d.steps
  if (
    branch ||
    t.after.length ||
    t.provenance?.kind !== "tactic" ||
    t.provenance.target !== "goal" ||
    d.steps.length !== 1 ||
    t.step.text !== step.text ||
    t.step.start.line !== step.start.line ||
    t.step.start.character !== step.start.character ||
    t.step.end.line !== step.end.line ||
    t.step.end.character !== step.end.character ||
    step.text.match(/^simp\s*\[\s*(\S+)\s*\]$/)?.[1] !== value
  )
    return
  return { kind: "empty" as const, f, value }
}

function reference(t: Trace, name: string) {
  return t.provenance?.references?.some((ref) => ref.name === name)
}

function argument(term: string, prefix: string, suffix: string) {
  if (!term.startsWith(prefix) || !term.endsWith(suffix)) return
  const name = term.slice(prefix.length, term.length - suffix.length)
  if (/^[\p{L}_][\p{L}\p{M}\d_'.₀-₉✝]*$/u.test(name)) return name
}

export function infimumProof(d: Declaration, trace: Trace[]) {
  const [first, forward, reverse] = trace
  if (!first || (trace.length !== 1 && trace.length !== 3)) return
  const { facts, target } = first.before
  if (!target.includes("↔") && !target.endsWith(" ∅ = ⊤")) return
  const stmt = declaration(d)
  if (stmt?.content.kind !== "claim") return
  const claim = stmt.content.conclusion
  if (claim.kind !== "binary") return
  const { left, right } = claim
  if (claim.op === "=" && trace.length === 1 && builtin(right, "⊤"))
    return emptyProof(d, first, left)
  if (claim.op !== "↔" || left.kind !== "binary") return
  const lower = left.op === "≤"
  const eq = right.kind === "binary" && right.op === "∧" ? right.right : undefined
  const applied = lower ? left.right : eq?.kind === "binary" && eq.op === "=" ? eq.left : undefined
  const objectiveData = applied && objective(applied)
  if (!objectiveData) return
  const { value, fn } = objectiveData
  const domainSet = objectiveData.set.binding
  if (!domainSet || !compatible(fn, domainSet)) return
  const f = fn.name
  const s = domainSet.name
  const data = { value, f, s }
  const domain = facts.get(s)?.match(/^Set (\S+)$/)?.[1]
  if (!domain || facts.get(f) !== `${domain} → ℝ` || facts.has(value)) return
  const inf = `${value} ${f} ${s}`
  const upperBound = (term: string) => argument(term, `${inf} ≤ ↑(${f} `, ")")
  if (lower) {
    if (
      left.left.kind !== "ref" ||
      !left.left.binding ||
      right.kind !== "binder" ||
      right.op !== "∀"
    )
      return
    const bound = left.left.binding
    const { variable, body } = right
    if (
      !builtin(bound.type, "EReal") ||
      !variable.restricted ||
      !variable.type ||
      !refers(variable.type, domainSet) ||
      body.kind !== "binary" ||
      body.op !== "≤" ||
      !refers(body.left, bound)
    )
      return
    const rhs = body.right
    const term =
      rhs.kind === "binary" && rhs.op === ":" && builtin(rhs.right, "EReal") ? rhs.left : rhs
    if (!application(term, fn, variable)) return
    const a = bound.name
    const x = variable.name
    if (
      trace.length !== 1 ||
      first.after.length ||
      facts.get(a) !== "EReal" ||
      [a, s, f, value].includes(x) ||
      target !== `${a} ≤ ${inf} ↔ ∀ ${x} ∈ ${s}, ${a} ≤ ↑(${f} ${x})` ||
      !reference(first, "le_iInf₂") ||
      !first.terms.map(upperBound).some((name) => name && !facts.has(name))
    )
      return
    return { kind: "lower" as const, ...data, a, x }
  }
  if (
    left.op !== "∈" ||
    left.left.kind !== "ref" ||
    !left.left.binding ||
    left.right.kind !== "apply"
  )
    return
  const point = left.left.binding
  const def = resolvedDefinition(left.right)
  if (
    !def ||
    !minimizer(def) ||
    !compatible(fn, domainSet, point) ||
    left.right.args.length !== 2 ||
    !refers(left.right.args[0], fn) ||
    !refers(left.right.args[1], domainSet) ||
    right.kind !== "binary" ||
    right.left.kind !== "binary" ||
    right.left.op !== "∈" ||
    !refers(right.left.left, point) ||
    !refers(right.left.right, domainSet) ||
    eq?.kind !== "binary" ||
    !application(eq.right, fn, point)
  )
    return
  const x = point.name
  const set = left.right.head.name
  const fx = `↑(${f} ${x})`
  if (
    trace.length !== 3 ||
    facts.get(x) !== domain ||
    facts.has(set) ||
    target !== `${x} ∈ ${set} ${f} ${s} ↔ ${x} ∈ ${s} ∧ ${inf} = ${fx}` ||
    first.after.length !== 2 ||
    !sameGoal(first.after[0], forward.before) ||
    !sameGoal(first.after[1], reverse.before) ||
    forward.after.length ||
    reverse.after.length ||
    ![forward, reverse].every((t) => [...t.before.facts.values()].includes(`${x} ∈ ${s}`)) ||
    ![...forward.before.facts.values()].includes(`IsMinOn ${f} ${s} ${x}`) ||
    forward.before.target !== `${fx} ≤ ${inf}` ||
    reverse.before.target !== `${inf} = ${fx} → IsMinOn ${f} ${s} ${x}` ||
    !reference(first, "le_antisymm") ||
    !first.terms.includes(`${inf} ≤ ${fx}`) ||
    !reference(forward, "EReal.coe_le_coe") ||
    !reference(reverse, "EReal.coe_le_coe_iff")
  )
    return
  const y = reverse.terms.map(upperBound).find((name) => name && !reverse.before.facts.has(name))
  if (
    !y ||
    !reverse.terms.includes(`${fx} ≤ ↑(${f} ${y})`) ||
    !forward.terms.some((t) => {
      const z = argument(t, `${f} ${x} ≤ ${f} `, "")
      return z && !forward.before.facts.has(z)
    })
  )
    return
  return { kind: "attainment" as const, ...data, x }
}

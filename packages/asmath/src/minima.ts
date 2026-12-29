import { declaration, exampleFunction, isMinimizerSet } from "./declarations.ts"
import { type Inference, sameGoal } from "./inference.ts"
import { parts } from "./math.ts"
import type { Declaration } from "./source.ts"
import type { Goal, Trace } from "./trace.ts"

// Only use the domain vocabulary after matching the definition, the membership
// hypotheses and both comparisons. Antisymmetry alone does not imply minimality.
export function competingPoints(d: Declaration, proof: Inference) {
  const { left, right } = proof.conclusion
  const [f, x] = left
  const y = right[1]
  if (
    proof.rule !== "antisymmetry" ||
    left.length !== 2 ||
    right.length !== 2 ||
    f !== right[0] ||
    typeof f !== "string" ||
    typeof x !== "string" ||
    typeof y !== "string"
  )
    return
  const { facts } = proof.source.before
  for (const fact of facts.values()) {
    const [point, op, name, fn, s, ...rest] = fact.split(/\s+/)
    if (
      point !== x ||
      op !== "∈" ||
      fn !== f ||
      !s ||
      rest.length ||
      facts.has(name.split(".")[0]) ||
      !isMinimizerSet(d, name)
    )
      continue
    if ([...facts.values()].includes(`${y} ∈ ${name} ${f} ${s}`)) return { f, x, y, s }
  }
}

function follows(a: Trace, b: Trace) {
  return a.after.length === 1 && sameGoal(a.after[0], b.before)
}

export function squareMinimum(d: Declaration, trace: Trace[]) {
  if (trace.length !== 3) return
  const [choose, intro, finish] = trace
  if (!follows(choose, intro) || !follows(intro, finish) || finish.after.length) return
  const [point, op, set, fn, domain, ...extra] = parts(choose.before.target)
  if (
    point !== "0" ||
    op !== "∈" ||
    typeof set !== "string" ||
    choose.before.facts.has(set.split(".")[0]) ||
    !isMinimizerSet(d, set) ||
    domain !== "Set.univ" ||
    extra.length ||
    typeof fn !== "object" ||
    fn.open !== "("
  )
    return
  const [lambda, x, arrow, arg, pow, n, ...tail] = fn.args
  if (
    lambda !== "fun" ||
    typeof x !== "string" ||
    !["=>", "↦"].includes(String(arrow)) ||
    arg !== x ||
    pow !== "^" ||
    n !== "2" ||
    tail.length
  )
    return
  const y = finish.step.text.match(/^simpa\s+using\s+sq_nonneg\s+(\S+)$/)?.[1]
  const head = finish.provenance?.head
  if (
    !y ||
    head?.kind !== "constant" ||
    head.name !== "sq_nonneg" ||
    finish.before.facts.get(y) !== "ℝ" ||
    !finish.terms.includes(`0 ≤ ${y} ^ 2`)
  )
    return
  if (
    !/^refine\s+⟨Set\.mem_univ\s+_,\s*\?_⟩$/.test(choose.step.text) ||
    !/^intro\s/.test(intro.step.text) ||
    intro.before.target !== `IsMinOn (fun ${x} => ${x} ^ 2) Set.univ 0` ||
    ![...finish.before.facts.values()].includes(`${y} ∈ Set.univ`)
  )
    return
  const statement = declaration(d)
  const example = statement && exampleFunction(statement)
  if (!example) return
  return { y: y === example.name ? "y" : y, f: example.name }
}

function freshFacts(a: Goal, b: Goal) {
  return [...b.facts].filter(([key]) => !a.facts.has(key))
}

// A minimizer on a nonempty compact sublevel set is also a minimizer on
// the original domain. The cutoff and each branch hypothesis come from Lean.
export function sublevelWitness(trace: Trace[]) {
  if (trace.length !== 5) return
  const [pick, witness, split, low, high] = trace
  if (
    !follows(pick, witness) ||
    !follows(witness, split) ||
    split.after.length !== 2 ||
    !sameGoal(split.after[0], low.before) ||
    !sameGoal(split.after[1], high.before) ||
    low.after.length ||
    high.after.length
  )
    return
  if (
    !/^obtain\s/.test(pick.step.text) ||
    !/^refine\s/.test(witness.step.text) ||
    !/^rcases\s+le_total\s/.test(split.step.text) ||
    !/^exact\s/.test(low.step.text) ||
    !/^exact\s/.test(high.step.text)
  )
    return
  const fresh = freshFacts(pick.before, witness.before)
  const min = fresh.find(([, value]) => value.startsWith("IsMinOn "))?.[1]
  const match = min?.match(/^IsMinOn (\S+) (\{(\S+) \| \3 ∈ (\S+) ∧ \1 \3 ≤ (\S+)\}) (\S+)$/)
  if (!match) return
  const [, f, level, , s, c, x] = match
  const target = pick.before.target.match(/^\((\S+) (\S+) (\S+)\)\.Nonempty$/)
  if (!target || target[2] !== f || target[3] !== s || witness.before.target !== pick.before.target)
    return
  const facts = [...pick.before.facts.values()]
  if (
    !facts.includes(`IsCompact ${level}`) ||
    !facts.includes(`${level}.Nonempty`) ||
    !facts.includes(`LowerSemicontinuousOn ${f} ${s}`) ||
    !fresh.some(([, value]) => value === `${x} ∈ ${level}`)
  )
    return
  const y = freshFacts(witness.before, split.before)
    .find(([, value]) => value.endsWith(` ∈ ${s}`))?.[1]
    .split(" ")[0]
  if (
    !y ||
    x === y ||
    !split.before.target.startsWith(`${y} ∈ {`) ||
    !split.before.target.includes(`${f} ${x} ≤ ${f} `) ||
    low.before.target !== split.before.target ||
    high.before.target !== split.before.target ||
    !freshFacts(split.before, low.before).some(([, v]) => v === `${f} ${y} ≤ ${c}`) ||
    !freshFacts(split.before, high.before).some(([, v]) => v === `${c} ≤ ${f} ${y}`)
  )
    return
  return { f, s, c, x, y }
}

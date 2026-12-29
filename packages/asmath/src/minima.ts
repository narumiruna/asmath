import {
  type Binding,
  builtin,
  compatible,
  declaration,
  type Expr,
  exampleFunction,
  fresh,
  isMinimizerSet,
  nonemptyReceiver,
  refers,
} from "./declarations.ts"
import { matchesProof, symbol } from "./evidence.ts"
import { type Inference, sameGoal } from "./inference.ts"
import { parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { type Declaration, resolveName } from "./source.ts"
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

function qualified(d: Declaration) {
  return d.namespace ? `${d.namespace}.${d.name}` : d.name
}

function predicate(e: Expr | undefined, name: string, ...args: Binding[]) {
  return (
    e?.kind === "apply" &&
    builtin(e.head, name) &&
    e.args.length === args.length &&
    args.every((b, i) => refers(e.args[i], b))
  )
}

function realObjective(f: Binding, s: Binding, x?: Binding) {
  if (
    compatible(f, s, x) &&
    f.type?.kind === "binary" &&
    builtin(f.type.right, "ℝ") &&
    f.type.left.kind === "ref"
  )
    return f.type.left.binding
}

function objectiveSet(d: Declaration, t: Trace, name: string) {
  const def = resolveName(d, name)
  if (!def || !symbol(t, name, qualified(def))) return
  const stmt = declaration(def)
  if (stmt?.content.kind !== "definition") return
  const [f, s, extra] = stmt.bindings.filter((b) => b.explicit)
  const space = f && s && realObjective(f, s)
  const { value, result } = stmt.content
  if (!space || extra || (result && !predicate(result, "Set", space))) return
  return { def, f, s, space, value, bindings: stmt.bindings }
}

// The local set must keep feasibility and use the relative, not ambient, minimum.
function localSet(d: Declaration, t: Trace, name: string) {
  const set = objectiveSet(d, t, name)
  if (!set) return false
  const { f, s, space, value, bindings } = set
  if (
    value.kind !== "binder" ||
    value.op !== "setOf" ||
    !bindings.some((b) => b.instance && predicate(b.type, "TopologicalSpace", space))
  )
    return false
  const { body, variable: x } = value
  if (x.restricted) return x.type && refers(x.type, s) && predicate(body, "IsLocalMinOn", f, s, x)
  return (
    body.kind === "binary" &&
    body.op === "∧" &&
    body.left.kind === "binary" &&
    body.left.op === "∈" &&
    refers(body.left.left, x) &&
    refers(body.left.right, s) &&
    predicate(body.right, "IsLocalMinOn", f, s, x)
  )
}

// The fourth simplification rule is local to the file. Check its statement and
// resolve its set in its own scope; the name of the lemma carries no meaning.
function negationRules(t: Trace, d: Declaration, set: Declaration) {
  const refs = t.provenance?.references
  const list = t.step.text.match(/^simp\s+only\s*\[\s*([^\]]+?)\s*\]$/)?.[1].split(/\s*,\s*/)
  if (
    list?.length !== 4 ||
    refs?.length !== 4 ||
    refs.some(({ text }, i) => text !== list[i] || t.before.facts.has(text.split(".")[0]))
  )
    return false
  const rules = ["isMinOn_iff", "isMaxOn_iff", "neg_le_neg_iff"]
  if (!rules.every((rule) => refs.some((r) => r.name === rule && r.text === rule))) return false
  const other = refs.find((r) => !rules.includes(r.name))
  if (!other) return false
  const lemma = resolveName(d, other.text)
  const match = lemma?.conclusion?.match(/^(\S+) ∈ (\S+) (\S+) (\S+) ↔ \1 ∈ \4 ∧ IsMinOn \3 \4 \1$/)
  if (
    !lemma ||
    !match ||
    qualified(lemma) !== other.name ||
    resolveName(lemma, match[2]) !== set ||
    !isMinimizerSet(lemma, match[2])
  )
    return false
  const stmt = declaration(lemma)
  if (stmt?.content.kind !== "claim") return false
  const { conclusion } = stmt.content
  const [x, f, s] = [match[1], match[3], match[4]].map((n) =>
    stmt.bindings.find((b) => b.name === n),
  )
  return (
    x &&
    f &&
    s &&
    realObjective(f, s, x) &&
    conclusion.kind === "binary" &&
    conclusion.right.kind === "binary" &&
    predicate(conclusion.right.right, "IsMinOn", f, s, x)
  )
}

function explain(text: TemplateStringsArray, ...expressions: string[]): Block[] {
  const paragraph: (string | { math: string })[] = [text[0]]
  for (const [i, e] of expressions.entries())
    paragraph.push({ math: render(parts(e)) }, text[i + 1])
  return [{ paragraph }]
}

export function minimumArgument(trace: Trace[], d: Declaration): Block[] | undefined {
  const [t] = trace
  if (
    trace.length !== 1 ||
    t.before.branch ||
    !t.provenance ||
    t.provenance.branches?.length ||
    !matchesProof(d, trace)
  )
    return
  const { facts, target } = t.before
  const negative = target.match(
    /^(\S+) ∈ (\S+) \(fun (\S+) => -(\S+) \3\) (\S+) ↔ \1 ∈ \5 ∧ IsMaxOn \4 \5 \1$/,
  )
  const local = target.match(/^(\S+) (\S+) (\S+) ⊆ (\S+) \2 \3$/)
  const compact = target.match(/^\((\S+) (\S+) (\S+)\)\.Nonempty$/)
  const args = negative ? [negative[2], negative[4], negative[5]] : (local ?? compact)?.slice(1)
  if (!args || d.conclusion?.replace(/\s+/g, " ").replace("↦", "=>") !== target) return
  const [name, f, s] = args
  const set = objectiveSet(d, t, name)
  if (!set || !isMinimizerSet(d, name)) return
  const stmt = declaration(d)
  if (stmt?.content.kind !== "claim") return
  const binding = (n: string) => stmt.bindings.find((b) => b.name === n)
  const fn = binding(f)
  const domain = binding(s)
  const space = fn && domain && realObjective(fn, domain)
  if (
    !fn ||
    !domain ||
    !space ||
    !/^Type(?: \S+)?$/.test(facts.get(space.name) ?? "") ||
    facts.get(f) !== `${space.name} → ℝ` ||
    facts.get(s) !== `Set ${space.name}` ||
    ["IsMinOn", "Set", "ℝ"].some((n) => facts.has(n))
  )
    return
  if (negative) {
    const [, x, , y] = negative
    const point = binding(x)
    const { conclusion } = stmt.content
    if (
      !point ||
      !compatible(fn, domain, point) ||
      facts.get(x) !== space.name ||
      facts.has(y) ||
      !/^[\p{L}_][\p{L}\p{N}_']*$/u.test(y) ||
      !symbol(t, "IsMaxOn") ||
      conclusion.kind !== "binary" ||
      conclusion.right.kind !== "binary" ||
      !predicate(conclusion.right.right, "IsMaxOn", fn, domain, point) ||
      t.provenance.kind !== "tactic" ||
      t.provenance.target !== "goal" ||
      !negationRules(t, d, set.def)
    )
      return
    const minimum = `-${f} (${x}) ≤ -${f} (${y})`
    const maximum = `${f} (${y}) ≤ ${f} (${x})`
    return explain`By definition, ${x} minimizes ${`-${f}`} on ${s} exactly when ${`${x} ∈ ${s}`} and ${minimum} for every ${`${y} ∈ ${s}`}. Negation reverses order, so each comparison is equivalent to ${maximum}. Together with feasibility, these are exactly the conditions for ${x} to maximize ${f} on ${s}.`
  }
  const topology = stmt.bindings.find(
    (b) => b.instance && predicate(b.type, "TopologicalSpace", space),
  )
  const instance = `TopologicalSpace ${space.name}`
  if (
    t.provenance.kind !== "term" ||
    !topology ||
    (topology.name
      ? facts.get(topology.name) !== instance
      : ![...facts.values()].includes(instance)) ||
    facts.has("TopologicalSpace")
  )
    return
  const used = new Set(facts.keys())
  const x = fresh("x", used)
  const y = fresh("y", used)
  const comparison = `${f} (${x}) ≤ ${f} (${y})`
  if (local) {
    const term = d.body.match(
      /^fun\s+([\p{L}_][\p{L}\p{N}_']*)\s+([\p{L}_][\p{L}\p{N}_']*)\s+(?:=>|↦)\s*⟨\2\.1,\s*\2\.2\.isLocalMinOn⟩$/u,
    )
    if (
      !term ||
      term[1] === term[2] ||
      facts.has(term[1]) ||
      facts.has(term[2]) ||
      facts.has("IsLocalMinOn") ||
      facts.has("isLocalMinOn") ||
      t.provenance.target !== "term" ||
      !localSet(d, t, local[4]) ||
      t.provenance.references?.some(
        (r) => r.text !== "isLocalMinOn" || r.name !== "IsMinOn.isLocalMinOn",
      )
    )
      return
    return explain`Let ${x} be a global minimizer of ${f} on ${s}. Then ${`${x} ∈ ${s}`} and ${comparison} for every ${`${y} ∈ ${s}`}. In particular, this holds for all points of ${s} in any neighborhood of ${x}. Thus ${x} is a local minimizer relative to ${s}.`
  }
  const term = d.body.match(/^(\S+)\.exists_isMinOn\s+(\S+)\s+(\S+)$/)
  const refs = t.provenance.references
  if (
    !term ||
    t.provenance.target === "goal" ||
    refs?.length !== 1 ||
    refs[0].text !== "exists_isMinOn" ||
    refs[0].name !== "IsCompact.exists_isMinOn" ||
    !symbol(t, "Nonempty", "Set.Nonempty") ||
    stmt.content.conclusion.kind !== "apply" ||
    !builtin(stmt.content.conclusion.head, "Set.Nonempty")
  )
    return
  const [, h, n, c] = term
  const nonempty = binding(n)?.type
  if (
    !predicate(binding(h)?.type, "IsCompact", domain) ||
    !nonempty ||
    nonemptyReceiver(nonempty) !== domain ||
    !predicate(binding(c)?.type, "ContinuousOn", fn, domain) ||
    facts.get(h) !== `IsCompact ${s}` ||
    facts.get(n) !== `${s}.Nonempty` ||
    facts.get(c) !== `ContinuousOn ${f} ${s}` ||
    facts.has("exists_isMinOn") ||
    facts.has("IsCompact") ||
    facts.has("ContinuousOn")
  )
    return
  return explain`Since ${s} is nonempty and compact and ${f} is continuous on ${s}, the extreme value theorem gives a point ${`${x} ∈ ${s}`} such that ${comparison} for every ${`${y} ∈ ${s}`}. This point is a feasible minimizer.`
}

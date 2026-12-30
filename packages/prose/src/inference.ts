import { type Part, parts } from "./math.ts"
import type { Goal, Trace } from "./trace.ts"

// Endpoints are syntax in one Lean goal, not formatted math. In particular
// scalar action and multiplication can have exactly the same TeX.
export type Comparison = { left: Part[]; op: string; right: Part[] }
export type Inference = {
  source: Trace
  conclusion: Comparison
  premises: Comparison[]
  rule: "antisymmetry" | "transitivity" | "substitution" | "calculation"
}

function ungroup(xs: Part[]) {
  while (xs.length === 1 && typeof xs[0] !== "string" && xs[0].open === "(") xs = xs[0].args
  return xs
}

export function same(a: Part[], b: Part[]): boolean {
  const left = ungroup(a)
  const right = ungroup(b)
  return (
    left.length === right.length &&
    left.every((x, i) => {
      const y = right[i]
      return typeof x === "string"
        ? x === y && x !== "_"
        : typeof y !== "string" && x.open === y.open && same(x.args, y.args)
    })
  )
}

export function comparison(input: string | Part[]): Comparison | undefined {
  const xs = ungroup(typeof input === "string" ? parts(input) : input)
  if (
    xs.some(
      (x) =>
        typeof x === "string" && ["∀", "∃", "∃!", "¬", "∧", "∨", "fun", "→", "↦", "?"].includes(x),
    )
  )
    return
  const iff = xs.includes("↔")
  const ops = xs.flatMap((x, i) =>
    typeof x === "string" && (iff ? x === "↔" : ["=", "<", "≤", ">", "≥"].includes(x)) ? [i] : [],
  )
  if (ops.length !== 1 || !ops[0] || ops[0] === xs.length - 1) return
  return { left: xs.slice(0, ops[0]), op: String(xs[ops[0]]), right: xs.slice(ops[0] + 1) }
}

export function connected(end: Comparison, links: Comparison[]) {
  if (
    !links.length ||
    !same(links[0].left, end.left) ||
    !same(links[links.length - 1].right, end.right)
  )
    return false
  if (links.some((b, i) => i > 0 && !same(links[i - 1].right, b.left))) return false
  if (end.op === "=" || end.op === "↔") return links.every((link) => link.op === end.op)
  const [weak, strict] = ["≤", "<"].includes(end.op) ? ["≤", "<"] : ["≥", ">"]
  return (
    links.every(({ op }) => [weak, strict, "="].includes(op)) &&
    links.some(({ op }) => op === strict || (end.op === weak && op === weak))
  )
}

export function constant(t: Trace, name: string) {
  if (t.before.facts.has(name)) return false
  const head = t.provenance?.head
  return !t.provenance || (head?.kind === "constant" && head.name === name)
}

function exactArguments(t: Trace) {
  return ungroup(parts(t.step.text.replace(/^(?:exact|apply)\s+/, "")))
}

export function antisymmetry(t: Trace): Inference | undefined {
  const [head, ...args] = exactArguments(t)
  if (
    typeof head !== "string" ||
    !/^(?:(?:Nat|Int|Real)\.)?le_antisymm$/.test(head) ||
    !constant(t, head)
  )
    return
  const conclusion = comparison(t.before.target)
  if (conclusion?.op !== "=") return
  const terms = t.terms.filter((x) => x !== t.before.target)
  const obligations = t.after.map((g) => g.target)
  // Lean can return an outer parenthesized application as well as its arguments.
  const evidence = args.map((arg) =>
    typeof arg === "string" ? t.before.facts.get(arg) : terms.shift(),
  )
  if (!args.length && /^apply\s/.test(t.step.text)) evidence.push(...obligations)
  if (evidence.length !== 2) return
  const [a, b] = evidence.map((x) => (x ? comparison(x) : undefined))
  if (
    !a ||
    !b ||
    a.op !== "≤" ||
    b.op !== "≤" ||
    !same(a.left, conclusion.left) ||
    !same(a.right, conclusion.right) ||
    !same(a.left, b.right) ||
    !same(a.right, b.left)
  )
    return
  return { source: t, rule: "antisymmetry", conclusion, premises: [a, b] }
}

export function reasoning(t: Trace): Inference | undefined {
  const text = t.step.text
  const calc = /^calc\b/.test(text)
  const substitution = /^refine\b.*\.trans_eq\s+\?_$/s.test(text)
  if (!calc && !substitution && !/\b(?:\w+_)?trans(?:_le|_lt)?\b/.test(text)) return
  const bound = /\bneg_le_of_abs_le\b/.test(text)
  // On a WithLp product Lean prints the same projection both as .snd and
  // .ofLp.2. This equivalence does not hold for arbitrary named fields.
  function parse(s: string) {
    // Membership in the cone and membership in its coerced carrier coincide.
    const input = s.replace(/∈ ↑\(secondOrderCone ([\p{L}\d_']+)\)/gu, "∈ secondOrderCone $1")
    if (!bound) return comparison(input)
    return comparison(
      input.replace(/([\p{L}_][\p{L}\d_']*)\.ofLp\.([12])\b/gu, (all, name, i) =>
        t.before.facts.get(name)?.startsWith("WithLp 2 (ℝ × ")
          ? name + (i === "1" ? ".fst" : ".snd")
          : all,
      ),
    )
  }
  const conclusion = parse(bound ? (t.terms[0] ?? "") : t.before.target)
  if (!conclusion) return
  if (calc || substitution) {
    const statements = calc ? t.terms : [t.terms[0], ...t.after.map((g) => g.target)]
    const links = statements.map((x) => x && comparison(x))
    if (!links.every((r): r is Comparison => !!r) || !connected(conclusion, links)) return
    if (substitution && (links.length !== 2 || links[1].op !== "=")) return
    return { source: t, rule: calc ? "calculation" : "substitution", conclusion, premises: links }
  }
  const names = text
    .split(/[\s()]+/)
    .map((s) => s.replace(/\.trans(?:_le|_lt)?$/, "").replace(/\.(le|ge)$/, ""))
  const known = names.flatMap((name) => t.before.facts.get(name) ?? [])
  const links = [...t.terms, ...known].map(parse).filter((r): r is Comparison => !!r)
  for (const a of links) {
    if (!same(a.left, conclusion.left) || same(a.right, conclusion.right)) continue
    for (const b of links) {
      if (connected(conclusion, [a, b]))
        return { source: t, rule: "transitivity", conclusion, premises: [a, b] }
    }
  }
}

export function sameGoal(a: Goal, b: Goal) {
  return (
    a.branch === b.branch &&
    a.target === b.target &&
    a.facts.size === b.facts.size &&
    [...a.facts].every(([name, value]) => b.facts.get(name) === value)
  )
}

// A focused tactic can report [] when sibling cases still exist. Account for
// the siblings separately instead of treating that empty list as end-of-proof.
export function unvisited(trace: Trace[]) {
  const pending: { goal: Goal; split: Trace }[] = []
  for (const t of trace) {
    const index = pending.findIndex(({ goal }) => sameGoal(goal, t.before))
    if (index >= 0) pending.splice(index, 1)
    if (!t.after.length) continue
    for (const goal of t.after) {
      if (!pending.some((e) => e.split !== t && sameGoal(e.goal, goal)))
        pending.push({ goal, split: t })
    }
  }
  return pending[0]?.split
}

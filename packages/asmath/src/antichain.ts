import { builtin, declaration, refers } from "./declarations.ts"
import { matchesProof, symbol } from "./evidence.ts"
import { render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
import type { Trace } from "./trace.ts"

const flat = (s: string) => s.replace(/\s+/g, " ").trim()
const standard = (s: string) =>
  /^variables?\s|^open(?: scoped)?(?: (?:Function|Set|Set\.Notation))+$/.test(flat(s))

function typed(d: Declaration, facts: Map<string, string>, r: string, s: string, t: string) {
  const carrier = facts.get(s)?.match(/^Set (\S+)$/)?.[1]
  if (
    !carrier ||
    facts.size !== 4 ||
    facts.has("Set") ||
    facts.get(r) !== `${carrier} → ${carrier} → Prop` ||
    facts.get(t) !== `Set ${carrier}`
  )
    return false
  const stmt = declaration(d)
  if (stmt?.content.kind !== "claim" || stmt.bindings.length !== 4) return false
  const type = (name: string) => stmt.bindings.find((b) => b.name === name && !b.instance)?.type
  const a = stmt.bindings.find((b) => b.name === carrier && !b.instance)
  const rel = type(r)
  return (
    !!a &&
    ((builtin(a.type, "Type") && facts.get(carrier) === "Type") ||
      (a.type?.kind === "raw" &&
        a.type.tokens.join(" ") === "Type *" &&
        /^Type(?: \w+)?$/.test(facts.get(carrier) ?? ""))) &&
    rel?.kind === "binary" &&
    rel.op === "→" &&
    refers(rel.left, a) &&
    rel.right.kind === "binary" &&
    rel.right.op === "→" &&
    refers(rel.right.left, a) &&
    builtin(rel.right.right, "Prop") &&
    [s, t].every((name) => {
      const set = type(name)
      return (
        set?.kind === "apply" &&
        builtin(set.head, "Set") &&
        set.args.length === 1 &&
        refers(set.args[0], a)
      )
    })
  )
}

// The current buffer may define the predicate itself. In that case even its
// canonical name does not establish which pairwise condition it expresses.
export function standardAntichain(d: Declaration, facts: Map<string, string>) {
  if (
    facts.has("IsAntichain") ||
    !d.context.every(standard) ||
    ambiguousName(d, "IsAntichain") ||
    resolveName(d, "Set.Pairwise") ||
    ambiguousName(d, "Set.Pairwise")
  )
    return false
  const def = resolveName(d, "IsAntichain")
  if (!def) return true
  const args = flat(def.signature).match(
    /^\((\S+) : (\S+) → \2 → Prop\) \((\S+) : Set \2\) : Prop$/,
  )
  return (
    !def.namespace &&
    def.kind === "def" &&
    def.context.every(standard) &&
    !!args &&
    flat(def.body) === `${args[3]}.Pairwise ${args[1]}ᶜ`
  )
}

export function antichainArgument(t: Trace, d: Declaration): Block[] | undefined {
  const { facts, target } = t.before
  const m = flat(target).match(
    /^IsAntichain \(fun (\S+) (\S+) ↦ (\S+) ↑\1 ↑\2\) \((\S+) ↓∩ (\S+)\) ↔ IsAntichain \3 \(\4 ∩ \5\)$/,
  )
  if (!m || !d.conclusion) return
  const [, x, y, r, s, u] = m
  const names = [x, y, ...facts.keys()]
  const refs = t.provenance?.references
  const list = t.step.text
    .match(/^simp\s*\[([^\]]+)\]$/)?.[1]
    .split(",")
    .map(flat)
  if (
    new Set(names).size !== names.length ||
    !names.every((n) => /^[\p{L}][\p{L}\p{M}\d_'₀-₉]*$/u.test(n)) ||
    s === u ||
    flat(d.conclusion) !==
      `@IsAntichain ↑${s} (${r} · ·) (${s} ↓∩ ${u}) ↔ IsAntichain ${r} (${s} ∩ ${u})` ||
    !d.context.some((c) => /^open .*\bSet\.Notation\b/.test(flat(c))) ||
    !standardAntichain(d, facts) ||
    !matchesProof(d, [t]) ||
    t.before.branch ||
    t.terms.length ||
    t.rewrites.length ||
    t.provenance?.kind !== "tactic" ||
    t.provenance.target !== "goal" ||
    t.provenance.branches?.length ||
    !symbol(t, "IsAntichain") ||
    t.provenance.symbols?.length !== 2 ||
    !t.provenance.symbols.every((ref) => ref.text === "IsAntichain") ||
    list?.length !== 2 ||
    !list.includes("IsAntichain") ||
    !list.includes("Set.Pairwise") ||
    refs?.length !== 2 ||
    !refs.every(({ text, name }, i) => text === list[i] && name === text)
  )
    return
  try {
    if (!typed(d, facts, r, s, u)) return
  } catch {
    return
  }
  return [
    {
      paragraph: [
        "Each element of the preimage of ",
        { math: render([u]) },
        " in the subtype ",
        { math: render([s]) },
        " has its value in both sets. Conversely, every point of ",
        { math: render([s, "∩", u]) },
        " lifts by its membership in ",
        { math: render([s]) },
        ". The lift is unique because a subtype element is determined by its value. The restricted relation applies ",
        { math: render([r]) },
        " to the values in the same order. Thus distinct related pairs correspond in both directions, and being an antichain means having no such pair.",
      ],
    },
  ]
}

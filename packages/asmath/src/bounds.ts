import { type Binding, builtin, declaration, refers } from "./declarations.ts"
import { matchesProof, symbol } from "./evidence.ts"
import { same } from "./inference.ts"
import { type Part, parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
import type { Trace } from "./trace.ts"

const identifier = /^[\p{L}_][\p{L}\p{M}\d_'₀-₉]*$/u

function sort(t: Trace, { name, type }: Binding, allowSort = false) {
  const kind = t.before.facts.get(name)?.match(/^(Type|Sort)(?: \S+)?$/)?.[1]
  return (
    kind &&
    (kind === "Type" || allowSort) &&
    (builtin(type, kind) || (type?.kind === "raw" && same(type.tokens, [kind, "*"])))
  )
}

// One carrier, one order, and no independent operations on the carrier. Match
// instances by type (Lean gives anonymous instances inaccessible names).
function context(t: Trace, [carrier, ...rest]: Binding[]) {
  const { facts } = t.before
  if (!carrier || !sort(t, carrier)) return
  const instances = new Set<string>()
  const pending = new Map(facts)
  pending.delete(carrier.name)
  const domain = carrier.name
  let related: { name: string; left: string; right: string } | undefined
  for (const { type, name, instance } of rest) {
    if (!type) return
    if (!instance && refers(type, carrier) && pending.get(name) === domain) {
      pending.delete(name)
      continue
    }
    if (type.kind !== "apply") return
    if (builtin(type.head, "AntisymmRel")) {
      const [rel, a, b] = type.args
      if (
        instance ||
        related ||
        type.args.length !== 3 ||
        rel.kind !== "binary" ||
        rel.op !== "≤" ||
        ![rel.left, rel.right].every((x) => x.kind === "raw" && same(x.tokens, ["·"])) ||
        a.kind !== "ref" ||
        b.kind !== "ref" ||
        !a.binding ||
        !b.binding ||
        pending.get(name) !== `AntisymmRel (fun x1 x2 ↦ x1 ≤ x2) ${a.name} ${b.name}`
      )
        return
      related = { name, left: a.name, right: b.name }
      pending.delete(name)
      continue
    }
    if (type.args.length !== 1 || !refers(type.args[0], carrier)) return
    const head = type.head.name
    if (!builtin(type.head, head)) return
    const expected = `${head} ${domain}`
    if (instance) {
      if (instances.has(head)) return
      instances.add(head)
      const found = name || [...pending].find(([, value]) => value === expected)?.[0]
      if (!found || pending.get(found) !== expected) return
      pending.delete(found)
    } else if (head === "Set" && pending.get(name) === expected) pending.delete(name)
    else return
  }
  const orders = [...instances].filter((x) =>
    /^(Preorder|PartialOrder|LinearOrder|GeneralizedHeytingAlgebra|GeneralizedCoheytingAlgebra)$/.test(
      x,
    ),
  )
  if (pending.size || orders.length !== 1) return
  for (const x of instances)
    if (
      x !== orders[0] &&
      !/^(Nonempty|OrderTop|OrderBot|NoTopOrder|NoBotOrder|IsDirectedOrder|IsCodirectedOrder)$/.test(
        x,
      )
    )
      return
  return { domain, instances, related }
}

// The argument below is independent of rewrite order. Nevertheless every
// explicit simp head must resolve to its canonical constant in this step.
function trustedList(t: Trace, vars: Map<string, string>, projection?: string) {
  const refs = t.provenance?.references ?? []
  if (t.step.text === "simp") return !refs.length && !projection
  const list = t.step.text.match(/^simp\s+(?:only\s*)?\[([\s\S]+)\]$/)?.[1]
  if (!list) return false
  let i = 0
  function check(text: string, name = text) {
    const ref = refs[i++]
    return ref?.text === text && ref.name === name
  }
  for (const item of list.split(",")) {
    const [term, ...args] = parts(item)
    if (typeof term !== "string") return false
    if (
      args.length &&
      !(
        term === "and_comm" &&
        vars.has("a") &&
        vars.has("t") &&
        same(args, parts(`(a := ${vars.get("a")} ∈ ${vars.get("t")})`))
      )
    )
      return false
    if (term === projection) {
      const field = term.split(".")[1]
      if (!check(field, `AntisymmRel.${field}`)) return false
      projection = undefined
      continue
    }
    if (t.before.facts.has(term.split(".")[0])) return false
    if (term === "Ici_inter_Iic.symm") {
      if (!check("Ici_inter_Iic", "Set.Ici_inter_Iic") || !check("symm", "Eq.symm")) return false
      continue
    }
    const setRule =
      /^(eq_univ_iff_forall|mem_ofPred_eq|forall_mem_empty|univ_nonempty|insert_eq)$/.test(term)
    if (
      !setRule &&
      !symbol(t, term) &&
      !/^(and_assoc|and_comm|or_and_right|exists_and_left|exists_and_right|forall_true_iff|true_and|not_le|Set\.Nonempty)$/.test(
        term,
      ) &&
      !/^(mem_)?(upper|lower)Bounds(_empty|_union)?$/.test(term) &&
      !/^(not_)?bdd(Above|Below)_(iff'|union|singleton|iff_subset_I(ci|ic))$/.test(term) &&
      !/^is(LUB|GLB)_iff_le_iff$/.test(term)
    )
      return false
    if (!check(term, setRule ? `Set.${term}` : term)) return false
  }
  return !projection && i === refs.length
}

function paragraph(...runs: (string | { math: string })[]): Block[] {
  return [{ paragraph: runs }]
}

// The singleton range has a genuine supremum/infimum. Partial order is
// essential: in a preorder a chosen extremum need only be equivalent.
function indexed(t: Trace, bindings: Binding[], goal: Part[]) {
  const [op, i, , f] = goal
  const sup = op === "⨆"
  if (
    typeof i !== "string" ||
    typeof f !== "string" ||
    !identifier.test(i) ||
    !identifier.test(f) ||
    t.before.facts.has(i) ||
    i === "default" ||
    !same(goal, [op, i, ",", f, i, "=", f, "default"]) ||
    !symbol(t, "default", "Inhabited.default")
  )
    return
  const type = bindings.find((b) => b.name === f && !b.instance)?.type
  if (
    type?.kind !== "binary" ||
    type.op !== "→" ||
    type.left.kind !== "ref" ||
    type.right.kind !== "ref"
  )
    return
  const index = type.left.binding
  const carrier = type.right.binding
  const { facts } = t.before
  if (
    !index ||
    !carrier ||
    index === carrier ||
    !sort(t, index, true) ||
    !sort(t, carrier) ||
    facts.size !== 6 ||
    facts.get(f) !== `${index.name} → ${carrier.name}`
  )
    return
  function instance(head: string, parameter: Binding) {
    const expected = `${head} ${parameter.name}`
    return bindings.some(
      ({ name, type, instance }) =>
        instance &&
        type?.kind === "apply" &&
        builtin(type.head, head) &&
        type.args.length === 1 &&
        refers(type.args[0], parameter) &&
        (name ? facts.get(name) === expected : [...facts.values()].includes(expected)),
    )
  }
  if (
    !instance("Unique", index) ||
    !instance("PartialOrder", carrier) ||
    !instance(sup ? "OrderSupSet" : "OrderInfSet", carrier)
  )
    return
  const rule = sup ? "iSup_const" : "iInf_const"
  const refs = t.provenance?.references
  const list = t.step.text
    .match(/^simp\s+(?:only\s*)?\[([\s\S]+)\]$/)?.[1]
    .split(",")
    .map((x) => x.trim().replace(/\s+/g, " "))
  if (
    list?.length !== 2 ||
    !list.includes(`congr_arg ${f} (Unique.eq_default _)`) ||
    !list.includes(rule) ||
    refs?.length !== 3 ||
    ![rule, "congr_arg", "Unique.eq_default"].every(
      (name) =>
        !facts.has(name.split(".")[0]) && refs.some((r) => r.text === name && r.name === name),
    )
  )
    return
  return paragraph(
    "Let ",
    { math: render([i]) },
    " be the default index. Since every index equals it, the range consists of the single value ",
    { math: `${render([f])}(${render([i])})` },
    `. This value belongs to the range and is its ${sup ? "greatest" : "least"} element, hence its ${sup ? "supremum" : "infimum"}.`,
  )
}

function argument(t: Trace, d: Declaration, conclusion: string): Block[] | undefined {
  const stmt = declaration(d)
  const { facts, target } = t.before
  if (stmt?.content.kind !== "claim" || stmt.bindings.length !== facts.size) return
  const tokens = parts(target)
  if (tokens[0] === "⨆" || tokens[0] === "⨅") {
    if (same(parts(conclusion), tokens)) return indexed(t, stmt.bindings, tokens)
    return
  }
  const ctx = context(t, stmt.bindings)
  if (!ctx) return
  const { domain, instances, related } = ctx
  // Lean suppresses the carrier on constants and may insert it on a binder.
  function annotation(p: Part): Part {
    if (typeof p === "string") return p
    const [v, colon, ty, arg] = p.args
    if (p.open === "(" && colon === ":" && typeof v === "string") {
      if (
        p.args.length === 3 &&
        ty === domain &&
        (identifier.test(v) || v === "⊤" || v === "⊥") &&
        (!facts.has(v) || facts.get(v) === domain)
      )
        return v
      if (
        p.args.length === 4 &&
        ty === "Set" &&
        arg === domain &&
        (v === "∅" || v === "univ") &&
        symbol(t, "Set")
      )
        return v
    }
    return { open: p.open, args: p.args.map(annotation) }
  }
  const goal = tokens.map(annotation)
  // The pretty-printed goal hides the chosen operation. Recover it only
  // from the explicit receiver in the source and both resolved constants.
  const [op, , , value] = goal
  if (op === "sSup" || op === "sInf") {
    const sup = op === "sSup"
    const choice = sup ? "chooseBot" : "chooseTop"
    const ns = sup ? "OrderSupSet" : "OrderInfSet"
    const rule = `choose_${op}`
    const refs = t.provenance?.references
    if (
      typeof value !== "string" ||
      !identifier.test(value) ||
      facts.get(value) !== domain ||
      !same(goal, [op, "∅", "=", value]) ||
      !same(parts(conclusion), parts(`(${choice} ${value}).${op} ∅ = ${value}`)) ||
      !instances.has(sup ? "NoBotOrder" : "NoTopOrder") ||
      !symbol(t, choice, `${ns}.${choice}`) ||
      !symbol(t, op, sup ? "SupSet.sSup" : "InfSet.sInf") ||
      facts.has(rule) ||
      !same(parts(t.step.text), parts(`simp [${rule}]`)) ||
      refs?.length !== 1 ||
      refs[0].text !== rule ||
      refs[0].name !== `${ns}.${rule}`
    )
      return
    return paragraph(
      `Every element is ${sup ? "an upper" : "a lower"} bound of the empty set. ${sup ? "A supremum" : "An infimum"} would therefore be a ${sup ? "least" : "greatest"} element of the whole order, which does not exist. The chosen operation thus returns its fallback value `,
      { math: render([value]) },
      `, not an actual ${sup ? "supremum" : "infimum"}.`,
    )
  }
  if (!same(parts(conclusion).map(annotation), goal)) return

  // a,b are points; s,t are sets; x,y are distinct, locally quantified
  // variables. Keep all other tokens literal, including order and grouping.
  function match(pattern: string, field?: string) {
    const vars = new Map<string, string>()
    function fits(xs: Part[], ys: Part[]): boolean {
      return (
        xs.length === ys.length &&
        xs.every((x, i) => {
          const y = ys[i]
          if (typeof x !== "string")
            return typeof y !== "string" && x.open === y.open && fits(x.args, y.args)
          if (typeof y !== "string") return false
          if (/^[abstxy]$/.test(x)) {
            if (vars.has(x)) return vars.get(x) === y
            if (y === "_" || !identifier.test(y) || [...vars.values()].includes(y)) return false
            const ty = /[ab]/.test(x) ? domain : /[st]/.test(x) ? `Set ${domain}` : undefined
            if (facts.get(y) !== ty) return false
            vars.set(x, y)
            return true
          }
          if (x !== y) return false
          if (!identifier.test(x)) return true
          const name =
            x === "insert" ? "Insert.insert" : x === "univ" || x === "Icc" ? `Set.${x}` : x
          return !resolveName(d, x) && !ambiguousName(d, x) && symbol(t, x, name)
        })
      )
    }
    if (!fits(parts(pattern), goal)) return
    if (field && (!related || vars.get("a") !== related.left || vars.get("b") !== related.right))
      return
    if (!trustedList(t, vars, field && `${related?.name}.${field}`)) return
    return (...tokens: string[]) => ({ math: render(tokens.map((x) => vars.get(x) ?? x)) })
  }

  const interval = match("BddBelow s ∧ BddAbove s ↔ ∃ x y, s ⊆ Icc x y")
  if (interval)
    return paragraph(
      "Choose a lower bound ",
      interval("x"),
      " and an upper bound ",
      interval("y"),
      " of ",
      interval("s"),
      ". Every member then lies between them. Conversely, containment in the closed interval gives both inequalities for each member, so its endpoints supply the two bounds.",
    )

  for (const upper of [true, false]) {
    const side = upper ? "upper" : "lower"
    const bound = upper ? "an upper bound" : "a lower bound"
    const bounds = `${side}Bounds`
    const bdd = upper ? "BddAbove" : "BddBelow"
    const extreme = upper ? "IsGreatest" : "IsLeast"
    const endpoint = upper ? "Top" : "Bot"
    const word = upper ? "greatest" : "least"
    const point = upper ? "⊤" : "⊥"
    const cofinal = upper ? "IsCofinal" : "IsCoinitial"
    const direction = upper ? "above" : "below"
    const vacuous = `Every element is ${bound} of the empty set, since there is no member to violate the bound.`
    if (match(`${bounds} ∅ = univ`)) return paragraph(vacuous)
    if (instances.has("Nonempty") && match(`${bdd} ∅`))
      return paragraph(vacuous, " The carrier is nonempty, so we can choose such an element.")
    if (instances.has(`No${endpoint}Order`) && match(`¬ ${bdd} univ`))
      return paragraph(
        `Any ${side} bound of the universal set would be a ${word} element of the whole order, contrary to the hypothesis.`,
      )

    const univ =
      match(`a ∈ ${bounds} univ ↔ Is${endpoint} a`) ?? match(`${extreme} univ a ↔ Is${endpoint} a`)
    if (univ)
      return paragraph(
        "The universal set contains ",
        univ("a"),
        ` and every other element. Being ${bound} of this set thus means lying at or ${direction} every element of the order.`,
      )
    const empty = match(`${upper ? "IsGLB" : "IsLUB"} ∅ a ↔ Is${endpoint} a`)
    if (empty)
      return paragraph(
        `Every element is ${upper ? "a lower" : "an upper"} bound of the empty set, since it has no members. Thus `,
        empty("a"),
        ` is a ${word} element among these bounds exactly when it is a ${word} element of the whole order.`,
      )
    const single = match(`${cofinal} {a} ↔ Is${endpoint} a`)
    if (single)
      return paragraph(
        "For each element the only possible witness in the singleton is ",
        single("a"),
        `. It always works exactly when it lies at or ${direction} every element of the order.`,
      )
    if (instances.has(`Order${endpoint}`) && match(`${cofinal} {${point}}`))
      return paragraph(
        "For every element choose ",
        { math: render([point]) },
        ` itself. It belongs to the singleton and lies at or ${direction} that element.`,
      )

    const union = match(
      `${extreme} (s ∪ t) a ↔ ${extreme} s a ∧ a ∈ ${bounds} t ∨ a ∈ ${bounds} s ∧ ${extreme} t a`,
    )
    if (union)
      return paragraph(
        `To be a ${word} element of the union, `,
        union("a"),
        ` must be ${bound} of both sets and belong to at least one. Membership in `,
        union("s"),
        ` makes it a ${word} element there; membership in `,
        union("t"),
        " does the same there. Conversely, either alternative gives both bounds and membership in the union.",
      )
    const inserted = match(`${bdd} (insert a s) ↔ ${bdd} s`)
    if (inserted && instances.has(upper ? "IsDirectedOrder" : "IsCodirectedOrder"))
      return paragraph(
        `Any ${side} bound after insertion still bounds `,
        inserted("s"),
        `. Conversely, given ${bound} of `,
        inserted("s"),
        `, take a common ${side} bound of it and `,
        inserted("a"),
        ` by ${upper ? "directedness" : "codirectedness"}. Transitivity makes this a bound for every original member as well as the new point.`,
      )

    const optimal = upper ? "IsLUB" : "IsGLB"
    const equiv = match(
      `${optimal} s a ↔ ${optimal} s b`,
      upper ? "le_congr_left" : "le_congr_right",
    )
    if (equiv)
      return paragraph(
        "By hypothesis ",
        equiv("a", "≤", "b"),
        " and ",
        equiv("b", "≤", "a"),
        `. By transitivity either point can replace the other in both the comparisons with members of `,
        equiv("s"),
        ` and the comparisons with all its ${side} bounds. This preserves both requirements for a ${upper ? "least upper" : "greatest lower"} bound.`,
      )

    if (instances.has(upper ? "GeneralizedHeytingAlgebra" : "GeneralizedCoheytingAlgebra")) {
      const adjoint = match(
        upper ? "IsGreatest {x | x ⊓ a ≤ b} (a ⇨ b)" : "IsLeast {x | a ≤ b ⊔ x} (a \\ b)",
      )
      if (adjoint)
        return paragraph(
          "By the defining adjunction, ",
          upper ? adjoint("x", "⊓", "a", "≤", "b") : adjoint("a", "≤", "b", "⊔", "x"),
          " holds exactly when ",
          adjoint("x"),
          upper
            ? " lies at or below the Heyting implication from "
            : " lies at or above the co-Heyting difference of ",
          adjoint("a"),
          upper ? " to " : " and ",
          adjoint("b"),
          `. This gives the ${side} bound, and reflexivity shows that the bound itself belongs to the set.`,
        )
    }

    for (const negatedBound of [true, false]) {
      const prefix = negatedBound ? `¬ ${bdd} s ↔ ∀ x, ∃ y ∈ s,` : `¬ ${cofinal} s ↔ ∃ x, ∀ y ∈ s,`
      const [lo, hi] = upper === negatedBound ? ["y", "x"] : ["x", "y"]
      const weak = match(`${prefix} ¬ ${lo} ≤ ${hi}`)
      const m = weak ?? (instances.has("LinearOrder") && match(`${prefix} ${hi} < ${lo}`))
      if (!m) continue
      return paragraph(
        negatedBound
          ? `A candidate ${side} bound `
          : `${upper ? "Cofinality" : "Coinitiality"} requires that for each `,
        m("x"),
        negatedBound ? " must satisfy " : ", we have ",
        m(lo, "≤", hi),
        negatedBound ? " for every " : " for some ",
        m("y", "∈", "s"),
        negatedBound
          ? ". Negating the existence of a bound means that every candidate fails this test for some member."
          : ". Negating this condition gives an element for which every member fails the test.",
        ...(weak ? [] : [" In a linear order this failure is equivalent to ", m(hi, "<", lo), "."]),
      )
    }
  }
}

export function boundArgument(t: Trace, d: Declaration): Block[] | undefined {
  if (
    !d.conclusion ||
    t.provenance?.kind !== "tactic" ||
    t.provenance.target !== "goal" ||
    t.before.branch !== "" ||
    t.provenance.branches?.length ||
    !/^simp(?:\s|$)/.test(t.step.text) ||
    !matchesProof(d, [t]) ||
    d.context.some((s) => /\b(?:notation|infix[lr]?|prefix|postfix|renaming)\b/.test(s))
  )
    return
  try {
    return argument(t, d, d.conclusion)
  } catch {
    return
  }
}

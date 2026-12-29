import { builtin, declaration, type Expr } from "./declarations.ts"
import { matchesProof, symbol } from "./evidence.ts"
import { same } from "./inference.ts"
import { parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
import type { Trace } from "./trace.ts"

type Facts = Trace["before"]["facts"]

function paragraph(strings: TemplateStringsArray, ...math: string[]): Block {
  return { paragraph: strings.flatMap((s, i) => (i < math.length ? [s, { math: math[i] }] : [s])) }
}

function name(s: unknown): s is string {
  return typeof s === "string" && /^[\p{L}][\p{L}\p{M}\d_'₀-₉]*$/u.test(s)
}

// The checked fact must have the same free variables as the source binder.
// In particular a dependent product and its two orders must use the same family.
function sourceType(e: Expr, facts: Facts): string | undefined {
  if (e.kind === "ref" && (e.binding?.name === e.name || builtin(e, "Prop") || builtin(e, "Type")))
    return e.name
  if (e.kind === "raw") {
    if (same(e.tokens, ["Type", "*"])) return "Type*"
    const [x, , y] = e.tokens
    if (name(x) && name(y) && same(e.tokens, [x, "≃o", y])) return `${x} ≃o ${y}`
  }
  if (e.kind === "apply" && e.args.length === 1) {
    const [arg] = e.args
    const head = e.head.name
    if (arg.kind !== "ref" || !name(arg.name) || e.head.binding || e.head.ambiguous) return
    if (builtin(e.head, "Type")) return `Type ${arg.name}`
    if ((builtin(e.head, head) || head === "IsAtom") && arg.binding?.name === arg.name)
      return `${head} ${arg.name}`
  }
  if (e.kind === "binary" && ["≤", "≠", "→"].includes(e.op)) {
    const left = sourceType(e.left, facts)
    const right = sourceType(e.right, facts)
    if (left && right) return `${left} ${e.op} ${right}`
  }
  if (e.kind !== "binder" || e.op !== "∀" || e.variable.type || e.body.kind !== "apply") return
  const body = e.body
  const point = body.head.binding ? body : body.args[0]
  if (body.args.length !== 1 || point?.kind !== "apply" || point.args.length !== 1) return
  const family = point.head.binding?.name
  const [arg] = point.args
  const i = e.variable.name
  if (!family || !name(i) || facts.has(i) || arg.kind !== "ref" || arg.binding !== e.variable)
    return
  const index = facts.get(family)?.match(/^(\S+) → Type(?: |$)/)?.[1]
  if (!index || (point !== body && !builtin(body.head, body.head.name))) return
  const value = point === body ? `${family} ${i}` : `${body.head.name} (${family} ${i})`
  return `(${i} : ${index}) → ${value}`
}

function context(d: Declaration, facts: Facts) {
  const stmt = declaration(d)
  if (stmt?.content.kind !== "claim" || stmt.bindings.length !== facts.size) return
  const pending = new Map(facts)
  const orders = new Set<string>()
  for (const b of stmt.bindings) {
    const type = b.type && sourceType(b.type, facts)
    if (!type) return
    const key = b.name || [...pending].find(([, value]) => value === type)?.[0]
    if (!key) return
    const actual = pending.get(key)
    if (!actual || (type === "Type*" ? !/^Type(?: \S+)?$/.test(actual) : type !== actual)) return
    pending.delete(key)
    if (b.instance) {
      const carrier = type.match(/^\(\S+ : (\S+)\) → /)?.[1] ?? type.split(" ")[1]
      if (!/^Type(?: |$)/.test(facts.get(carrier) ?? "") || orders.has(type)) return
      orders.add(type)
    }
  }
  return orders
}

// Check the receiver as well as the field: Lean highlights only the suffix
// of a projection. A local name in a simp list has no constant reference.
function rules(t: Trace, ...items: (string | [string, string])[]) {
  const refs = [...(t.provenance?.references ?? [])]
  if (!items.length) return t.step.text === "simp" && !refs.length
  const list = t.step.text.match(/^simp(?:\s+only)?\s*\[([^\]]+)\]$/)?.[1]
  if (!list) return false
  const actual = list.split(",").map((s) => s.trim().replace(/^←\s*/, ""))
  if (actual.length !== items.length) return false
  function use(text: string, name: string) {
    const i = refs.findIndex((ref) => ref.text === text && ref.name === name)
    if (i < 0) return false
    refs.splice(i, 1)
    return true
  }
  for (const item of items) {
    const [token, canonical] = typeof item === "string" ? [item, item] : item
    if (!actual.includes(token)) return false
    const [term] = token.split(" ")
    const [head, ...fields] = term.split(".")
    if (!t.before.facts.has(head)) {
      if (!use(term, canonical)) return false
    } else if (!fields.length) {
      if (canonical) return false
    } else {
      if (fields.length === 2 && !use(fields[0], "OrderIso.surjective")) return false
      if (!use(fields[fields.length - 1], canonical)) return false
    }
  }
  return !refs.length
}

function imported(d: Declaration, facts: Facts, key: string) {
  return !facts.has(key.split(".")[0]) && !ambiguousName(d, key) && !resolveName(d, key)
}

// A root declaration in this file can have exactly the expected Lean name.
// Check its sole field, including the direction of every comparison.
function atomicClass(
  d: Declaration,
  facts: Facts,
  key: "IsAtomic" | "IsStronglyAtomic" | "IsStronglyCoatomic",
) {
  if (facts.has(key) || ambiguousName(d, key)) return false
  const cls = resolveName(d, key)
  if (!cls) return true
  if (
    cls.namespace ||
    cls.name !== key ||
    cls.kind !== "class" ||
    cls.conclusion !== "Prop" ||
    cls.parents?.length ||
    cls.fields?.length !== 1 ||
    cls.context.some(shadowing)
  )
    return false
  const [carrier, ...parameters] = declaration(cls)?.bindings ?? []
  const type = carrier?.name
  if (
    !carrier?.explicit ||
    !name(type) ||
    !carrier.type ||
    !["Type", "Type*"].includes(sourceType(carrier.type, facts) ?? "")
  )
    return false
  const instances = parameters.map((b) => b.instance && b.type && sourceType(b.type, facts))
  const field = parts(cls.fields[0].type)
  if (key === "IsAtomic") {
    const b = field[1]
    const a = field[10]
    return (
      instances.at(-1) === `OrderBot ${type}` &&
      (instances.length === 1 ||
        (instances.length === 2 && instances[0] === `PartialOrder ${type}`)) &&
      !parameters.some((b) => b.name === "IsAtom") &&
      standardAtom(cls, facts) &&
      resolveName(cls, "IsAtom") === resolveName(d, "IsAtom") &&
      name(a) &&
      name(b) &&
      new Set([type, a, b, "IsAtom"]).size === 4 &&
      same(field, parts(`∀ ${b} : ${type}, ${b} = ⊥ ∨ ∃ ${a} : ${type}, IsAtom ${a} ∧ ${a} ≤ ${b}`))
    )
  }
  const binder = field[1]
  if (
    typeof binder !== "object" ||
    instances.length !== 1 ||
    instances[0] !== `Preorder ${type}` ||
    !imported(cls, facts, "CovBy")
  )
    return false
  const [a, b] = binder.args
  const x = field[8]
  if (!name(a) || !name(b) || !name(x) || new Set([type, a, b, x]).size !== 4) return false
  const body =
    key === "IsStronglyAtomic"
      ? `${a} < ${b} → ∃ ${x}, ${a} ⋖ ${x} ∧ ${x} ≤ ${b}`
      : `${b} < ${a} → ∃ ${x}, ${x} ⋖ ${a} ∧ ${b} ≤ ${x}`
  return same(field, parts(`∀ (${a} ${b} : ${type}), ${body}`))
}

function argument(t: Trace, d: Declaration, orders: Set<string>): Block[] | undefined {
  const source = d.conclusion
  if (!source) return
  const { facts, target } = t.before
  const goal = parts(target)
  const claim = (stated: string, checked = stated) =>
    same(parts(source), parts(stated)) && same(goal, parts(checked))
  const fact = (type: string) => [...facts].find(([, value]) => value === type)?.[0]
  const [head, a, b] = goal
  if (head === "Disjoint" && name(a) && name(b) && a !== b && symbol(t, head)) {
    const type = facts.get(a)
    const ha = fact(`IsAtom ${a}`)
    const hb = fact(`IsAtom ${b}`)
    const ne = fact(`${a} ≠ ${b}`)
    if (
      !type ||
      facts.get(b) !== type ||
      !orders.has(`SemilatticeInf ${type}`) ||
      !orders.has(`OrderBot ${type}`) ||
      orders.size !== 2 ||
      !ha ||
      !hb ||
      !ne ||
      !claim(`Disjoint ${a} ${b}`) ||
      !rules(
        t,
        [`${ha}.not_le_iff_disjoint`, "IsAtom.not_le_iff_disjoint"],
        [`${hb}.le_iff`, "IsAtom.le_iff"],
        [ne, ""],
        [`${ha}.ne_bot`, "IsAtom.ne_bot"],
      )
    )
      return
    return [
      paragraph`Consider a common lower bound of ${render([a])} and ${render([b])}. If it is not the least element, it cannot lie strictly below either atom. It must therefore equal both, contradicting ${render([a, "≠", b])}. Thus the only common lower bound is the least element.`,
    ]
  }
  if (head === "IsAtomic" && name(a) && name(goal[4])) {
    const other = goal[4]
    const f = fact(`${a} ≃o ${other}`)
    if (
      !f ||
      a === other ||
      orders.size !== 4 ||
      ![a, other].every((x) => orders.has(`PartialOrder ${x}`) && orders.has(`OrderBot ${x}`)) ||
      !claim(`IsAtomic ${a} ↔ IsAtomic ${other}`) ||
      !symbol(t, head) ||
      !atomicClass(d, facts, head) ||
      !imported(d, facts, "isAtomic_iff") ||
      !imported(d, facts, "OrderIso") ||
      t.provenance?.symbols?.filter((s) => s.text === head).length !== 2 ||
      !rules(
        t,
        "isAtomic_iff",
        [`${f}.surjective.forall`, "Function.Surjective.forall"],
        [`${f}.surjective.exists`, "Function.Surjective.exists"],
        [`map_bot ${f}`, "OrderIso.map_bot"],
        [`${f}.eq_iff_eq`, "RelIso.eq_iff_eq"],
        [`${f}.le_iff_le`, "OrderIso.le_iff_le"],
        [`${f}.isAtom_iff`, "OrderIso.isAtom_iff"],
      )
    )
      return
    return [
      paragraph`The order isomorphism ${render([f])} preserves and reflects the least element and strict inequalities. It therefore carries atoms to atoms in both directions: any element strictly below an image pulls back to one strictly below the original atom.`,
      paragraph`Suppose ${render([a])} is atomic. Pull any element of ${render([other])} other than its least element back along ${render([f])}. An atom below the preimage maps to an atom below the chosen element. Applying the same argument to the inverse proves the converse.`,
    ]
  }
  if (head === "IsStronglyAtomic" && name(goal[4])) {
    const type = goal[4]
    if (
      orders.size !== 1 ||
      !orders.has(`Preorder ${type}`) ||
      facts.has(`${type}ᵒᵈ`) ||
      !claim(`IsStronglyAtomic ${type}ᵒᵈ ↔ IsStronglyCoatomic ${type}`) ||
      !symbol(t, head) ||
      !symbol(t, "IsStronglyCoatomic") ||
      !atomicClass(d, facts, head) ||
      !atomicClass(d, facts, "IsStronglyCoatomic") ||
      !imported(d, facts, "OrderDual") ||
      !imported(d, facts, "isStronglyAtomic_iff") ||
      !imported(d, facts, "isStronglyCoatomic_iff") ||
      !rules(t, "isStronglyAtomic_iff", "isStronglyCoatomic_iff")
    )
      return
    return [
      paragraph`In the dual order, strong atomicity asks for a cover of the lower endpoint inside each interval whose endpoints are strictly ordered. Reversing the order exchanges the endpoints and reverses covers, since it preserves the absence of intermediate elements. The same witness is therefore an immediate predecessor of the upper endpoint in ${render([type])}, exactly the condition for strong coatomicity. Reversing the order again gives the converse.`,
    ]
  }
  if (name(head) && goal[2] === "sSup" && name(goal[3]) && name(goal[6])) {
    const s = goal[3]
    const x = goal[6]
    const ha = fact(`IsAtom ${head}`)
    const type = facts.get(head)
    if (
      !ha ||
      !type ||
      orders.size !== 1 ||
      !orders.has(`Frame ${type}`) ||
      facts.get(s) !== `Set ${type}` ||
      facts.has(x) ||
      !claim(`${head} ≤ sSup ${s} ↔ ∃ ${x} ∈ ${s}, ${head} ≤ ${x}`) ||
      !symbol(t, "sSup", "SupSet.sSup") ||
      !rules(t, "sSup_eq_iSup'", [`${ha}.le_iSup`, "IsAtom.le_iSup"])
    )
      return
    return [
      paragraph`Suppose ${render([head])} lies below the supremum of ${render([s])} but below no member. Its meet with each member is then strictly below the atom, hence is the least element. In a frame, meet distributes over arbitrary joins. So its meet with the supremum is also the least element, contradicting the fact that this meet equals the atom.`,
      paragraph`Conversely, if ${render([head, "≤", x])} for some ${render([x, "∈", s])}, the supremum bounds ${render([x])} and hence also ${render([head])}.`,
    ]
  }
  if ((head === "IsAtom" || head === "IsCoatom") && name(a) && facts.get(a) === "Prop") {
    const atom = head === "IsAtom"
    if (
      !symbol(t, head) ||
      facts.size !== 1 ||
      !rules(t) ||
      !claim(`${head} ${a} ↔ ${atom ? "" : "¬"}${a}`)
    )
      return
    return [
      paragraph`By excluded middle and propositional extensionality, each proposition equals either false or true. In the implication order, false is least and true is greatest.`,
      atom
        ? paragraph`An atom must differ from false, so ${render([a])} holds. Conversely, if ${render([a])} holds, the only truth value strictly below it is false.`
        : paragraph`A coatom must differ from true, so ${render([a])} is false. Conversely, if ${render([a])} is false, the only truth value strictly above it is true.`,
    ]
  }
  if (!symbol(t, "IsAtom")) return
  if (head === "IsAtom" && name(a)) return product(t, a, orders, claim)
  if (a === "⋖" && name(head) && name(b)) {
    const type = facts.get(head)
    const h = fact(`${head} ≤ ${b}`)
    if (
      !type ||
      facts.get(b) !== type ||
      head === b ||
      !h ||
      orders.size !== 1 ||
      !orders.has(`PartialOrder ${type}`) ||
      !symbol(t, "Set.Ici") ||
      !rules(t) ||
      !claim(
        `${head} ⋖ ${b} ↔ IsAtom (⟨${b}, ${h}⟩ : Set.Ici ${head})`,
        `${head} ⋖ ${b} ↔ IsAtom ⟨${b}, ${h}⟩`,
      )
    )
      return
    return [
      paragraph`By ${render([head, "≤", b])}, ${render([b])} belongs to the upper interval with least element ${render([head])}. To be an atom there it must differ from this least element and have no other element strictly below it. These conditions say precisely that ${render([head, "<", b])} and that nothing lies strictly between the two endpoints.`,
    ]
  }
  const x = goal.at(-1)
  if (!name(x)) return
  const type = facts.get(x)
  if (
    !type ||
    orders.size !== 2 ||
    !orders.has(`PartialOrder ${type}`) ||
    !orders.has(`OrderBot ${type}`)
  )
    return
  const lower =
    claim(`Iio ${x} = {⊥} ↔ IsAtom ${x}`) &&
    symbol(t, "Iio", "Set.Iio") &&
    rules(t, "IsAtom", "superset_antisymm_iff", "bot_lt_iff_ne_bot")
  const cover =
    claim(`⊥ ⋖ ${x} ↔ IsAtom ${x}`) &&
    rules(t, "CovBy", "IsAtom", "bot_lt_iff_ne_bot", "not_imp_not")
  if (!lower && !cover) return
  return [
    paragraph`Since ${render(["⊥"])} is least, ${render([x, "≠", "⊥"])} is equivalent to ${render(["⊥", "<", x])}. Every element strictly below ${render([x])} other than the least would then lie strictly between them. Thus being an atom means that the least element lies strictly below ${render([x])} and is the only such element.`,
    lower
      ? paragraph`This gives both inclusions: the strict lower interval contains ${render(["⊥"])} and contains nothing else.`
      : paragraph`Equivalently, the endpoints are strictly ordered with no intermediate element, which is the definition of a cover.`,
  ]
}

function product(
  t: Trace,
  f: string,
  orders: Set<string>,
  claim: (source: string, checked?: string) => boolean,
): Block[] | undefined {
  const { facts, target } = t.before
  const family = facts.get(f)?.match(/^\((\S+) : (\S+)\) → (\S+) (\S+)$/)
  if (!family || t.provenance?.symbols?.filter((s) => s.text === "IsAtom").length !== 2) return
  const [, k, index, p, arg] = family
  const goal = parts(target)
  const i = goal[4]
  const shadows = (x: string) =>
    facts.has(x) || t.provenance?.symbols?.some((s) => s.text.split(".")[0] === x)
  if (
    !name(i) ||
    shadows(i) ||
    k !== arg ||
    !facts.get(p)?.startsWith(`${index} → Type`) ||
    !["PartialOrder", "OrderBot"].every((op) => orders.has(`(${k} : ${index}) → ${op} (${p} ${k})`))
  )
    return
  const prefix = `IsAtom ${f} ↔ ∃ ${i}`
  const a = goal[5]
  if (name(a)) {
    if (
      shadows(a) ||
      i === a ||
      orders.size !== 3 ||
      !orders.has(`DecidableEq ${index}`) ||
      !symbol(t, "Function.update") ||
      !claim(`${prefix} ${a}, IsAtom ${a} ∧ ${f} = Function.update ⊥ ${i} ${a}`) ||
      !rules(t, "bot_covBy_iff", ["covBy_iff_exists_right_eq", "Pi.covBy_iff_exists_right_eq"])
    )
      return
  } else {
    const binder = goal.find((x) => typeof x === "object" && x.args.includes(":"))
    if (typeof binder !== "object") return
    const j = binder.args[0]
    if (!name(j) || shadows(j) || i === j || orders.size !== 2) return
    const form = (v: string) =>
      `${prefix}, IsAtom (${f} ${i}) ∧ ∀ ${v}, ${j} ≠ ${i} → ${f} ${j} = ⊥`
    if (
      !claim(form(j), form(`(${j} : ${index})`)) ||
      !rules(t, "bot_covBy_iff", "Pi.covBy_iff", ["bot_apply", "Pi.bot_apply"], "eq_comm")
    )
      return
  }
  const blocks = [
    paragraph`An atom covers the least element, here the function taking the least value at every coordinate. A cover in a pointwise order changes exactly one coordinate: changing just one of two differing coordinates would give an intermediate function. At that coordinate the new value must cover the old one, since any intermediate value would also give an intermediate function.`,
    paragraph`Thus ${render([f])} takes an atomic value at one index ${render([i])} and the least value everywhere else. Conversely, any function between these two functions must agree with both off that index, and has no intermediate value available there. Hence this change gives a cover.`,
  ]
  if (name(a))
    blocks.push(
      paragraph`Updating the least function at ${render([i])} with that atomic value ${render([a])} expresses exactly this single change.`,
    )
  return blocks
}

const shadowing = (s: string) => /\b(?:notation|infix[lr]?|prefix|postfix|renaming)\b/.test(s)

export function standardAtom(d: Declaration, facts: Facts) {
  if (facts.has("IsAtom") || ambiguousName(d, "IsAtom") || d.context.some(shadowing)) return false
  const atom = resolveName(d, "IsAtom")
  if (!atom) return true
  if (
    atom.namespace ||
    atom.kind !== "def" ||
    atom.conclusion !== "Prop" ||
    atom.context.some(shadowing)
  )
    return false
  try {
    const arg = declaration(atom)?.bindings.find((b) => b.explicit)?.name
    const lower = parts(atom.body)[5]
    return (
      !!arg &&
      name(lower) &&
      arg !== lower &&
      same(parts(atom.body), parts(`${arg} ≠ ⊥ ∧ ∀ ${lower}, ${lower} < ${arg} → ${lower} = ⊥`))
    )
  } catch {
    return false
  }
}

export function atomArgument(t: Trace, d: Declaration): Block[] | undefined {
  if (
    !/^simp\b/.test(t.step.text) ||
    !t.provenance?.symbols?.length ||
    !matchesProof(d, [t]) ||
    t.before.branch ||
    t.provenance?.kind !== "tactic" ||
    t.provenance.target !== "goal" ||
    t.provenance.branches?.length ||
    !standardAtom(d, t.before.facts) ||
    !imported(d, t.before.facts, "IsCoatom") ||
    !imported(d, t.before.facts, "CovBy") ||
    t.provenance.symbols.some(
      ({ text, name }) =>
        !["IsAtom", "IsStronglyAtomic", "IsStronglyCoatomic", "IsAtomic"].includes(name) &&
        (!imported(d, t.before.facts, text) || !imported(d, t.before.facts, name)),
    )
  )
    return
  try {
    const orders = context(d, t.before.facts)
    if (orders) return argument(t, d, orders)
  } catch {
    return
  }
}

import {
  type Binding,
  builtin,
  context,
  declaration,
  definesAtom,
  type Expr,
  effectiveDomain,
  equalValues,
  exampleFunction,
  expandAlias,
  expression,
  fresh,
  isCondition,
  minimizer,
  monotonicity,
  nonemptyReceiver,
  refers,
  resolvedDefinition,
  type Statement,
} from "./declarations.ts"
import { finiteResult, structuralStatement } from "./equations.ts"
import { customOperator, type Part, parts, readingOperand, render } from "./math.ts"
import type { Block } from "./paper.ts"
import type { Phrase, PremiseType, Readings } from "./reading-uses.ts"
import { type Declaration, hasInstanceCommands } from "./source.ts"

const tex = String.raw
const symbol = (s: string) => render([s])
const math = (math: string) => ({ math })
function paragraph(strings: TemplateStringsArray, ...values: string[]): Block {
  const runs: Run[] = []
  strings.forEach((s, i) => {
    if (s) runs.push(s)
    if (i < values.length) runs.push(math(values[i]))
  })
  return { paragraph: runs }
}

// Use the rendered expression, not the source signature: fields and expanded
// aliases can introduce binders that never occur in the signature.
function reserveNames(e: Expr, used: Set<string>, qualified = false) {
  function token(p: Part) {
    if (typeof p === "string") used.add(qualified ? p : p.split(".")[0])
    else p.args.forEach(token)
  }
  switch (e.kind) {
    case "raw":
      e.tokens.forEach(token)
      break
    case "singleton":
      reserveNames(e.element, used, qualified)
      break
    case "ref":
      token(e.binding?.name ?? e.receiver?.name ?? e.name)
      break
    case "apply":
      reserveNames(e.head, used, qualified)
      for (const arg of e.args) reserveNames(arg, used, qualified)
      break
    case "binary":
      reserveNames(e.left, used, qualified)
      reserveNames(e.right, used, qualified)
      break
    case "binder":
      used.add(e.variable.name)
      if (e.variable.type) reserveNames(e.variable.type, used, qualified)
      reserveNames(e.body, used, qualified)
  }
}
function argmin(f: string, s: string, x: string) {
  return tex`\underset{${x}\in ${s}}{\operatorname{argmin}}\,${f}(${x})`
}
function universe(e: Expr) {
  if (e.kind === "raw") return e.tokens[0] === "Type" || e.tokens[0] === "Sort"
  const head = e.kind === "apply" ? e.head : e
  return builtin(head, "Type") || builtin(head, "Sort")
}

// Compare the actual domains, not their printed names. Unsupported types and
// projections do not establish that two terms are in the same order.
function sameDomain(a?: Expr, b?: Expr) {
  if (a?.kind !== "ref" || b?.kind !== "ref" || a.ambiguous || b.ambiguous) return false
  if (a.binding || b.binding) return a.binding === b.binding
  return a.name === b.name && a.definition === b.definition
}

function bounds(e: Expr) {
  if (e.kind !== "apply" || e.args.length !== 1) return
  if (builtin(e.head, "upperBounds")) return "upper"
  if (builtin(e.head, "lowerBounds")) return "lower"
}

function hasClass(stmt: Statement, domain: Expr, ...classes: string[]) {
  return stmt.bindings.some(
    ({ instance, type }) =>
      instance &&
      type?.kind === "apply" &&
      type.args.length === 1 &&
      sameDomain(domain, type.args[0]) &&
      classes.some((name) => builtin(type.head, name)),
  )
}

const extrema = new Map(
  Object.entries({
    IsGreatest: "a greatest element",
    IsLeast: "a least element",
    IsLUB: "a least upper bound",
    IsGLB: "a greatest lower bound",
  }),
)
const properties = new Map(
  Object.entries({
    BddAbove: "bounded above",
    BddBelow: "bounded below",
    IsCofinal: "cofinal",
    IsCoinitial: "coinitial",
    IsCompact: "compact",
    IsClosed: "closed",
  }),
)
const regularity = new Map(
  Object.entries({
    ContinuousOn: "continuous",
    LowerSemicontinuousOn: "lower semicontinuous",
    UpperSemicontinuousOn: "upper semicontinuous",
  }),
)

// Only the notation below is constructed here. All source atoms, including
// names, and all expressions outside our fragment go through the math renderer.
function formatter(stmt: Statement) {
  const used = new Set(stmt.bindings.map((b) => b.name))
  const inferred = new Map<Binding, Expr>()

  function pointType(e: Expr): Expr | undefined {
    if (e.kind === "binary" && e.op === ":") return e.right
    if (e.kind !== "ref" || !e.binding || e.binding.notation) return
    if (!e.binding.type) return inferred.get(e.binding)
    return e.binding.restricted ? setDomain(e.binding.type) : e.binding.type
  }

  // Only resolve the short interval notation when Set is explicitly open.
  const openSet =
    stmt.source.context.some(
      (s) => /^open (?:\w+ )*Set(?: \w+)*$/.test(s) && !/\b(?:scoped|hiding|renaming)\b/.test(s),
    ) &&
    !/\b(?:Finset|Multiset)\b/.test(stmt.source.namespace ?? "") &&
    !stmt.source.context.some((s) => /^open .*\b(?:Finset|Multiset)\b/.test(s))
  function interval(e: Expr) {
    if (e.kind !== "apply" || !builtin(e.head, e.head.name)) return
    const [, ns, notation] = /^(Set\.)?(I[co][co])$/.exec(e.head.name) ?? []
    if (!notation || (!ns && !openSet) || e.args.length !== 2) return
    const domain = pointType(e.args[0])
    if (domain && sameDomain(domain, pointType(e.args[1]))) return { domain, notation }
  }

  function setDomain(e: Expr): Expr | undefined {
    if (e.kind === "apply") return bounds(e) ? setDomain(e.args[0]) : interval(e)?.domain
    if (e.kind === "binder" && e.op === "setOf") {
      const { variable, body } = e
      if (variable.type) return variable.restricted ? setDomain(variable.type) : variable.type
      const first = body.kind === "binary" && body.op === "∧" ? body.left : body
      if (first.kind === "binary" && first.op === "∈" && refers(first.left, variable))
        return setDomain(first.right)
    }
    const type = pointType(e)
    if (type?.kind === "apply" && builtin(type.head, "Set") && type.args.length === 1)
      return type.args[0]
  }

  function predicate(e: Extract<Expr, { kind: "apply" }>, [f, s, x]: string[], target?: Statement) {
    const { head, args } = e
    const domain = setDomain(args[0])
    if (domain && builtin(head, head.name)) {
      const property = properties.get(head.name)
      if (property && args.length === 1) return tex`${f} \text{ is ${property}}`
      const extremum = extrema.get(head.name)
      if (extremum && args.length === 2 && sameDomain(domain, pointType(args[1])))
        return tex`${s} \text{ is ${extremum} of } ${f}`
      if (
        (builtin(head, "IsCofinalFor") || builtin(head, "IsCoinitialFor")) &&
        args.length === 2 &&
        sameDomain(domain, setDomain(args[1]))
      ) {
        const a = symbol(fresh("a", used))
        const b = symbol(fresh("b", used))
        const op = head.name === "IsCofinalFor" ? "\\le" : "\\ge"
        return tex`\forall ${a}\in ${f},\,\exists ${b}\in ${s},\, ${a} ${op} ${b}`
      }
    }
    const order = pointType(args[0])
    if (
      order &&
      (head.name === "IsAtom" ||
        head.name === "IsCoatom" ||
        builtin(head, "Disjoint") ||
        builtin(head, "Codisjoint"))
    ) {
      const dual = head.name === "IsCoatom" || head.name === "Codisjoint"
      const complete = hasClass(stmt, order, "CompleteLattice", "BooleanAlgebra")
      const bounded =
        complete || hasClass(stmt, order, "BoundedOrder", dual ? "OrderTop" : "OrderBot")
      if (
        bounded &&
        args.length === 1 &&
        (builtin(head, "IsAtom") ||
          builtin(head, "IsCoatom") ||
          (head.name === "IsAtom" && definesAtom(target)))
      )
        return tex`${f} \text{ is ${dual ? "a coatom" : "an atom"}}`
      // The order used by Disjoint must come from the lattice, not from a
      // competing instance. Allow the lattice alone or with its required bound.
      if (
        bounded &&
        args.length === 2 &&
        (builtin(head, "Disjoint") || builtin(head, "Codisjoint")) &&
        sameDomain(order, pointType(args[1])) &&
        !hasInstanceCommands(stmt.source) &&
        !stmt.source.context.some((entry) => /^omit\b/.test(entry)) &&
        stmt.bindings.filter((b) => b.instance).length === (complete ? 1 : 2) &&
        (complete ||
          hasClass(
            stmt,
            order,
            "Lattice",
            "DistribLattice",
            dual ? "SemilatticeSup" : "SemilatticeInf",
          ))
      )
        return dual ? tex`${f} \sqcup ${s} = \top` : tex`${f} \sqcap ${s} = \bot`
    }
    const fn = args[0].kind === "ref" && args[0].binding?.type
    if (fn && fn.kind === "binary" && ["→", "->"].includes(fn.op) && builtin(head, head.name)) {
      const property = regularity.get(head.name)
      if (property && args.length === 2 && sameDomain(fn.left, setDomain(args[1])))
        return tex`${f} \text{ is ${property} on } ${s}`
      // Local comparisons need not imply membership in the constraint set.
      const on = builtin(head, "IsLocalMinOn") || builtin(head, "IsLocalMaxOn")
      if (
        (on || builtin(head, "IsLocalMin") || builtin(head, "IsLocalMax")) &&
        args.length === (on ? 3 : 2) &&
        (!on || sameDomain(fn.left, setDomain(args[1])))
      ) {
        const point = args[on ? 2 : 1]
        if (sameDomain(fn.left, pointType(point))) {
          const y = symbol(fresh("y", used))
          const a = on ? x : s
          const op = builtin(head, "IsLocalMin") || builtin(head, "IsLocalMinOn") ? "\\le" : "\\ge"
          const where = on ? tex`${y}\in ${s}` : y
          return tex`${f}(${a}) ${op} ${f}(${y})\ \text{for all } ${where} \text{ near } ${a}`
        }
      }
    }
  }

  function show(e: Expr, nested = false): string {
    const group = (text: string) => (nested ? `(${text})` : text)
    if (e.kind === "raw") return render(e.grouped ? [{ open: "(", args: e.tokens }] : e.tokens)
    if (e.kind === "singleton") return tex`\{${show(e.element)}\}`
    if (e.kind === "ref") {
      if (builtin(e, "EReal")) return "\\overline{\\mathbb{R}}"
      if (builtin(e, "Set.univ")) return "\\text{the whole space}"
      const set = nonemptyReceiver(e)
      if (set) return group(`${symbol(set.name)} \\ne \\emptyset`)
      if (e.receiver) return symbol(e.receiver.name + e.name.slice(e.name.indexOf(".")))
      return symbol(e.binding?.name ?? e.name)
    }
    if (e.kind === "binary") {
      const bound = bounds(e.right)
      if (
        e.op === "∈" &&
        bound &&
        e.right.kind === "apply" &&
        sameDomain(pointType(e.left), setDomain(e.right))
      ) {
        const description = bound === "upper" ? "an upper" : "a lower"
        return group(
          tex`${show(e.left)} \text{ is ${description} bound of } ${show(e.right.args[0])}`,
        )
      }
      const op = e.op === "→" && isCondition(e.left) ? "\\Rightarrow" : symbol(e.op)
      const join = (x: Expr) =>
        show(
          x,
          // Applications and projections can expand into quantified propositions.
          x.kind !== "binary" ||
            !["→", "->", "↔", "<->", "∧", "∨"].includes(e.op) ||
            !["=", "≤", "≥", "<", ">", "≠", "∈"].includes(x.op),
        )
      return group(`${join(e.left)} ${op} ${join(e.right)}`)
    }
    if (e.kind === "binder") {
      let index = quantified(e.variable, show)
      let body = e.body
      if (
        e.op === "∀" &&
        !e.variable.type &&
        body.kind === "binary" &&
        ["→", "->"].includes(body.op) &&
        body.left.kind === "binary" &&
        body.left.op === "∈" &&
        refers(body.left.left, e.variable)
      ) {
        const domain = setDomain(body.left.right)
        if (domain) inferred.set(e.variable, domain)
        index = `${index} \\in ${show(body.left.right)}`
        body = body.right
      }
      if (e.op === "setOf") {
        const domain = setDomain(e)
        if (domain) inferred.set(e.variable, domain)
        return tex`\left\{${index}\mid ${show(body)}\right\}`
      }
      if (e.op === "⨅" || e.op === "⨆")
        return `${e.op === "⨅" ? "\\inf" : "\\sup"}_{${index}} ${show(body)}`
      if (e.op === "fun") return group(`${index} \\mapsto ${show(body)}`)
      return group(tex`${symbol(e.op)} ${index},\, ${show(body)}`)
    }
    const { head, args } = e
    const names = args.map((x) => show(x))
    const [f, s, x] = names
    if (builtin(head, "EuclideanSpace") && args.length === 2 && builtin(args[0], "ℝ"))
      return tex`\mathbb{R}^{${s}}`
    if (builtin(head, "Set") && args.length === 1) return `\\mathcal{P}(${f})`
    if (builtin(head, "Set.Nonempty") && args.length === 1) return group(`${f} \\ne \\emptyset`)
    if ((builtin(head, "min") || builtin(head, "max")) && args.length === 2)
      return `${head.name === "min" ? "\\min" : "\\max"}\\{${f}, ${s}\\}`
    const range = interval(e)
    if (range)
      return `${range.notation[1] === "c" ? "[" : "("}${f}, ${s}${range.notation[2] === "c" ? "]" : ")"}`
    const bound = bounds(e)
    if (bound && setDomain(args[0])) return tex`\text{${bound} bounds}(${f})`
    const target = resolvedDefinition(e)
    const description = predicate(e, names, target)
    if (description) return group(description)
    const objective = args[0].kind === "ref" ? f : `(${f})`
    if ((builtin(head, "IsMinOn") || builtin(head, "IsMaxOn")) && args.length === 3) {
      const y = symbol(fresh("y", used))
      return group(
        tex`\forall ${y}\in ${s},\, ${objective}(${x}) ${head.name === "IsMinOn" ? "\\le" : "\\ge"} ${objective}(${y})`,
      )
    }
    if (target && args.length === 2 && minimizer(target)) {
      return argmin(objective, s, symbol(fresh("z", used)))
    }
    if (target && args.length === 1 && effectiveDomain(target)) return `\\operatorname{dom}(${f})`
    return `${show(head)}(${names.join(", ")})`
  }
  return (e: Expr) => {
    reserveNames(e, used)
    return show(e)
  }
}

type Format = ReturnType<typeof formatter>

function quantified(variable: Binding, show: Format): string {
  const name = symbol(variable.name)
  if (!variable.type) return name
  if (variable.restricted) return `${name} \\in ${show(variable.type)}`
  return typed(name, variable.type, show)
}

function knownDomain(type: Expr) {
  if (type.kind === "apply") return builtin(type.head, "ContinuousMap") || builtin(type.head, "Fin")
  if (type.kind !== "ref") return false
  if (type.binding?.type) {
    const t = type.binding.type
    return universe(t) || (type.binding.notation && t.kind === "apply" && builtin(t.head, "Set"))
  }
  return (
    builtin(type, type.name) &&
    /^(?:ℕ|ℤ|ℚ|ℝ|ℂ|ℝ≥0∞?|Nat|Int|Rat|Real|Complex|EReal|NNReal|ENNReal)$/.test(type.name)
  )
}

function typed(names: string, type: Expr, show: Format) {
  if (universe(type)) return `${names} \\text{ (a set)}`
  if (type.kind === "apply" && builtin(type.head, "Set") && type.args.length === 1)
    return `${names} \\subseteq ${show(type.args[0])}`
  // An unrecognized type can be a proposition. A type annotation is neutral;
  // membership would turn a proof parameter into an element of a set.
  return `${names} ${knownDomain(type) ? "\\in" : ":"} ${show(type)}`
}

const spaces = new Map(
  Object.entries({
    LinearOrder: "a linearly ordered set",
    PartialOrder: "a partially ordered set",
    Preorder: "a preordered set",
    SemilatticeInf: "a meet-semilattice",
    SemilatticeSup: "a join-semilattice",
    Lattice: "a lattice",
    DistribLattice: "a distributive lattice",
    CompleteLattice: "a complete lattice",
    BooleanAlgebra: "a Boolean algebra",
    TopologicalSpace: "a topological space",
    MetricSpace: "a metric space",
  }),
)
type Run = string | { math: string }
function joined(items: Run[][]): Run[] {
  const paragraph: Run[] = []
  for (const [i, item] of items.entries()) {
    if (i) paragraph.push(i === items.length - 1 ? (i === 1 ? " and " : ", and ") : ", ")
    paragraph.push(...item)
  }
  return paragraph
}
function list(intro: string, items: Run[][]): Block[] {
  return items.length ? [{ paragraph: [intro, ...joined(items), "."] }] : []
}
function phrase({ template, values, onUse }: Pick<Phrase, "template" | "values" | "onUse">): Run[] {
  function slot(name: string, operand = false) {
    const value = values.get(name)
    if (!value) throw Error("Unbound reading slot")
    const tex = readingOperand(value)
    if (!tex) throw Error("Unsupported reading operand")
    return operand && value.length > 1 ? `(${tex})` : tex
  }
  const result = template.map((part) => {
    if (typeof part === "string") return part
    if (part.kind === "slot") return math(slot(part.name))
    if (part.kind === "interval")
      return math(`${part.left}${slot(part.lo)}, ${slot(part.hi)}${part.right}`)
    return math(`${slot(part.left, true)} ${symbol(part.op)} ${slot(part.right, true)}`)
  })
  const last = result.at(-1)
  if (typeof last === "string") result[result.length - 1] = last.replace(/\.$/, "")
  onUse?.()
  return result
}

// Distinct Lean spellings can be identical in print, e.g. x_1 and x₁.
// Never introduce a reading that equates those names or captures a dependency.
function displayedNames(bindings: Binding[], phrases: (Phrase | undefined)[]) {
  const names = new Map<string, string>()
  function reserve(part: Part) {
    if (typeof part !== "string") return part.args.forEach(reserve)
    if (!part) return
    const tex = symbol(part)
    if (names.has(tex) && names.get(tex) !== part) throw Error("Ambiguous printed name")
    names.set(tex, part)
  }
  const bound = new Map(bindings.map((b) => [b.name, b]))
  const premises = new Map<Binding, PremiseType>()
  for (const name of bound.keys()) reserve(name)
  for (const p of phrases) {
    if (!p) continue
    for (const { key, type } of p.dependencies) {
      let binding: Binding | undefined
      if (typeof key === "string") binding = bound.get(key)
      else {
        const param = bound.get(key.parameter)
        const matches = bindings.filter(
          (b) =>
            b.instance &&
            b.type?.kind === "apply" &&
            builtin(b.type.head, key.className) &&
            b.type.args.length === 1 &&
            param &&
            refers(b.type.args[0], param),
        )
        if (matches.length !== 1) throw Error("Missing or ambiguous reading instance")
        binding = matches[0]
      }
      if (!binding) throw Error("Missing reading dependency")
      if (type) premises.set(binding, type)
    }
    for (const arg of p.values.values()) arg.forEach(reserve)
    if (p.missing) {
      // A local value can shadow a global type even with the *same* spelling.
      if (names.has(symbol(p.missing.domain))) throw Error("Ambiguous predicate domain")
      reserve(p.missing.domain)
    }
  }
  const types = new Set<string>()
  // The prefix of Nat.Prime is not a displayed variable named Nat competing with ℕ.
  for (const b of bindings) if (b.type) reserveNames(b.type, types, true)
  for (const name of types) reserve(name)
  return { names, premises }
}

// Unlike an ordinary statement, a #check reading introduces its own preamble.
// Give only confirmed core types special notation. Keep other applications
// as neutral type annotations, even if their short name looks familiar.
function premiseType(type: PremiseType, source?: Expr): string {
  if ("sort" in type) return symbol(type.sort)
  if ("nat" in type) return type.nat
  if ("add" in type) return `(${type.add.map((t) => premiseType(t)).join(" + ")})`
  if ("local" in type) {
    const name = readingOperand([type.local])
    if (!name) throw Error("Unsupported local name")
    return name
  }
  if (!type.args.length && ["Nat", "Int"].includes(type.name)) return symbol(type.name)
  const head = source?.kind === "apply" ? source.head : source
  const args = source?.kind === "apply" ? source.args : []
  if (
    head?.kind !== "ref" ||
    head.binding ||
    head.receiver ||
    !(head.name === type.name || type.name.endsWith(`.${head.name}`)) ||
    args.length !== type.args.length
  )
    throw Error("Unmatched premise type")
  const name = readingOperand([head.name])
  if (!name) throw Error("Unsupported premise name")
  if (!args.length) return name
  return `${name}(${type.args.map((arg, i) => premiseType(arg, args[i])).join(", ")})`
}

function checkedExpression(d: Declaration, reading: Phrase): Block[] {
  // Derive the preamble from supplied terms, not named-argument labels.
  // Check it against all of Lean's dependencies before replacing the formula.
  const { scope, needed } = context(d)
  const { missing } = reading
  const expressions = [...reading.values.values()].map((arg) => expression(arg, scope))
  const content = { kind: "claim", conclusion: expressions[0] } as const
  const bindings = needed(content)
  const { names: taken, premises } = displayedNames(bindings, [reading])
  const objects: Run[][] = []
  const conditions: Run[][] = []
  for (const b of bindings) {
    const type = premises.get(b)
    if (!type || b.notation) throw Error("Unverified premise")
    const value = premiseType(type, b.type)
    if (b.instance && !b.referenced) conditions.push([math(value)])
    else {
      const domain = "name" in type && !type.args.length && ["Nat", "Int"].includes(type.name)
      objects.push([math(`${symbol(b.name)} ${domain ? "\\in" : ":"} ${value}`)])
    }
  }
  const intro: Run[] = []
  if (missing) {
    // Only core types have a known mathematical interpretation by name.
    const domain = ["Nat", "Int"].includes(missing.domain)
      ? symbol(missing.domain)
      : readingOperand([missing.domain])
    if (!domain) throw Error("Unsupported predicate domain")
    let name = missing.name
    if (taken.has(symbol(name))) name = fresh("x'", new Set(taken.keys()))
    const values = new Map(reading.values)
    values.set(missing.name, [name])
    reading = { ...reading, values }
    intro.push(
      "The predicate on ",
      math(domain),
      " holds for ",
      math(symbol(name)),
      " exactly when ",
    )
  }
  return [
    ...list("Let ", objects),
    ...list("Suppose that ", conditions),
    { paragraph: [...intro, ...phrase(reading), "."] },
  ]
}

// A verified named application bypasses the ordinary assignment fallback.
// It does not verify any of the other names in the surrounding statement.
function neutralFormula(e: Expr): string {
  if (e.kind === "apply")
    return `${neutralFormula(e.head)}(${e.args.map(neutralFormula).join(", ")})`
  if (
    e.kind === "binary" &&
    ["=", "≠", "≤", "<", "≥", ">"].includes(e.op) &&
    e.left.kind !== "binary" &&
    e.right.kind !== "binary"
  )
    return `${neutralFormula(e.left)} ${symbol(e.op)} ${neutralFormula(e.right)}`
  // An independent, verified application may have no reading of its own.
  // Keep its named arguments in place instead of guessing a positional order.
  if (e.kind === "raw" && e.grouped && e.tokens[1] === ":=") {
    const label = readingOperand(e.tokens.slice(0, 1))
    const value = readingOperand(e.tokens.slice(2))
    if (label && value) return `${label} := ${value}`
  }
  if (e.kind !== "ref") throw Error("Unsupported surrounding formula")
  const name = e.receiver
    ? e.receiver.name + e.name.slice(e.name.indexOf("."))
    : (e.binding?.name ?? e.name)
  if (name === "Nat" || name === "Int") return tex`\text{${name}}`
  if (/^[\p{L}][\p{L}\d']*(?:\.[\p{L}][\p{L}\d']*)+$/u.test(name)) return tex`\text{${name}}`
  const label = readingOperand([name])
  if (!label) throw Error("Unsupported surrounding name")
  return label
}

function neutralType(name: string, type: Expr, domain?: string) {
  if ((domain === "Nat" || domain === "Int") && builtin(type, domain))
    return `${name} \\in ${symbol(domain)}`
  return `${name} : ${neutralFormula(type)}`
}

function background(
  stmt: Statement,
  show: Format,
  readings?: Readings,
  premises?: Map<Binding, PremiseType>,
) {
  const objects: Run[][] = []
  const conditions: Run[][] = []
  const instances = stmt.bindings.filter((b) => b.instance)
  const described = new Set<Binding>()
  const stated = new Set<Phrase | Expr>()
  for (const b of stmt.bindings) {
    if (!b.type) continue
    const type = b.type
    if (b.instance && b.name && b.referenced) {
      objects.push([math(`${symbol(b.name)} : ${show(type)}`)])
      continue
    }
    if (described.has(b)) continue
    if (b.notation) {
      objects.push([math(`${symbol(b.name)} := ${show(type)}`)])
      continue
    }
    const premise = readings?.hypotheses.get(b.name)
    if (premise) {
      if (b.referenced || stmt.content.kind === "definition")
        objects.push([math(symbol(b.name)), " be a proof that ", ...phrase(premise)])
      else if (!stated.has(premise)) {
        // Multiple binders may share the same occurrence of a hypothesis.
        stated.add(premise)
        conditions.push(phrase(premise))
      }
      continue
    }
    if (readings?.named) {
      const evidence = premises?.get(b)
      const domain = evidence && "name" in evidence ? evidence.name : undefined
      if (
        b.instance ||
        (readings.named.predicates.has(b.name) && !b.referenced && stmt.content.kind === "claim")
      ) {
        if (!stated.has(type)) conditions.push([math(show(type))])
        stated.add(type)
      } else objects.push([math(neutralType(symbol(b.name), type, domain))])
      continue
    }
    const order = monotonicity(type)
    if (b.instance || order || isCondition(type)) {
      const parameter =
        b.explicit && (stmt.content.kind === "definition" || stmt.content.kind === "equations")
      if (b.name && !b.instance && (b.referenced || parameter))
        objects.push([math(symbol(b.name)), " be a proof of ", math(show(type))])
      else if (order)
        conditions.push([
          math(show(order.fn)),
          order.increasing ? " is nondecreasing on " : " is nonincreasing on ",
          math(show(order.domain)),
        ])
      else if (!readings || !stated.has(type)) {
        stated.add(type)
        conditions.push([math(show(type))])
      }
      continue
    }
    if (universe(type)) {
      const classes = new Map<string, Binding>()
      for (const instance of instances) {
        const t = instance.type
        if (t?.kind !== "apply" || !builtin(t.head, t.head.name)) continue
        if (t.args.length === 1 && refers(t.args[0], b)) classes.set(t.head.name, instance)
        if (t.args.length === 2 && builtin(t.args[0], "ℝ") && refers(t.args[1], b))
          classes.set(`real ${t.head.name}`, instance)
      }
      const take = (name: string) => {
        const instance = classes.get(name)
        if (instance) described.add(instance)
        return !!instance
      }
      const phrase: Run[] = [math(symbol(b.name)), " be a set"]
      if (take("real InnerProductSpace")) {
        take("NormedAddCommGroup")
        phrase[1] = take("CompleteSpace")
          ? " be a real Hilbert space"
          : " be a real inner product space"
      } else if (take("real NormedSpace")) {
        take("NormedAddCommGroup")
        phrase[1] = " be a real normed space"
      } else if (take("LT")) phrase.push(" with a relation ", math("<"))
      else if (take("LE")) phrase.push(" with a relation ", math("\\le"))
      else
        for (const [name, kind] of spaces) {
          if (!take(name)) continue
          phrase[1] = ` be ${kind}`
          break
        }
      const bounded = take("BoundedOrder")
      const bottom = bounded || take("OrderBot")
      if (bottom) phrase.push(" with a least element ", math("\\bot"))
      if (bounded || take("OrderTop"))
        phrase.push(
          bottom ? " and a greatest element " : " with a greatest element ",
          math("\\top"),
        )
      objects.push(phrase)
    } else {
      const group = stmt.bindings.filter((x) => x.type === type)
      for (const x of group) described.add(x)
      const names = group.map((x) => symbol(x.name)).join(", ")
      if (builtin(type, "Prop"))
        objects.push([math(names), group.length === 1 ? " be a proposition" : " be propositions"])
      else if (
        type.kind === "binary" &&
        ["→", "->"].includes(type.op) &&
        builtin(type.right, "Prop")
      )
        objects.push([
          math(names),
          group.length === 1 ? " be a predicate on " : " be predicates on ",
          math(show(type.left)),
        ])
      else objects.push([math(typed(names, type, show))])
    }
  }
  return [...list("Let ", objects), ...list("Suppose that ", conditions)]
}

function definition(stmt: Statement, show: Format, readings?: Readings): Block[] {
  if (stmt.content.kind !== "definition") return []
  const { result, value } = stmt.content
  const parameters = stmt.bindings.filter((b) => b.explicit)
  const args = parameters.map((b) => symbol(b.name))
  const lhs = symbol(stmt.source.name) + (args.length ? `(${args.join(", ")})` : "")
  const declared = !result
    ? lhs
    : readings?.named
      ? neutralType(lhs, result, readings.body?.domain)
      : typed(lhs, result, show)
  if (readings?.own || readings?.body || readings?.named) {
    const { own, body } = readings
    const rhs = body ? phrase(body) : [math(show(value))]
    let description: Run[] = []
    if (own) {
      // Match the original telescope but use the same fresh names as the formula.
      const slots = own.target.parameters
      if (
        slots.length !== parameters.length ||
        parameters.some((b, i) => (b.originalName ?? b.name) !== slots[i])
      )
        throw Error("Unmatched definition parameters")
      const values = new Map(slots.map((name, i) => [name, [parameters[i].name]]))
      const words = phrase({ template: own.template, values })
      if (own.target.predicate)
        return [{ paragraph: ["We say that ", ...words, " if and only if ", ...rhs, "."] }]
      description = [", ", ...words, ","]
    }
    if (builtin(result, "Prop") || body?.predicate)
      return [{ paragraph: ["The condition ", math(lhs), " means that ", ...rhs, "."] }]
    return [{ paragraph: ["Define ", math(declared), ...description, " to be ", ...rhs, "."] }]
  }
  const minimum = minimizer(stmt)
  if (minimum) {
    const f = symbol(minimum.f.name)
    const s = symbol(minimum.set.name)
    const x = symbol(minimum.variable.name)
    const y = symbol(fresh("y", new Set([minimum.f.name, minimum.set.name, minimum.variable.name])))
    return [
      paragraph`The set of global minimizers of ${f} over ${s} is defined by`,
      {
        display: tex`${argmin(f, s, x)} := \left\{${x}\in ${s}\mid ${f}(${x})\le ${f}(${y})\ \text{for all }${y}\in ${s}\right\}.`,
      },
    ]
  }
  const domain = effectiveDomain(stmt)
  if (domain && value.kind === "binder") {
    const f = symbol(domain.name)
    const x = symbol(value.variable.name)
    return [
      paragraph`The effective domain of ${f} is`,
      { display: tex`\operatorname{dom}(${f}) := \{${x}\mid ${f}(${x})\ne +\infty\}.` },
    ]
  }
  if (value.kind === "binder" && value.op === "⨅" && result && builtin(result, "EReal")) {
    const rhs =
      value.body.kind === "binary" && value.body.op === ":" && builtin(value.body.right, "EReal")
        ? { ...value, body: value.body.left }
        : value
    return [
      paragraph`Define ${lhs} as the following infimum in the extended real line ${show(result)}:`,
      { display: `${lhs} := ${show(rhs)}.` },
    ]
  }
  const rhs = stmt.source.kind === "abbrev" ? expandAlias(stmt, value) : value
  if (builtin(result, "Prop"))
    return [paragraph`The condition ${lhs} means that`, { display: `${show(rhs)}.` }]
  return [paragraph`Define ${declared} by`, { display: `${lhs} := ${show(rhs)}.` }]
}

function record(stmt: Statement, show: Format): Block[] {
  if (stmt.content.kind !== "record") return []
  const { property, parents, fields } = stmt.content
  const name = symbol(stmt.source.name)
  const blocks: Block[] = [
    property
      ? paragraph`The condition ${name} has the following requirements.`
      : paragraph`We define ${name} as follows.`,
  ]
  for (const parent of parents)
    blocks.push(paragraph`The structure inherits the data and conditions of ${show(parent)}.`)
  const data: string[] = []
  function flush() {
    if (data.length) blocks.push(paragraph`The components include ${data.join(",\\quad ")}.`)
    data.length = 0
  }
  // Group only adjacent components: a later type can refer to a proof field.
  for (const { source, binding } of fields) {
    if (binding?.type && !property && !isCondition(binding.type)) {
      data.push(typed(symbol(binding.name), binding.type, show))
      continue
    }
    flush()
    if (!binding?.type) {
      blocks.push({ missing: source.position.line + 1, character: source.position.character })
      continue
    }
    const condition = binding.type
    if (binding.referenced) {
      blocks.push(paragraph`We require a proof ${symbol(binding.name)} of ${show(condition)}.`)
      continue
    }
    if (condition.kind === "binder" && condition.op === "∀") {
      const { variable, body } = condition
      const x = quantified(variable, show)
      if (body.kind === "binder" && body.op === "∃") {
        const y = quantified(body.variable, show)
        blocks.push(paragraph`For every ${x}, there is some ${y} such that ${show(body.body)}.`)
        continue
      }
      if (
        body.kind === "binary" &&
        body.op === "≠" &&
        builtin(body.right, "⊥") &&
        body.left.kind === "apply"
      ) {
        const type = body.left.head.binding?.type
        if (type?.kind === "binary" && builtin(type.right, "EReal")) {
          const constraint = `${show(body.left)} \\ne -\\infty`
          blocks.push(paragraph`For every ${x}, we require ${constraint}.`)
          continue
        }
      }
    }
    if (condition.kind === "apply" && builtin(condition.head, "Set.Nonempty")) {
      const target = resolvedDefinition(condition.args[0])
      if (target && effectiveDomain(target)) {
        blocks.push(paragraph`The effective domain must be nonempty: ${show(condition)}.`)
        continue
      }
    }
    blocks.push(paragraph`We require ${show(condition)}.`)
  }
  flush()
  return blocks.length > 1 ? blocks : []
}

function applied(name: string, args: string[]) {
  return symbol(name) + (args.length ? `(${args.join(", ")})` : "")
}

function structural(stmt: Statement, show: Format): Block[] {
  const { content, source } = stmt
  const blocks: Block[] = []
  const names = (bindings: Binding[]) => bindings.map((b) => symbol(b.name))
  if (content.kind === "inductive") {
    const type = applied(source.name, names(content.parameters))
    blocks.push(paragraph`The elements of ${type} are built inductively as follows.`)
    function recursive({ type }: { type: Expr }) {
      const head = type.kind === "apply" ? type.head : type
      return head.kind === "ref" && head.definition === source
    }
    const tree = content.constructors.some((c) => c.fields.some(recursive))
    for (const { name, fields } of content.constructors) {
      const form = applied(name, names(fields))
      const children: string[] = []
      const data: Run[][] = []
      for (const field of fields) {
        if (recursive(field)) children.push(symbol(field.name))
        else data.push([math(typed(symbol(field.name), field.type, show))])
      }
      if (children.length)
        data.push([
          children.length === 1 ? "subtree " : "subtrees ",
          ...joined(children.map((s) => [math(s)])),
        ])
      const intro = !tree
        ? "One form is "
        : children.length
          ? "An internal node can be "
          : "A leaf can be "
      const line: Run[] = [intro, math(form)]
      if (data.length) line.push(", with ", ...joined(data))
      blocks.push({ paragraph: [...line, "."] })
    }
    return blocks
  }
  if (content.kind !== "equations") return []
  const used = new Set(stmt.bindings.map((b) => b.name)).add(source.name)
  const input = symbol(
    fresh("t", new Set([...used, ...content.cases.flatMap((c) => c.args.map((arg) => arg.name))])),
  )
  const lhs = applied(source.name, [...names(stmt.bindings.filter((b) => b.explicit)), input])
  const result = content.result
  const predicate = builtin(result, "Prop")
  const domain = `${input} : ${show(content.domain)}`
  blocks.push(
    predicate
      ? paragraph`For ${domain}, define the condition ${lhs} by cases.`
      : paragraph`For ${domain}, define ${typed(lhs, result, show)} by cases.`,
  )
  for (const { constructor: ctor, args, value } of content.cases) {
    // Supply readable names for ignored fields without capturing an actual argument.
    const taken = new Set([...used, ...args.map((b) => b.name)])
    const form = applied(
      ctor.name,
      args.map((b, i) => {
        const name = b.name || fresh(ctor.fields[i].name, taken)
        taken.add(name)
        return symbol(name)
      }),
    )
    if (predicate) {
      if (builtin(value, "True")) blocks.push(paragraph`At ${form}, the condition always holds.`)
      else if (builtin(value, "False"))
        blocks.push(paragraph`At ${form}, the condition never holds.`)
      else {
        function requirements(v: Expr): Run[][] {
          if (v.kind === "binary" && v.op === "∧")
            return [...requirements(v.left), ...requirements(v.right)]
          if (v.kind === "binder" && v.op === "∀")
            return [[math(show(v.body)), " for every ", math(quantified(v.variable, show))]]
          return [[math(show(v))]]
        }
        blocks.push({
          paragraph: [
            "At ",
            math(form),
            ", the condition holds exactly when ",
            ...joined(requirements(value)),
            ".",
          ],
        })
      }
    } else if (builtin(value, "∅")) blocks.push(paragraph`At ${form}, the set is empty.`)
    else if (value.kind === "singleton")
      blocks.push(paragraph`At ${form}, the set is the singleton ${show(value)}.`)
    else if (value.kind === "binary" && value.op === "∪")
      blocks.push(
        paragraph`At ${form}, take the union of ${show(value.left)} and ${show(value.right)}.`,
      )
    else if (value.kind === "binary" && value.op === "∩")
      blocks.push(
        paragraph`At ${form}, take the intersection of ${show(value.left)} and ${show(value.right)}.`,
      )
    else blocks.push(paragraph`At ${form}, take ${show(value)}.`)
  }
  return blocks
}

function claim(stmt: Statement, show: Format, conclusion: Expr): Block[] {
  const finite = finiteResult(stmt)
  if (finite) return [paragraph`The set ${show(finite)} is finite.`]
  const example = exampleFunction(stmt)
  if (example) {
    const { fn, name } = example
    const x = symbol(fn.variable.name)
    const f = symbol(name)
    const real = symbol("ℝ")
    const type = `${f} : ${real} \\to ${real}`
    // A name in the point can mean a different object from the lambda binder.
    const literal = example.point.kind === "ref" && /^\d+$/.test(example.point.name)
    const value = literal ? `${f}(${x}) = ${show(fn.body)}` : show(fn)
    const point = literal ? `${x} = ${show(example.point)}` : show(example.point)
    return [
      paragraph`The function ${type} defined by ${value} attains its global minimum at ${point}.`,
    ]
  }
  if (equalValues(stmt))
    return [paragraph`Then the two global minimizers attain the same value: ${show(conclusion)}.`]
  return [{ display: `${show(conclusion)}.` }]
}

/** Undefined retains the existing rendering for fragments outside this grammar. */
export function statementBlocks(
  d: Declaration,
  hover?: string | null,
  readings?: Readings,
): Block[] | undefined {
  try {
    if (readings?.check) return checkedExpression(d, readings.check)
    // Preserve the specialized metric projection, cone and product-space notation
    // and the existing renderer for local assignments and unsupported clauses.
    const text = `${d.signature} ${["def", "abbrev", "inductive"].includes(d.kind) ? d.body : ""}`
    if (
      customOperator(d, hover) ||
      /\b(?:ProperCone|WithLp|EuclideanSpace|let)\b/.test(text) ||
      (text.includes(":=") && !readings?.named)
    )
      return
    // The equations after a universally quantified claim are proof branches,
    // not defining equations. Read only the stated conclusion here.
    const proof =
      (d.kind === "theorem" || d.kind === "lemma") && /^\s*(?:∀|forall\b)/.test(d.conclusion ?? "")
    const stmt =
      !proof && /^\s*\|/.test(d.body) ? structuralStatement(d, hover) : declaration(d, hover)
    if (!stmt) return
    if (
      stmt.bindings.some(
        ({ type, notation }) =>
          type?.kind === "apply" &&
          !(notation && builtin(type.head, "EuclideanSpace") && builtin(type.args[0], "ℝ")) &&
          ["ProperCone", "WithLp", "EuclideanSpace"].some((name) => builtin(type.head, name)),
      )
    )
      return
    // Hover can move a final ∀ into the parameter list. Keep the domain,
    // not a second independent variable of the same name.
    if (proof && hover && stmt.content.kind === "claim") {
      const q = stmt.content.conclusion
      const last = stmt.bindings.at(-1)
      const signature = parts(d.signature)
      const parameters = signature.slice(0, signature.indexOf(":"))
      if (
        q.kind === "binder" &&
        q.op === "∀" &&
        last?.explicit &&
        last.name === q.variable.name &&
        !last.referenced &&
        last.type &&
        !parameters.some((p) => {
          if (typeof p === "string") return false
          const colon = p.args.indexOf(":")
          return (colon < 0 ? p.args : p.args.slice(0, colon)).includes(last.name)
        })
      ) {
        q.variable.type ??= last.type
        stmt.bindings.pop()
      }
    }
    if (readings?.named) {
      if (stmt.content.kind !== "claim" && stmt.content.kind !== "definition") return
      // Do not re-tokenize a compound numeral as several positional arguments.
      if (/\b(?:0[bBoOxX]|\d+(?:_|(?:\.\d*)?[eE][+-]?\d))/.test(text)) return
    }
    const show = readings?.named ? neutralFormula : formatter(stmt)
    const names =
      readings &&
      displayedNames(stmt.bindings, [
        readings.body,
        readings.conclusion,
        ...readings.hypotheses.values(),
      ])
    const preamble = () => background(stmt, show, readings, names?.premises)
    if (
      readings &&
      stmt.content.kind === "claim" &&
      (readings.conclusion || readings.hypotheses.size)
    ) {
      const conclusion = readings.conclusion
        ? phrase(readings.conclusion)
        : [math(show(stmt.content.conclusion))]
      return [...preamble(), { paragraph: ["Then ", ...conclusion, "."] }]
    }
    const body =
      stmt.content.kind === "definition"
        ? definition(stmt, show, readings)
        : stmt.content.kind === "record"
          ? record(stmt, show)
          : stmt.content.kind === "claim"
            ? claim(stmt, show, stmt.content.conclusion)
            : structural(stmt, show)
    if (body.length) return [...preamble(), ...body]
  } catch {
    return
  }
}

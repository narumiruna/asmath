import type { Structural } from "./equations.ts"
import { customOperator, displayName, type Part, parts } from "./math.ts"
import {
  ambiguousName,
  type Declaration,
  hasInstanceCommands,
  type Notation,
  nameKey,
  notations,
  resolveName,
} from "./source.ts"

// References point at binders, not their printed names. In particular the two x's
// in `x ∈ {x | ...}` need not denote the same object.
export type Binding = {
  name: string
  originalName?: string
  type?: Expr
  explicit?: boolean
  instance?: boolean
  restricted?: boolean
  notation?: boolean
  referenced?: boolean
}
type Reference = {
  kind: "ref"
  name: string
  binding?: Binding
  receiver?: Binding
  definition?: Declaration
  ambiguous?: boolean
}
export type Expr =
  | Reference
  | { kind: "apply"; head: Reference; args: Expr[] }
  | { kind: "binary"; op: string; left: Expr; right: Expr }
  | { kind: "binder"; op: string; variable: Binding; body: Expr }
  | { kind: "singleton"; element: Expr }
  | { kind: "raw"; tokens: Part[]; grouped?: boolean; reason: "unsupported" }

type Field = NonNullable<Declaration["fields"]>[number]
type Content =
  | Structural
  | { kind: "definition"; value: Expr; result?: Expr }
  | { kind: "claim"; conclusion: Expr }
  | {
      kind: "record"
      property: boolean
      parents: Expr[]
      fields: { source: Field; binding?: Binding }[]
    }
export type Statement = { source: Declaration; bindings: Binding[]; content: Content }

export type Scope = {
  structural?: boolean
  source: Declaration
  names: Map<string, Binding>
  reserved: Set<string>
  bound: Map<string, Binding[]>
  free: Set<string>
  opaqueAliases: Set<string>
  used: Set<Binding>
  opaque: Set<Binding>
  aliases: Map<string, Binding | null>
}
const identifier = /^[\p{L}_][\p{L}\p{M}\d_'.₀-₉]*$/u
const quantifiers = new Set(["∀", "forall", "∃", "∃!", "⨅", "⨆", "fun"])
const relations = new Set(["=", "≠", "∈", "∉", "⊆", "⊂", "≤", "≥", "<", ">", "<=", ">="])

function mention(scope: Scope, spelling: string) {
  const name = nameKey(spelling)
  const base = name.split(".")[0]
  scope.reserved.add(base)
  // «K» and K refer to the same identifier, but only K can be a notation token.
  const alias = scope.aliases.get(spelling)
  const binding = alias === undefined ? (scope.names.get(name) ?? scope.names.get(base)) : alias
  if (binding) {
    binding.referenced = true
    scope.used.add(binding)
  } else if (binding === null) scope.opaqueAliases.add(base)
  else scope.free.add(base)
  return binding
}

function reference(scope: Scope, spelling: string): Reference {
  const name = nameKey(spelling)
  const base = mention(scope, spelling)
  if (base === null) return { kind: "ref", name, ambiguous: true }
  if (base && nameKey(base.name) === name) return { kind: "ref", name, binding: base }
  return {
    kind: "ref",
    name: displayName(spelling),
    receiver: base,
    definition: base ? undefined : resolveName(scope.source, name),
    ambiguous: !!base || ambiguousName(scope.source, name),
  }
}

export function builtin(e: Expr | undefined, name: string) {
  return e?.kind === "ref" && e.name === name && !e.binding && !e.definition && !e.ambiguous
}

export function refers(e: Expr, binding: Binding) {
  return e.kind === "ref" && e.binding === binding
}

function raw(tokens: Part[], scope: Scope): Expr {
  // Even when the notation is opaque, keep possible dependencies.
  for (const p of tokens) {
    if (typeof p !== "string") raw(p.args, scope)
    else {
      const dependency = mention(scope, p)
      if (dependency) scope.opaque.add(dependency)
    }
  }
  return { kind: "raw", tokens, reason: "unsupported" }
}

function setType(e?: Expr) {
  return e?.kind === "apply" && builtin(e.head, "Set") && e.args.length === 1
}

export function nonemptyReceiver(e: Expr) {
  if (
    e.kind === "ref" &&
    e.receiver &&
    e.name.slice(e.name.indexOf(".")) === ".Nonempty" &&
    setType(e.receiver.type)
  )
    return e.receiver
}

export function expression(xs: Part[], scope: Scope, depth = 0): Expr {
  const [first] = xs
  if (depth > 80 || !first) return raw(xs, scope)
  const parse = (tokens: Part[], inner = scope) => expression(tokens, inner, depth + 1)
  if (xs.length === 1 && typeof first !== "string") {
    if (first.open === "(") {
      // Unit and tuple delimiters carry meaning; they aren't just grouping.
      const [start] = first.args
      if (
        !start ||
        (first.args.includes(",") && !(typeof start === "string" && quantifiers.has(start)))
      )
        return raw(xs, scope)
      const inner = parse(first.args)
      // Only structured expressions can recover grouping from precedence.
      return inner.kind === "raw" ? { ...inner, grouped: true } : inner
    }
    if (first.open === "{" && first.args.includes("|")) return parse(["setOf", ...first.args])
    if (scope.structural && first.open === "{" && first.args.length === 1)
      return { kind: "singleton", element: parse(first.args) }
  }
  if (typeof first === "string" && (quantifiers.has(first) || first === "setOf")) {
    const end = xs.findIndex((x) =>
      first === "fun" ? x === "=>" || x === "↦" : x === (first === "setOf" ? "|" : ","),
    )
    if (end < 2 || end === xs.length - 1) return raw(xs, scope)
    const group = xs[1]
    const binder = end === 2 && typeof group === "object" ? group.args : xs.slice(1, end)
    const separator = binder.findIndex((x) => x === ":" || x === "∈")
    const names = separator < 0 ? binder : binder.slice(0, separator)
    if (!names.length || !names.every((x) => typeof x === "string" && identifier.test(nameKey(x))))
      return raw(xs, scope)
    const type = separator < 0 ? undefined : parse(binder.slice(separator + 1))
    const inner = { ...scope, names: new Map(scope.names) }
    const variables = names.map((name) => {
      const key = nameKey(String(name))
      const variable = {
        name: displayName(String(name)),
        type,
        restricted: binder[separator] === "∈",
      }
      inner.reserved.add(key)
      const bound = inner.bound.get(key)
      if (bound) bound.push(variable)
      else inner.bound.set(key, [variable])
      inner.names.set(key, variable)
      return variable
    })
    let body = parse(xs.slice(end + 1), inner)
    for (const variable of variables.reverse()) {
      body = { kind: "binder", op: first === "forall" ? "∀" : first, variable, body }
    }
    return body
  }
  // A condition or pattern can contain top-level relations of its own.
  if (
    first === "⋃" ||
    first === "⋂" ||
    xs.some((x) => x === "if" || x === "match" || x === "by" || x === "do")
  )
    return raw(xs, scope)
  // The body of an unparenthesized quantifier extends to the right margin.
  const stop = xs.findIndex((x) => typeof x === "string" && quantifiers.has(x))
  const prefix = stop < 0 ? xs : xs.slice(0, stop)
  for (const ops of [[":"], ["↔", "<->"], ["→", "->", "→L[ℝ]", "→L[ℂ]"], ["∨"], ["∧"], relations]) {
    const i = prefix.findIndex(
      (x) => typeof x === "string" && (Array.isArray(ops) ? ops.includes(x) : ops.has(x)),
    )
    if (i > 0 && i < xs.length - 1)
      return {
        kind: "binary",
        op: String(xs[i]),
        left: parse(xs.slice(0, i)),
        right: parse(xs.slice(i + 1)),
      }
  }
  if (scope.structural) {
    const i = prefix.findIndex((x) => x === "∪" || x === "∩")
    // Require explicit grouping for mixed set operations.
    if (i > 0 && i < xs.length - 1) {
      if (prefix.some((x) => (x === "∪" || x === "∩") && x !== prefix[i])) return raw(xs, scope)
      return {
        kind: "binary",
        op: String(xs[i]),
        left: parse(xs.slice(0, i)),
        right: parse(xs.slice(i + 1)),
      }
    }
  }
  if (xs.length === 3 && xs[1] === "." && xs[2] === "Nonempty") {
    const receiver = parse([first])
    if (
      (receiver.kind === "ref" && setType(receiver.binding?.type)) ||
      (receiver.kind === "binder" && receiver.op === "setOf") ||
      (receiver.kind === "apply" && /^Set\s/.test(receiver.head.definition?.conclusion ?? ""))
    )
      return { kind: "apply", head: reference(scope, "Set.Nonempty"), args: [receiver] }
    return raw(xs, scope)
  }
  if (
    typeof first !== "string" ||
    (xs.length > 1 && !identifier.test(nameKey(first))) ||
    !xs.every((x, i) => {
      if (typeof x !== "string") return true
      // In b.«field» the quoted component is a separate token, not another argument.
      const next = xs[i + 1]
      if (x.endsWith(".") && typeof next === "string" && next.startsWith("«")) return false
      return identifier.test(nameKey(x)) || /^(?:\d+|⊤|⊥|∅|ℝ≥0∞?)$/.test(x)
    })
  )
    return raw(xs, scope)
  const head = reference(scope, first)
  return xs.length === 1 ? head : { kind: "apply", head, args: xs.slice(1).map((x) => parse([x])) }
}

export function isCondition(e?: Expr): boolean {
  if (!e || e.kind === "singleton") return false
  if (e.kind === "binary")
    return (
      relations.has(e.op) ||
      ["↔", "∧", "∨"].includes(e.op) ||
      (["→", "->"].includes(e.op) && isCondition(e.right))
    )
  if (e.kind === "binder")
    return ["∃", "∃!"].includes(e.op) || (e.op === "∀" && isCondition(e.body))
  if (e.kind === "raw") return e.tokens[0] === "¬"
  const head = e.kind === "apply" ? e.head : e
  if (head.binding) {
    let type = head.binding.type
    if (head.binding.notation && type?.kind === "ref" && e.kind === "apply")
      return isCondition({ ...e, head: type })
    if (e.kind === "apply")
      for (const _ of e.args) {
        if (type?.kind !== "binary" || !["→", "->"].includes(type.op)) return false
        type = type.right
      }
    return builtin(type, "Prop")
  }
  if (head.definition) return head.definition.conclusion === "Prop"
  if (head.receiver) return !!nonemptyReceiver(e)
  if (e.kind === "ref") return builtin(e, "True") || builtin(e, "False")
  if (!builtin(head, head.name)) return false
  if (/^(?:Is(?:Atom|Coatom|Cofinal|Coinitial)|Bdd(?:Above|Below))$/.test(head.name))
    return e.args.length === 1
  if (
    /^(?:Is(?:Greatest|Least|LUB|GLB|CofinalFor|CoinitialFor|LocalMin|LocalMax)|Disjoint|Codisjoint)$/.test(
      head.name,
    )
  )
    return e.args.length === 2
  // An unknown type may carry data (for example ContinuousMap). Keep its binder.
  return /^(?:True|False|Is(?:Compact|Closed|Open|Connected|Bounded|Preconnected|LocallyClosed|(?:Local)?(?:Min|Max)(?:On|At))|Continuous(?:On|At|WithinAt)?|(?:Strong)?Convex(?:On)?|(?:Lower|Upper)Semicontinuous(?:On)?|Differentiable(?:On|At)?|HasFDerivAt|Lipschitz(?:On)?With|Tendsto|Not|(?:Set\.)?Nonempty)$/.test(
    head.name,
  )
}

function containsName(tokens: Part[], name: string): boolean {
  return tokens.some((p) => (typeof p === "string" ? p === name : containsName(p.args, name)))
}

export function context(d: Declaration, hover?: string | null) {
  const scope: Scope = {
    source: d,
    names: new Map(),
    aliases: new Map(),
    reserved: new Set(),
    bound: new Map(),
    free: new Set(),
    opaqueAliases: new Set(),
    used: new Set(),
    opaque: new Set(),
  }
  const dependencies = new Map<Binding, Set<Binding>>()
  const included = new Set<string>()
  const omitted = new Set<string>()
  const instances = new Map<Binding, string>()
  function instanceKey(args: Part[]) {
    return JSON.stringify(args, (_, part) => (typeof part === "string" ? nameKey(part) : part))
  }
  function add(p: Part, local: boolean) {
    if (typeof p === "string") throw Error("Unsupported binder")
    const instance = p.open === "["
    const colon = p.args.indexOf(":")
    const names = colon < 0 ? (instance ? [""] : p.args) : p.args.slice(0, colon)
    const used = new Set<Binding>()
    const type =
      colon >= 0 || instance ? expression(p.args.slice(colon + 1), { ...scope, used }) : undefined
    for (const spelling of names) {
      if (typeof spelling !== "string") throw Error("Unsupported binder name")
      const name = nameKey(spelling)
      const binding = {
        name: displayName(spelling),
        type: type ?? scope.names.get(name)?.type,
        explicit: p.open === "(",
        instance,
        notation: p.open === "notation",
      }
      if (!binding.type) throw Error("Missing type")
      const previous = scope.names.get(name)
      dependencies.set(binding, !type && previous ? (dependencies.get(previous) ?? used) : used)
      if (instance) instances.set(binding, instanceKey(p.args.slice(colon + 1)))
      if (binding.notation) scope.aliases.set(name, binding)
      else if (name) scope.names.set(name, binding)
      if (local) scope.used.add(binding)
    }
  }
  // A #check term has no binders. Keep the original declaration as the key
  // for resolving names in the section variables and their types.
  const header = d.kind === "expr" ? [] : parts(d.signature)
  const end = header.findIndex((x) => x === ":" || x === "extends")
  const local = header.slice(0, end < 0 ? header.length : end)
  const checked = hover?.match(/^```lean\s+([^\s{]+?)(?:\.\{[^}]*\})?\s+([\s\S]*?)\n```/)
  const inferred =
    d.name && checked && (checked[1] === d.name || checked[1].endsWith(`.${d.name}`))
      ? parts(checked[2])
      : []
  const colon = inferred.indexOf(":")
  const aliases = notations(d, hover)
  function addNotation({ name, value }: Notation) {
    if (value) add({ open: "notation", args: [name, ":", ...parts(value)] }, false)
    else scope.aliases.set(name, null)
  }
  if (colon >= local.length) {
    // Hover can print a local abbreviation inside an inferred binder. Bind it
    // after its parameters, but before the first use rather than after the header.
    const pending = new Set([...aliases.values()].flat())
    for (const p of inferred.slice(0, colon)) {
      if (typeof p !== "string" && pending.size) {
        const type = p.args.slice(p.args.indexOf(":") + 1)
        for (const entry of pending) {
          if (!containsName(type, entry.name)) continue
          addNotation(entry)
          pending.delete(entry)
        }
      }
      add(p, true)
    }
    for (const entry of pending) addNotation(entry)
  } else {
    for (const entry of d.context) {
      if (/^variables?\b/.test(entry)) for (const p of parts(entry).slice(1)) add(p, false)
      for (const notation of aliases.get(entry) ?? []) addNotation(notation)
      if (/^(include|omit)\b/.test(entry)) {
        for (const p of parts(entry).slice(1)) {
          const key = typeof p === "string" ? nameKey(p) : instanceKey(p.args)
          if (entry.startsWith("omit")) {
            included.delete(key)
            omitted.add(key)
          } else {
            included.add(key)
            omitted.delete(key)
          }
        }
      }
    }
    for (const name of included) {
      const b = scope.names.get(name)
      if (b) scope.used.add(b)
    }
    for (const p of local) add(p, true)
  }
  function needed(content: Content) {
    // Close over indirect dependencies first; section instances follow their parameters.
    for (const b of scope.used) for (const dep of dependencies.get(b) ?? []) scope.used.add(dep)
    const bindings = [...dependencies]
      .filter(
        ([b, deps]) =>
          scope.used.has(b) ||
          (b.instance &&
            !omitted.has(nameKey(b.name)) &&
            !omitted.has(instances.get(b) ?? "") &&
            [...deps].every((dep) => scope.used.has(dep))),
      )
      .map(([b]) => b)
    // Fields share the same naming scope as parameters, but not the preamble.
    const visible = [...bindings]
    if (content.kind === "record")
      for (const { binding } of content.fields) if (binding) visible.push(binding)
    // An opaque notation has no definition we can print under a fresh name.
    // Rename even nested binders instead, but never rename a global reference.
    const name = nameKey(d.name)
    for (const key of scope.opaqueAliases) {
      if (key === name || scope.free.has(key)) throw Error("Ambiguous opaque notation")
      for (const b of scope.bound.get(key) ?? []) visible.push(b)
    }
    const names = new Set([...scope.reserved, name, ...visible.map((b) => nameKey(b.name))])
    for (const b of visible) {
      const key = nameKey(b.name)
      const current = b.notation
        ? !scope.names.has(key) && !scope.bound.has(key)
        : scope.names.get(key) === b
      if (!key || (current && !scope.free.has(key) && !scope.opaqueAliases.has(key))) continue
      if (scope.opaque.has(b)) throw Error("Cannot rename inside unsupported notation")
      b.originalName = b.name
      b.name = fresh(key, names)
      names.add(b.name)
    }
    return bindings
  }
  return { scope, needed }
}

export function declaration(d: Declaration, hover?: string | null): Statement | undefined {
  if (!["theorem", "lemma", "example", "def", "abbrev", "class", "structure"].includes(d.kind))
    return
  const { scope, needed } = context(d, hover)
  const parse = (text: string) => expression(parts(text), scope)
  let content: Content
  if (d.kind === "structure" || d.kind === "class") {
    const parents = (d.parents ?? []).map(parse)
    const fields = (d.fields ?? []).map((source) => {
      if (source.unsupported) return { source }
      let type: Expr
      try {
        type = parse(source.type)
      } catch {
        return { source }
      }
      const binding = { name: displayName(source.name), type }
      scope.names.set(nameKey(source.name), binding)
      return { source, binding }
    })
    content = { kind: "record", property: d.conclusion === "Prop", parents, fields }
  } else if (d.kind === "def" || d.kind === "abbrev") {
    // Callers can outlive the notation scope in which this body was defined.
    if (!d.body || /^by\b/.test(d.body) || customOperator(d, hover)) return
    content = {
      kind: "definition",
      value: parse(d.body),
      result: d.conclusion ? parse(d.conclusion) : undefined,
    }
  } else {
    if (!d.conclusion) return
    content = { kind: "claim", conclusion: parse(d.conclusion) }
  }
  return { source: d, bindings: needed(content), content }
}

// The proof can use a generated function name only if the statement introduces it.
export function exampleFunction(stmt: Statement) {
  if (stmt.content.kind !== "claim" || stmt.bindings.length || stmt.source.kind !== "example")
    return
  const { conclusion } = stmt.content
  if (
    conclusion.kind !== "binary" ||
    conclusion.op !== "∈" ||
    conclusion.left.kind !== "binary" ||
    conclusion.left.op !== ":" ||
    !builtin(conclusion.left.right, "ℝ") ||
    conclusion.right.kind !== "apply"
  )
    return
  const { args } = conclusion.right
  const [fn, domain] = args
  const target = resolvedDefinition(conclusion.right)
  const type = target && minimizer(target)?.f.type
  if (
    type?.kind !== "binary" ||
    !builtin(type.right, "ℝ") ||
    (!builtin(type.left, "ℝ") && !(type.left.kind === "ref" && type.left.binding)) ||
    fn?.kind !== "binder" ||
    fn.op !== "fun" ||
    (fn.variable.type && !builtin(fn.variable.type, "ℝ")) ||
    args.length !== 2 ||
    !builtin(domain, "Set.univ")
  )
    return
  const name = fresh(
    "f",
    new Set(stmt.source.signature.match(/[\p{L}_][\p{L}\p{M}\d_'₀-₉]*/gu) ?? []),
  )
  return { name, fn, point: conclusion.left.left }
}

export function fresh(name: string, used: Set<string>) {
  while (used.has(name)) name += "'"
  return name
}

// Simultaneous substitution, not sequential text replacement. Do not unfold an
// opaque subterm or let a newly introduced binder capture a caller's variable.
function substitute(expr: Expr, env: Map<Binding, Reference>, used: Set<string>): Expr {
  const sub = (e: Expr) => substitute(e, env, used)
  switch (expr.kind) {
    case "raw":
      throw Error("Opaque alias")
    case "singleton":
      return { ...expr, element: sub(expr.element) }
    case "ref": {
      if (expr.receiver) {
        const receiver = env.get(expr.receiver)?.binding
        if (!receiver) throw Error("Unresolved projection")
        return { ...expr, receiver }
      }
      if (!expr.binding) {
        if (used.has(expr.name.split(".")[0])) throw Error("Shadowed constant")
        return expr
      }
      const replacement = env.get(expr.binding)
      if (!replacement) throw Error("Unresolved implicit argument")
      return replacement
    }
    case "apply":
      return { ...expr, head: sub(expr.head) as Reference, args: expr.args.map(sub) }
    case "binary":
      return { ...expr, left: sub(expr.left), right: sub(expr.right) }
    case "binder": {
      const name = fresh(expr.variable.name, used)
      const variable = {
        ...expr.variable,
        name,
        type: expr.variable.type && sub(expr.variable.type),
      }
      const inner = new Map(env).set(expr.variable, { kind: "ref", name, binding: variable })
      return { ...expr, variable, body: substitute(expr.body, inner, new Set(used).add(name)) }
    }
  }
}

export function expandAlias(stmt: Statement, value: Expr) {
  const seen = new Set([stmt.source])
  const used = new Set(stmt.bindings.map((b) => b.name))
  while (value.kind === "apply" && value.head.definition && !seen.has(value.head.definition)) {
    const source = value.head.definition
    seen.add(source)
    if (seen.size > 16) break
    try {
      const target = declaration(source)
      if (target?.content.kind !== "definition") break
      const params = target.bindings.filter((b) => b.explicit)
      if (params.length !== value.args.length) break
      const env = new Map<Binding, Reference>()
      for (const [i, arg] of value.args.entries()) {
        if (arg.kind !== "ref") return value
        // A caller's free constant can be captured just like a local argument.
        used.add(arg.binding?.name ?? arg.receiver?.name ?? arg.name.split(".")[0])
        env.set(params[i], arg)
      }
      value = substitute(target.content.value, env, used)
    } catch {
      break
    }
  }
  return value
}

export function effectiveDomain(stmt: Statement) {
  if (stmt.content.kind !== "definition") return
  const { value } = stmt.content
  if (value.kind !== "binder" || value.op !== "setOf" || value.variable.restricted) return
  const params = stmt.bindings.filter((b) => b.explicit)
  if (params.length !== 1) return
  const [f] = params
  if (
    f.type?.kind !== "binary" ||
    !["→", "->"].includes(f.type.op) ||
    !builtin(f.type.right, "EReal")
  )
    return
  const { body, variable } = value
  if (body.kind !== "binary" || body.op !== "≠" || !builtin(body.right, "⊤")) return
  if (application(body.left, f, variable)) return f
}

export function minimizer(stmt: Statement) {
  if (stmt.content.kind !== "definition") return
  const value =
    stmt.source.kind === "abbrev" ? expandAlias(stmt, stmt.content.value) : stmt.content.value
  if (value.kind !== "binder" || value.op !== "setOf") return
  const params = stmt.bindings.filter((b) => b.explicit)
  if (params.length !== 2) return
  const [f, set] = params
  if (!compatible(f, set)) return
  const { body, variable } = value
  let right = body
  if (variable.restricted) {
    if (!variable.type || !refers(variable.type, set)) return
  } else {
    if (body.kind !== "binary" || body.op !== "∧") return
    const { left } = body
    if (
      left.kind !== "binary" ||
      left.op !== "∈" ||
      !refers(left.left, variable) ||
      !refers(left.right, set)
    )
      return
    right = body.right
  }
  if (
    right.kind === "binder" &&
    right.op === "∀" &&
    right.variable.restricted &&
    right.variable.type &&
    refers(right.variable.type, set)
  ) {
    const cmp = right.body
    if (
      cmp.kind !== "binary" ||
      cmp.op !== "≤" ||
      !application(cmp.left, f, variable) ||
      !application(cmp.right, f, right.variable)
    )
      return
  } else {
    if (right.kind !== "apply" || !builtin(right.head, "IsMinOn") || right.args.length !== 3) return
    if (
      !refers(right.args[0], f) ||
      !refers(right.args[1], set) ||
      !refers(right.args[2], variable)
    )
      return
  }
  return { f, set, variable }
}

export function monotonicity(type: Expr) {
  if (type.kind !== "apply") return
  const { head, args } = type
  const on = builtin(head, "MonotoneOn") || builtin(head, "AntitoneOn")
  if (!on && !builtin(head, "Monotone") && !builtin(head, "Antitone")) return
  if (args.length !== (on ? 2 : 1)) return
  const [fn, set] = args
  if (fn.kind !== "ref" || !fn.binding) return
  const arrow = fn.binding.type
  if (arrow?.kind !== "binary" || !["→", "->"].includes(arrow.op)) return
  if (on && (set.kind !== "ref" || !set.binding || !compatible(fn.binding, set.binding))) return
  return {
    fn,
    domain: on ? set : arrow.left,
    increasing: builtin(head, "Monotone") || builtin(head, "MonotoneOn"),
  }
}

export function compatible(f: Binding, set: Binding, x?: Binding) {
  if (
    set.type?.kind !== "apply" ||
    !builtin(set.type.head, "Set") ||
    set.type.args.length !== 1 ||
    f.type?.kind !== "binary" ||
    !["→", "->"].includes(f.type.op)
  )
    return false
  const domain = f.type.left
  const same = (e?: Expr) =>
    domain.kind === "ref" &&
    e?.kind === "ref" &&
    domain.name === e.name &&
    domain.binding === e.binding &&
    domain.definition === e.definition
  return same(set.type.args[0]) && (!x || same(x.type))
}

export function application(e: Expr, f: Binding, x: Binding) {
  return e.kind === "apply" && refers(e.head, f) && e.args.length === 1 && refers(e.args[0], x)
}

export function resolvedDefinition(e: Expr) {
  if (e.kind !== "apply" || !e.head.definition || e.head.ambiguous) return
  const target = declaration(e.head.definition)
  if (target?.content.kind === "definition") return target
}

// A matching formula does not establish that < comes from the order. Only
// recognize a single order with bottom on the same carrier, without overrides.
export function definesAtom(stmt?: Statement) {
  if (
    stmt?.content.kind !== "definition" ||
    stmt.source.kind !== "def" ||
    !builtin(stmt.content.result, "Prop") ||
    hasInstanceCommands(stmt.source) ||
    stmt.source.context.some((entry) => /^omit\b/.test(entry)) ||
    stmt.bindings.length !== 4
  )
    return false
  const [carrier, order, bottom, a] = stmt.bindings
  function instance(b: Binding, ...classes: string[]) {
    const t = b.type
    return (
      b.instance &&
      t?.kind === "apply" &&
      t.args.length === 1 &&
      refers(t.args[0], carrier) &&
      classes.some((name) => builtin(t.head, name))
    )
  }
  if (
    carrier.instance ||
    carrier.explicit ||
    !a.explicit ||
    !a.type ||
    !refers(a.type, carrier) ||
    !instance(
      order,
      "Preorder",
      "PartialOrder",
      "LinearOrder",
      "SemilatticeInf",
      "SemilatticeSup",
      "Lattice",
    ) ||
    !instance(bottom, "OrderBot")
  )
    return false
  const { value } = stmt.content
  if (value.kind !== "binary" || value.op !== "∧") return false
  const { left, right } = value
  if (
    left.kind !== "binary" ||
    left.op !== "≠" ||
    !refers(left.left, a) ||
    !builtin(left.right, "⊥")
  )
    return false
  if (right.kind !== "binder" || right.op !== "∀" || right.variable.type) return false
  const { variable, body } = right
  if (body.kind !== "binary" || body.op !== "→") return false
  const { left: lt, right: eq } = body
  return (
    lt.kind === "binary" &&
    lt.op === "<" &&
    refers(lt.left, variable) &&
    refers(lt.right, a) &&
    eq.kind === "binary" &&
    eq.op === "=" &&
    refers(eq.left, variable) &&
    builtin(eq.right, "⊥")
  )
}

// Require the same objective and the same feasible set, not just two
// hypotheses that happen to mention a minimum.
export function equalValues(stmt: Statement) {
  if (stmt.content.kind !== "claim") return
  const eq = stmt.content.conclusion
  if (eq.kind !== "binary" || eq.op !== "=") return
  const members = stmt.bindings.flatMap(({ type }) => {
    if (
      type?.kind !== "binary" ||
      type.op !== "∈" ||
      type.left.kind !== "ref" ||
      !type.left.binding ||
      type.right.kind !== "apply"
    )
      return []
    const { args } = type.right
    if (
      args.length !== 2 ||
      args[0].kind !== "ref" ||
      args[1].kind !== "ref" ||
      !args[0].binding ||
      !args[1].binding
    )
      return []
    const def = resolvedDefinition(type.right)
    if (!def || !minimizer(def) || !compatible(args[0].binding, args[1].binding, type.left.binding))
      return []
    return [{ x: type.left.binding, f: args[0].binding, set: args[1].binding }]
  })
  return members.some(
    (a) =>
      application(eq.left, a.f, a.x) &&
      members.some(
        (b) => a.x !== b.x && a.f === b.f && a.set === b.set && application(eq.right, b.f, b.x),
      ),
  )
}

export function isMinimizerSet(d: Declaration, name: string): boolean {
  try {
    const target = reference(context(d).scope, name).definition
    const stmt = target && declaration(target)
    return !!(stmt && minimizer(stmt))
  } catch {
    return false
  }
}

import {
  type Binding,
  builtin,
  context,
  type Expr,
  expression,
  fresh,
  refers,
  type Scope,
  type Statement,
} from "./declarations.ts"
import { type Part, parts } from "./math.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"

type Constructor = { name: string; fields: (Binding & { type: Expr })[] }
type Inductive = { kind: "inductive"; parameters: Binding[]; constructors: Constructor[] }
type Case = { constructor: Constructor; args: Binding[]; value: Expr }
export type Structural =
  Inductive | { kind: "equations"; domain: Expr; result: Expr; cases: Case[] }

function identifier(x: Part): x is string {
  return typeof x === "string" && x !== "_" && /^[\p{L}_][\p{L}\p{M}\d_'₀-₉]*$/u.test(x)
}

function clauses(body: string) {
  const groups: Part[][] = []
  for (const x of parts(body)) {
    if (x === "|") groups.push([])
    else if (groups.length) groups[groups.length - 1].push(x)
    else return []
  }
  return groups
}

function universe(t?: Expr) {
  return (
    builtin(t, "Type") ||
    (t?.kind === "raw" && t.tokens.length === 2 && t.tokens[0] === "Type" && t.tokens[1] === "*") ||
    (t?.kind === "apply" &&
      builtin(t.head, "Type") &&
      t.args.length === 1 &&
      t.args[0].kind === "ref")
  )
}

function scalar(e: Expr) {
  return (
    e.kind === "ref" &&
    (universe(e.binding?.type) ||
      (builtin(e, e.name) && /^(?:ℕ|ℤ|ℚ|ℝ|ℂ|Nat|Int|Rat|Real|Complex)$/.test(e.name)))
  )
}

function same(a?: Expr, b?: Expr) {
  return (
    a?.kind === "ref" &&
    b?.kind === "ref" &&
    a.name === b.name &&
    a.binding === b.binding &&
    a.definition === b.definition &&
    !a.ambiguous &&
    !b.ambiguous
  )
}

function application(e: Expr) {
  if (e.kind === "apply") return e
  if (e.kind === "ref") return { head: e, args: [] }
}

// Unindexed data only. A direct recursive field must use the same parameters
// in the same order. Do not silently discard constructor results or indices.
function inductive(d: Declaration, scope: Scope): Inductive | undefined {
  if (!identifier(d.name) || (d.conclusion && !universe(expression(parts(d.conclusion), scope))))
    return
  const parameters = [...scope.used]
  if (
    !parameters.every(
      (b) => b.explicit && universe(b.type) && identifier(b.name) && scope.names.get(b.name) === b,
    )
  )
    return
  const constructors: Constructor[] = []
  for (const [name, ...groups] of clauses(d.body)) {
    if (!identifier(name) || constructors.some((c) => c.name === name)) return
    const fields: Constructor["fields"] = []
    for (const group of groups) {
      if (typeof group === "string" || group.open !== "(") return
      const colon = group.args.indexOf(":")
      if (colon < 1) return
      const type = expression(group.args.slice(colon + 1), scope)
      const app = application(type)
      if (
        app &&
        builtin(app.head, d.name) &&
        app.args.length === parameters.length &&
        app.args.every((x, i) => refers(x, parameters[i]))
      ) {
        app.head.definition = d
      } else if (
        !scalar(type) ||
        (type.kind === "ref" && type.binding && !parameters.includes(type.binding))
      )
        return
      for (const field of group.args.slice(0, colon)) {
        if (
          !identifier(field) ||
          field === d.name ||
          scope.names.has(field) ||
          fields.some((f) => f.name === field)
        )
          return
        fields.push({ name: field, type })
      }
    }
    constructors.push({ name, fields })
  }
  if (constructors.length) return { kind: "inductive", parameters, constructors }
}

function fullName(d: Declaration) {
  return d.namespace ? `${d.namespace}.${d.name}` : d.name
}

// Instantiate the constructor fields at the actual arguments of the domain.
function family(domain: Expr) {
  const app = application(domain)
  const source = app?.head.definition
  if (
    !app ||
    !source ||
    source.kind !== "inductive" ||
    app.head.ambiguous ||
    !app.args.every(scalar)
  )
    return
  const data = structuralStatement(source)?.content
  if (data?.kind !== "inductive" || data.parameters.length !== app.args.length) return
  const instantiate = (type: Expr) => {
    if (application(type)?.head.definition === source) return domain
    if (type.kind === "ref" && type.binding) return app.args[data.parameters.indexOf(type.binding)]
    return type
  }
  return { source, instantiate, constructors: data.constructors }
}

// Dot notation is justified only by a method in this type's namespace. Check
// the domain and substitute its type parameters before using the result type.
function setMethod(target: Declaration, domain: Expr) {
  const app = application(domain)
  const source = app?.head.definition
  if (
    !app ||
    !source ||
    source.kind !== "inductive" ||
    !target.conclusion ||
    target.kind !== "def" ||
    !fullName(target).startsWith(`${fullName(source)}.`)
  )
    return
  const { scope } = context(target)
  const arrow = expression(parts(target.conclusion), scope)
  if (
    arrow.kind !== "binary" ||
    !["→", "->"].includes(arrow.op) ||
    arrow.right.kind !== "apply" ||
    !builtin(arrow.right.head, "Set") ||
    arrow.right.args.length !== 1
  )
    return
  const from = application(arrow.left)
  if (
    !from ||
    from.head.definition !== source ||
    from.args.length !== app.args.length ||
    [...scope.used].some((b) => b.explicit)
  )
    return
  const args = new Map<Binding, Expr>()
  for (const [i, x] of from.args.entries()) {
    if (x.kind !== "ref" || !x.binding || !universe(x.binding.type) || args.has(x.binding)) return
    args.set(x.binding, app.args[i])
  }
  const [result] = arrow.right.args
  if (result.kind === "ref" && result.binding) return args.get(result.binding)
  if (scalar(result)) return result
}

function method(d: Declaration, type: Expr, name: string) {
  const data = application(type)?.head.definition
  if (data && identifier(name)) return resolveName(d, `_root_.${fullName(data)}.${name}`)
}

export function finiteResult(stmt: Statement): Expr | undefined {
  if (stmt.content.kind !== "claim") return
  const { conclusion } = stmt.content
  if (
    conclusion.kind === "apply" &&
    builtin(conclusion.head, "Set.Finite") &&
    conclusion.args.length === 1
  ) {
    const [value] = conclusion.args
    if (value.kind === "apply" && value.head.definition && value.args.length === 1) {
      const [arg] = value.args
      if (
        arg.kind === "ref" &&
        arg.binding?.type &&
        setMethod(value.head.definition, arg.binding.type)
      )
        return value
    }
  }
  if (conclusion.kind !== "ref" || !conclusion.receiver?.type) return
  const [, name, property, ...rest] = conclusion.name.split(".")
  if (
    property !== "Finite" ||
    rest.length ||
    stmt.bindings.some((b) => b.name === name || b.name === "Set") ||
    stmt.source.context.some((c) => /\bnotation\b/.test(c)) ||
    resolveName(stmt.source, "Set.Finite") ||
    ambiguousName(stmt.source, "Set.Finite")
  )
    return
  const receiver = conclusion.receiver
  const target = method(stmt.source, conclusion.receiver.type, name)
  if (target && setMethod(target, conclusion.receiver.type))
    return {
      kind: "apply",
      head: { kind: "ref", name, definition: target },
      args: [{ kind: "ref", name: receiver.name, binding: receiver }],
    }
}

function equations(d: Declaration, scope: Scope): Structural | undefined {
  if (
    !d.conclusion ||
    !identifier(d.name) ||
    scope.names.has(d.name) ||
    resolveName(d, d.name) ||
    ambiguousName(d, d.name)
  )
    return
  const arrow = expression(parts(d.conclusion), scope)
  if (arrow.kind !== "binary" || !["→", "->"].includes(arrow.op)) return
  const { left: domain, right: result } = arrow
  const data = family(domain)
  if (!data) return
  const namespace = fullName(data.source)
  const params = [...scope.used].filter((b) => b.explicit)
  const predicate = builtin(result, "Prop")
  const element =
    result.kind === "apply" && builtin(result.head, "Set") && result.args.length === 1
      ? result.args[0]
      : undefined
  if (!predicate && (!element || !scalar(element))) return
  const self = { kind: "ref", name: d.name, definition: d } as const

  // Recursive calls have to descend to a field, carrying the same parameters.
  function call(e: Expr) {
    if (
      e.kind === "apply" &&
      builtin(e.head, d.name) &&
      e.args.length === params.length + 1 &&
      params.every((b, i) => refers(e.args[i], b))
    ) {
      const last = e.args[params.length]
      if (last.kind === "ref" && last.binding?.type === domain) return { ...e, head: self }
    }
    if (
      e.kind === "ref" &&
      e.receiver?.type === domain &&
      e.name === `${e.receiver.name}.${d.name}` &&
      !params.length &&
      d.namespace === namespace
    )
      return {
        kind: "apply" as const,
        head: self,
        args: [{ kind: "ref" as const, name: e.receiver.name, binding: e.receiver }],
      }
  }

  function set(e: Expr, expected?: Expr): { value: Expr; type: Expr } | undefined {
    if (e.kind === "binary" && ["∪", "∩"].includes(e.op)) {
      const left = set(e.left, expected)
      const right = left && set(e.right, left.type)
      if (left && right)
        return { value: { ...e, left: left.value, right: right.value }, type: left.type }
    }
    if (expected) {
      if (
        builtin(e, "∅") ||
        (e.kind === "singleton" &&
          e.element.kind === "ref" &&
          same(e.element.binding?.type, expected))
      )
        return { value: e, type: expected }
      const recursive = element && call(e)
      if (recursive) return { value: recursive, type: expected }
    }
    if (!predicate) return
    let value = e
    if (e.kind === "ref" && e.receiver?.type === domain) {
      const name = e.name.slice(e.name.indexOf(".") + 1)
      if (scope.names.has(name)) return
      const target = method(d, domain, name)
      if (!target) return
      value = {
        kind: "apply",
        head: { kind: "ref", name, definition: target },
        args: [{ kind: "ref", name: e.receiver.name, binding: e.receiver }],
      }
    }
    if (
      value.kind !== "apply" ||
      !value.head.definition ||
      value.args.length !== 1 ||
      value.args[0].kind !== "ref" ||
      value.args[0].binding?.type !== domain
    )
      return
    const type = setMethod(value.head.definition, domain)
    if (type && (!expected || same(expected, type))) return { value, type }
  }

  function condition(e: Expr, names: Map<string, Binding>): Expr | undefined {
    if (builtin(e, "True") || builtin(e, "False")) return e
    if (e.kind === "binary" && ["∧", "∨"].includes(e.op)) {
      const left = condition(e.left, names)
      const right = condition(e.right, names)
      if (left && right) return { ...e, left, right }
      return
    }
    if (e.kind !== "binder" || e.op !== "∀") return call(e)
    const { variable } = e
    let body = e.body
    if (
      !variable.type &&
      body.kind === "binary" &&
      ["→", "->"].includes(body.op) &&
      body.left.kind === "binary" &&
      body.left.op === "∈" &&
      refers(body.left.left, variable)
    ) {
      variable.restricted = true
      variable.type = body.left.right
      body = body.right
    }
    if (
      !variable.restricted ||
      !variable.type ||
      !identifier(variable.name) ||
      body.kind !== "binary" ||
      !["≤", "≥", "<", ">", "=", "≠"].includes(body.op)
    )
      return
    const range = set(variable.type)
    if (!range) return
    const valueType = (x: Expr) => {
      if (x.kind === "ref") return x.binding === variable ? range.type : x.binding?.type
      if (x.kind !== "apply" || x.args.length !== 1 || !refers(x.args[0], variable)) return
      const type = x.head.binding?.type
      if (type?.kind === "binary" && ["→", "->"].includes(type.op) && same(type.left, range.type))
        return type.right
    }
    const type = valueType(body.left)
    if (!type || !scalar(type) || !same(type, valueType(body.right))) return
    if (names.has(variable.name))
      variable.name = fresh(variable.name, new Set([...scope.reserved, ...names.keys()]))
    variable.type = range.value
    return { ...e, body }
  }

  const cases: Case[] = []
  const pending: Omit<Case, "value">[] = []
  const remaining = new Map(data.constructors.map((c) => [c.name, c]))
  for (const group of clauses(d.body)) {
    const arrow = group.indexOf("=>")
    const pattern = arrow < 0 ? group.slice() : group.slice(0, arrow)
    const head = pattern[0]
    if (typeof head === "string" && head.lastIndexOf(".") > 0) {
      const prefix = head.slice(0, head.lastIndexOf("."))
      if (scope.names.has(prefix.split(".")[0]) || resolveName(d, prefix) !== data.source) return
      pattern.splice(0, 1, ".", head.slice(prefix.length + 1))
    }
    if (pattern[0] !== "." || !identifier(pattern[1])) return
    const ctor = remaining.get(pattern[1])
    if (!ctor || pattern.length !== 2 + ctor.fields.length) return
    remaining.delete(ctor.name)
    const args: Binding[] = []
    for (const [i, field] of ctor.fields.entries()) {
      const name = pattern[i + 2]
      if (
        name !== "_" &&
        (!identifier(name) ||
          name === d.name ||
          scope.names.has(name) ||
          resolveName(d, name) ||
          ambiguousName(d, name) ||
          args.some((a) => a.name === name))
      )
        return
      args.push({ name: name === "_" ? "" : name, type: data.instantiate(field.type) })
    }
    pending.push({ constructor: ctor, args })
    if (arrow < 0) continue
    for (const branch of pending) {
      const names = new Map(scope.names)
      for (const arg of branch.args) if (arg.name) names.set(arg.name, arg)
      const rhs = expression(group.slice(arrow + 1), { ...scope, names, structural: true })
      const value = predicate ? condition(rhs, names) : set(rhs, element)?.value
      if (!value) return
      cases.push({ ...branch, value })
    }
    pending.length = 0
  }
  if (!remaining.size && !pending.length) return { kind: "equations", domain, result, cases }
}

/** No partial case descriptions: one unsupported constructor or RHS retains the old renderer. */
export function structuralStatement(d: Declaration, hover?: string | null): Statement | undefined {
  if (
    !d.body.startsWith("|") ||
    !["inductive", "def"].includes(d.kind) ||
    d.context.some((c) => /\b(?:notation|infix[lr]?|prefix|postfix)\b/.test(c))
  )
    return
  try {
    const { scope, needed } = context(d, hover)
    const content = d.kind === "inductive" ? inductive(d, scope) : equations(d, scope)
    if (content) return { source: d, bindings: needed(content), content }
  } catch {
    // Incomplete groups and binders are common while editing.
    return
  }
}

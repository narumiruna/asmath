import type { Position } from "./lean.ts"
import { customOperator, hasSpecialSymbol, type Part, parts, readingOperand } from "./math.ts"
import { parseReading, type ReadingPart } from "./readings.ts"
import { type Declaration, maskComments } from "./source.ts"

type Range = { start: Position; end: Position }
type Target = { selection: Range; name: string; parameters: string[]; predicate: boolean }
export type PremiseType =
  | { name: string; args: PremiseType[] }
  | { local: string }
  | { sort: "Prop" | "Type" }
  | { nat: string }
  | { add: [PremiseType, PremiseType] }
type Dependency = {
  key: string | { className: string; parameter: string }
  type?: PremiseType
}
export type Application = {
  owner: Position
  role: "body" | "check" | "hypothesis" | "conclusion"
  binders: string[]
  dependencies: Dependency[]
  range: Range
  target: Range | string
  args: { name: string; range: Range; nat?: string }[]
  domain?: "Nat" | "Int"
  missing?: { name: string; domain: string }
}
export type ImportedTarget = Omit<Target, "selection"> & {
  module: string
  package: string
  toolchain: string
  artifact: string
  signature: string
  definition: string
}
export type ObservedSite = Pick<Application, "owner" | "role" | "range"> & {
  target: string
  application?: Application
}
export type Observation = {
  toolchain: string
  artifacts: string[]
  targets: ImportedTarget[]
  support?: { declarations: Target[]; applications: Application[] }
  sites: ObservedSite[]
  unattributed: number
}
export type ReadingFacts = {
  coverage?: Observation
  declarations: Target[]
  applications: Application[]
  imports?: ImportedTarget[]
}
export type ImportedReading = { target: ImportedTarget; template: ReadingPart[] }

export type Phrase = {
  onUse?: () => void
  template: ReadingPart[]
  predicate: boolean
  values: Map<string, Part[]>
  domain?: "Nat" | "Int"
  dependencies: Dependency[]
  missing?: { name: string; domain: string }
}
type DefinitionReading = { target: Target; template: ReadingPart[] }
export type Readings = {
  own?: DefinitionReading
  body?: Phrase
  conclusion?: Phrase
  check?: Phrase
  hypotheses: Map<string, Phrase>
  named?: { predicates: Set<string> }
}

// Lean has already established the argument boundary. Only tokenize inside it
// for typesetting, never to decide arity, parameter order or default insertion.
function argument(text: string, nat?: string): Part[] | undefined {
  if (nat !== undefined && /^\d+$/.test(nat)) return [nat]
  if (!text || /[^\p{L}\p{M}\p{N}_'. ()[\]+\-*/∩∪\s]|\b0[bBoOxX]|--|\/-/u.test(text)) return
  if (/\b\d+(?:_|(?:\.\d*)?[eE][+-]?\d)|\b(?:fun|let|if|then|else|by|match)\b/.test(text)) return
  try {
    let tokens = parts(text)
    while (tokens.length === 1 && typeof tokens[0] !== "string" && tokens[0].open === "(")
      tokens = tokens[0].args
    if (readingOperand(tokens)) return tokens
  } catch {
    return
  }
}

export function bindReadings(
  code: string,
  entries: Declaration[],
  facts: ReadingFacts,
  imported?: Map<string, ImportedReading>,
  onBind?: (app: Application, owner: Declaration) => (() => void) | undefined,
) {
  const readings = new Map<Declaration, Readings>()
  const lines = [0]
  for (const nl of code.matchAll(/\n/g)) lines.push(nl.index + 1)
  const offset = (p: Position) => lines[p.line] + p.character
  const slice = (r: Range) => code.slice(offset(r.start), offset(r.end))
  const at = new Map<number, Declaration>()
  const shadowed = new Map<string, number>()
  for (const entry of entries) {
    const name = entry.name.split(".").pop()
    if (name && hasSpecialSymbol(name) && !shadowed.has(name))
      shadowed.set(name, offset(entry.position))
    // Unnamed commands have a keyword selection rather than an identifier.
    if (entry.end && (entry.kind === "expr" || entry.kind === "example")) {
      const keyword = entry.kind === "expr" ? "#check" : "example"
      at.set(offset(entry.end) - entry.code.length + entry.code.indexOf(keyword), entry)
    } else at.set(offset(entry.position), entry)
  }
  // Check surrounding types and formulas too. The ordinary formatter assigns
  // conventional symbols to some names, even if a local declaration reuses one.
  function ambiguous(d: Declaration) {
    if (customOperator(d)) return true
    const text = [d.signature, d.kind === "def" || d.kind === "abbrev" ? d.body : ""]
    for (const item of d.context) {
      if (/^variables?\b/.test(item)) text.push(item)
      if (!/\b(?:notation|infix[lr]?|prefix|postfix|syntax|macro|elab)\b/.test(item)) continue
      for (const [, op] of item.matchAll(/"\s*([+*/∩∪-])\s*"/g)) {
        if (d.code.includes(op)) return true
      }
    }
    if (!shadowed.size) return false
    const start = offset(d.position)
    const names = text.join(" ").match(/[\p{L}_][\p{L}\p{M}\p{N}_']*/gu) ?? []
    return names.some((name) => (shadowed.get(name) ?? Infinity) <= start)
  }
  const namedSites = new Map<Declaration, Application[]>()
  const targets = new Map<number, { target: Target; template?: ReadingPart[] }>()
  function uses(d: Declaration) {
    let result = readings.get(d)
    if (!result) {
      result = { hypotheses: new Map() }
      readings.set(d, result)
    }
    return result
  }

  for (const target of facts.declarations) {
    const start = offset(target.selection.start)
    const d = at.get(start)
    if (!d || (d.kind !== "def" && d.kind !== "abbrev")) continue
    if (slice(target.selection) !== d.name || ambiguous(d)) continue
    const template =
      d.docstring && target.parameters.every((name) => readingOperand([name]))
        ? parseReading(d.docstring.raw.slice(3, -2).trim(), target.parameters)
        : undefined
    targets.set(start, { target, template })
    if (template) uses(d).own = { target, template }
  }

  for (const app of facts.applications) {
    const owner = offset(app.owner)
    const d = at.get(owner)
    if (!d?.end || ambiguous(d)) continue
    const source =
      typeof app.target === "string"
        ? imported?.get(app.target)
        : targets.get(offset(app.target.start))
    const target = source?.target
    const template = source?.template
    if (
      typeof app.target !== "string" &&
      (!target ||
        !("selection" in target) ||
        offset(app.target.end) !== offset(target.selection.end) ||
        offset(app.target.end) >= owner)
    )
      continue
    const start = offset(app.range.start)
    const end = offset(app.range.end)
    if (
      start < owner ||
      end > offset(d.end) ||
      start >= end ||
      (app.role === "check") !== (d.kind === "expr")
    )
      continue
    const named = maskComments(slice(app.range)).clean.includes(":=")
    if (!template && !named) continue
    const values = new Map<string, Part[]>()
    for (const arg of app.args) {
      if (offset(arg.range.start) < start || offset(arg.range.end) > end) break
      const value = argument(slice(arg.range), arg.nat)
      if (!value || values.has(arg.name)) break
      values.set(arg.name, value)
    }
    if (values.size !== app.args.length) continue
    if (app.missing) {
      if (
        app.role !== "check" ||
        !target?.predicate ||
        target.parameters.at(-1) !== app.missing.name
      )
        continue
      if (values.has(app.missing.name)) continue
    }
    if (target) {
      const supplied = app.missing ? target.parameters.slice(0, -1) : target.parameters
      if (supplied.length !== values.size || supplied.some((name) => !values.has(name))) continue
    }
    // A verified named argument is not a default, even when its definition
    // has no reading. Other sites in the statement can still use theirs.
    if (named) {
      const sites = namedSites.get(d) ?? []
      sites.push(app)
      namedSites.set(d, sites)
    }
    if (!target || !template) continue
    const phrase: Phrase = {
      ...(onBind && { onUse: onBind(app, d) }),
      template,
      predicate: target.predicate,
      values,
      dependencies: app.dependencies,
      domain: app.domain,
      missing: app.missing,
    }
    const result = uses(d)
    if (app.role === "hypothesis") {
      for (const name of app.binders) result.hypotheses.set(name, phrase)
    } else result[app.role] = phrase
  }
  // A checked named application is not permission to interpret an unrelated
  // assignment, such as a default in a different binder of the same theorem.
  for (const [d, sites] of namedSites) {
    const reading = readings.get(d)
    if (!reading || !d.end || !d.bodyStart) continue
    const start = offset(d.position)
    const end = ["def", "abbrev"].includes(d.kind) ? d.end : d.bodyStart
    const { clean } = maskComments(code.slice(start, offset(end)))
    const separator = clean.lastIndexOf(":=", offset(d.bodyStart) - start)
    const usesOnly = [...clean.matchAll(/:=/g)].every(({ index }) => {
      const at = start + index
      return (
        index === separator ||
        sites.some(({ range }) => offset(range.start) <= at && at < offset(range.end))
      )
    })
    if (usesOnly) reading.named = { predicates: new Set(sites.flatMap((s) => s.binders)) }
  }
  return readings
}

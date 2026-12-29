import type { Position } from "./lean.ts"

export type Step = { text: string; start: Position; end: Position }
type Field = { name: string; type: string; position: Position; unsupported?: boolean }
export type Declaration = {
  kind: string
  name: string
  namespace?: string
  fields?: Field[]
  parents?: string[]
  position: Position
  end?: Position
  context: string[]
  doc: string
  signature: string
  body: string
  bodyStart?: Position
  conclusion?: string
  code: string
  steps: Step[]
}

// Keep offsets in UTF-16 code units, the coordinate system used by LSP.
function maskComments(source: string) {
  const chars = source.split("")
  const docs = new Map<number, string>()
  let comment = 0
  let depth = 0
  let quoted = false
  for (let i = 0; i < source.length; i++) {
    if (quoted) {
      if (source[i] === "\\") i++
      else if (source[i] === '"') quoted = false
    } else if (!depth && source.startsWith(`'"'`, i)) i += 2
    else if (!depth && source[i] === '"') quoted = true
    else if (!depth && source.startsWith("--", i)) {
      while (i < source.length && source[i] !== "\n") chars[i++] = " "
    } else if (source.startsWith("/-", i)) {
      if (!depth) comment = i
      depth++
      chars[i] = chars[i + 1] = " "
      i++
    } else if (depth && source.startsWith("-/", i)) {
      depth--
      if (!depth && source.startsWith("/--", comment)) {
        docs.set(i + 2, source.slice(comment + 3, i).trim())
      }
      chars[i] = chars[i + 1] = " "
      i++
    } else if (depth && source[i] !== "\n") chars[i] = " "
  }
  return { clean: chars.join(""), docs }
}

export function leanBlock(markdown: string): string | undefined {
  let fence = ""
  let isLean = false
  let result: string | undefined
  for (const line of markdown.split(/\r?\n/)) {
    if (!fence) {
      const open = line.match(/^\s*(`{3,}|~{3,})\s*(\S*)/)
      if (!open) continue
      fence = open[1]
      isLean = /^lean4?$/i.test(open[2])
      if (isLean) result = ""
    } else if (line.trim().startsWith(fence) && /^(`+|~+)$/.test(line.trim())) {
      fence = ""
    } else if (isLean) result += line + "\n"
  }
  return result?.trimEnd()
}

type Locate = (offset: number) => Position

// Only separators outside strings and balanced arguments can start a new
// field, equation, tactic, etc. Keep offsets into the original buffer.
function* topLevel(text: string) {
  let depth = 0
  for (const token of text.matchAll(
    /'"'|"(?:\\[\s\S]|[^"\\])*"|«[^»]*»|<;>|[()[\]{}⟨⟩⦃⦄;\n,]|:=?|\b(?:extends|where|let)\b|(?<!\S)\|(?=\s[^\n]*=>)/g,
  )) {
    const t = token[0]
    if ("([{⟨⦃".includes(t)) depth++
    else if (")]}⟩⦄".includes(t)) depth = Math.max(0, depth - 1)
    else if (!depth) yield token
  }
}

function proofSteps(body: string, offset: number, position: Locate) {
  if (!/^by\b/.test(body)) return []
  const steps: Step[] = []
  let start = 2
  function split(end: number) {
    const part = body.slice(start, end).trimEnd()
    const text = part.replace(/^(?:\s|·)+/u, "")
    if (text) {
      const finish = offset + start + part.length
      const begin = position(finish - text.length)
      const calc = /^(?:calc|exact\s+calc|have\b.*?:=\s*calc)\b/.test(text)
      // A semicolon inside a calculation belongs to the row's proof.
      if (calc && body[end] === ";") return
      if (body[end] === "\n") {
        const next = body.slice(end + 1).match(/^[ \t]*(\S)/)
        if (!next) return
        const indent = next[0].length - 1
        const nested = indent > begin.character
        if (calc && (nested || (indent > 0 && begin.line === position(offset).line))) return
        if (!/[·|]/.test(next[1])) {
          if (/(?:^|\s)(?:exact|apply|refine|:=|using|from|<;>)$/.test(text)) return
          if (
            nested &&
            /^(?:exact|apply|refine|simpa|have|let|obtain|suffices|show|choose)\b/.test(text) &&
            !/\bby$/.test(text)
          )
            return
        }
      }
      steps.push({ text, start: begin, end: position(finish) })
    }
    start = end + 1
  }
  for (const t of topLevel(body)) {
    if (t[0] === "\n" || t[0] === ";") split(t.index)
  }
  split(body.length)
  return steps
}

// Attributes may contain nested brackets and multi-line documentation.
// A dangling attribute still ends the previous declaration.
const command =
  /(?:^[ \t]*|(?<=\bin)[ \t]+)(?:@\[(?:[^[\]]|\[[^[\]]*\])*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped)\s+)*(class\s+inductive\b|(?:theorem|lemma|def|abbrev|example|axiom|def_wanted|proof_wanted|variables?|notation|infix[lr]?|prefix|postfix|namespace|section|end|open|import|attribute|set_option|include|omit|instance|structure|inductive|class|syntax|macro|alias|export|universes?|deriving|#\w+)\b|(?<=^)@\[)/gm
const declaration =
  /^(theorem|lemma|def|abbrev|example|axiom|def_wanted|proof_wanted|structure|class)$/
const contextual = /^(variables?|notation|infix[lr]?|prefix|postfix|include|omit|open)$/

function headerParts(header: string, record: boolean) {
  let lets = 0
  let colon = -1
  let boundary = header.length
  let body = boundary
  let parent = -1
  const parents: string[] = []
  for (const t of topLevel(header)) {
    if (t[0] === ":" && colon < 0 && parent < 0) colon = t.index
    else if (t[0] === "let") lets++
    else if (t[0] === ":=" && lets) lets--
    else if (record && t[0] === "extends") {
      boundary = t.index
      parent = t.index + t[0].length
    } else if (parent >= 0 && t[0] === ",") {
      parents.push(header.slice(parent, t.index).trim())
      parent = t.index + 1
    } else if (t[0] === ":=" || t[0] === "where" || t[0] === "|") {
      if (parent >= 0) {
        parents.push(header.slice(parent, t.index).trim())
        parent = -1
      } else boundary = t.index
      body = t.index + (t[0] === "|" ? 0 : t[0].length)
      break
    }
  }
  if (parent >= 0) parents.push(header.slice(parent).trim())
  return {
    colon,
    signature: header.slice(0, boundary).trim(),
    conclusion: colon < 0 ? undefined : header.slice(colon + 1, boundary).trim(),
    parents,
    body: header.slice(body).trimStart(),
  }
}

function recordFields(body: string, offset: number, position: Locate) {
  const fields: Field[] = []
  const indent = position(offset).character
  let start = 0
  function push(end: number) {
    const raw = body.slice(start, end).trimEnd()
    const field = raw.replace(/^(?:\s|@\[[^\]]*\]|private\s+)+/, "")
    if (!field || field.endsWith("::")) return
    const name = field.match(/^(?:«[^»]*»|[^\s:()[\]{}]+)/)?.[0] ?? ""
    const pos = position(offset + start + raw.length - field.length)
    const { colon, conclusion } = headerParts(field, false)
    const params = field.slice(name.length, colon).trim()
    if (!name || !conclusion || (params && !/^[({[]/.test(params))) {
      fields.push({ name, type: field, position: pos, unsupported: true })
    } else {
      fields.push({ name, type: params ? `∀ ${params}, ${conclusion}` : conclusion, position: pos })
    }
  }
  for (const t of topLevel(body)) {
    if (t[0] !== "\n") continue
    const next = body.slice(t.index + 1).match(/^[ \t]*(?=\S)/)
    if (!next || next[0].length > indent) continue
    push(t.index)
    start = t.index + 1
  }
  push(body.length)
  return fields
}

export function parseSource(source: string): Declaration[] {
  const { clean, docs } = maskComments(source)
  const lines = [0]
  for (const nl of clean.matchAll(/\n/g)) lines.push(nl.index + 1)
  function position(offset: number) {
    let lo = 0
    let hi = lines.length
    while (hi - lo > 1) {
      const mid = (lo + hi) >>> 1
      if (lines[mid] > offset) hi = mid
      else lo = mid
    }
    return { line: lo, character: offset - lines[lo] }
  }
  let context: string[] = []
  let namespace = ""
  const scopes: { context: string[]; namespace: string }[] = []
  let local: string[] = []
  const commands = [
    ...clean
      .replace(/'"'|"(?:\\[\s\S]|[^"\\])*"/g, (str) => "x".repeat(str.length))
      .matchAll(command),
  ]
  const out: Declaration[] = []
  const names = new Map<string, Declaration[]>()
  for (const [i, match] of commands.entries()) {
    const kind = match[1]
    const start = match.index
    const end = commands[i + 1]?.index ?? clean.length
    const code = clean.slice(start, end).trimEnd()
    const rest = code.slice(match[0].length).trimStart()
    if (contextual.test(kind) && /\s+in$/.test(code)) {
      local.push(code.replace(/\s+in$/, "").trim())
      continue
    }
    if (kind === "set_option" && /\s+in$/.test(code)) continue
    const visible = local.length ? [...context, ...local] : context
    local = []
    if (kind === "section") scopes.push({ context, namespace })
    if (kind === "namespace" || kind === "end") {
      for (const part of rest.split(/\s/)[0].split(".")) {
        if (kind === "namespace") {
          scopes.push({ context, namespace })
          namespace = qualify(namespace, part)
        } else {
          const previous = scopes.pop()
          context = previous?.context ?? []
          namespace = previous?.namespace ?? ""
        }
      }
    }
    if (contextual.test(kind)) context = [...context, code.trim()]
    if (!declaration.test(kind) && kind !== "#check") continue
    const check = kind === "#check"
    const name =
      kind === "example" || check ? "" : (rest.match(/^(?:«[^»]*»|[^\s({[:]+)/)?.[0] ?? "")
    const record = kind === "structure" || kind === "class"
    const parts = headerParts(rest.slice(name.length), record)
    const finish = start + code.length
    const bodyStart = finish - parts.body.length
    let docEnd = start
    while (docEnd && /\s/.test(source[docEnd - 1])) docEnd--
    const d: Declaration = {
      kind: check ? "expr" : kind,
      name,
      namespace,
      doc: check ? "" : (docs.get(docEnd) ?? ""),
      context: visible,
      position: position(check ? start : finish - rest.length),
      end: position(finish),
      signature: check ? rest : parts.signature,
      conclusion: check ? undefined : parts.conclusion,
      code: source.slice(start, finish),
      body: record || check ? "" : parts.body,
      bodyStart: record || check ? undefined : position(bodyStart),
      steps: record || check ? [] : proofSteps(parts.body, bodyStart, position),
    }
    if (record) {
      d.parents = parts.parents
      d.fields = recordFields(parts.body, bodyStart, position)
    }
    if (name) {
      const key = qualify(namespace, name)
      const previous = names.get(key)
      if (previous) previous.push(d)
      else names.set(key, [d])
    }
    files.set(d, names)
    out.push(d)
  }
  if (!commands.length && clean.trim()) {
    out.push({
      kind: "expr",
      name: "",
      doc: "",
      context,
      position: position(0),
      end: position(source.length),
      code: source,
      signature: clean.trim(),
      body: "",
      steps: [],
    })
  }
  return out
}

// Keep a single name index per buffer, outside the serializable declarations.
const files = new WeakMap<Declaration, Map<string, Declaration[]>>()

function qualify(namespace: string, name: string) {
  if (name.startsWith("_root_.")) return name.slice(7)
  return namespace ? `${namespace}.${name}` : name
}

function opened(context: string, name: string) {
  const [command, ns, ...rest] = context.split(/\s+/)
  if (command !== "open" || !ns || ns === "scoped") return []
  if (rest[0]?.startsWith("(")) {
    const selected = rest.join(" ").slice(1, -1).trim().split(/\s+/)
    return selected.includes(name) ? [qualify(ns, name)] : []
  }
  if (rest[0] === "hiding") return rest.slice(1).includes(name) ? [] : [qualify(ns, name)]
  if (rest[0] === "renaming") {
    const pairs = rest.slice(1).join(" ").split(/,\s*/)
    return pairs.flatMap((pair) => {
      const [from, to] = pair.split(/\s*→\s*/)
      return to === name ? [qualify(ns, from)] : []
    })
  }
  return [ns, ...rest].map((prefix) => qualify(prefix, name))
}

function matches(d: Declaration, name: string) {
  const names = files.get(d)
  function prior(key: string) {
    return (names?.get(key) ?? []).filter(
      ({ position }) =>
        position.line < d.position.line ||
        (position.line === d.position.line && position.character < d.position.character),
    )
  }
  if (name.startsWith("_root_.")) return prior(name.slice(7))
  // A declaration in the current namespace shadows those in its parents.
  function local(key: string) {
    for (let ns = d.namespace; ns; ns = ns.split(".").slice(0, -1).join(".")) {
      const candidates = prior(qualify(ns, key))
      if (candidates.length) return candidates
    }
  }
  const nearest = local(name)
  if (nearest) return nearest
  const found = new Set(prior(name))
  for (const context of d.context) {
    if (!context.startsWith("open")) continue
    for (const key of opened(context, name)) {
      for (const other of local(key) ?? prior(key)) found.add(other)
    }
  }
  return [...found]
}

/** Resolve a unique earlier declaration, not an imported name or a local binder. */
export function resolveName(d: Declaration, name: string): Declaration | undefined {
  const choices = matches(d, name)
  return choices.length === 1 ? choices[0] : undefined
}

export function ambiguousName(d: Declaration, name: string): boolean {
  return matches(d, name).length > 1
}

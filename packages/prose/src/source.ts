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
  // [start, end) covers only the comment. source continues through the declaration.
  docstring?: { raw: string; start: number; end: number; source: string }
  signature: string
  body: string
  bodyStart?: Position
  conclusion?: string
  conclusionStart?: Position
  code: string
  steps: Step[]
}

// A prime on an identifier cannot open a character literal (as in f' '' s).
export const literal =
  /(?<![\p{L}\p{M}\p{N}_'])'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^'\\\r\n])'|(?<![\p{L}\p{N}_'])r(#*)"[\s\S]*?"\1|"(?:\\[\s\S]|[^"\\])*"|«[^»]*»/gu

function maskLiterals(text: string) {
  return text.replace(literal, (str) => "x".repeat(str.length))
}

// Keep offsets in UTF-16 code units, the coordinate system used by LSP.
export function maskComments(source: string) {
  const chars = source.split("")
  const docs = new Map<number, number | undefined>()
  let comment = 0
  let depth = 0
  const skip = new RegExp(literal.source, "uy")
  for (let i = 0; i < source.length; i++) {
    skip.lastIndex = i
    if (!depth && skip.test(source)) i = skip.lastIndex - 1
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
        docs.set(i + 2, comment)
      } else if (!depth && source.startsWith("/-!", comment)) {
        // Module documentation is a separate command, not intervening whitespace.
        docs.set(i + 2, undefined)
      }
      chars[i] = chars[i + 1] = " "
      i++
    } else if (depth && source[i] !== "\n") chars[i] = " "
  }
  return { clean: chars.join(""), docs }
}

// Even malformed candidates must stay out of fallback documentation.
function ordinaryDoc(raw: string) {
  return raw
    .slice(3, -2)
    .split("\n")
    .filter((line) => !line.trimStart().startsWith("Prose:"))
    .join("\n")
    .trim()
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
  for (const token of maskLiterals(text).matchAll(
    /<;>|[()[\]{}⟨⟩⦃⦄;\n,↦]|:=?|=>|(?<![\p{L}\p{M}\p{N}_'.])(?:extends|where|let|match|fun)(?![\p{L}\p{M}\p{N}_'.])|(?<!\S)\|(?![|>])/gu,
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

// A syntax quotation can contain an entire command. Attributes can contain
// nested lists. Only hide closed groups, so drafts don't hide later declarations.
function maskGroups(text: string, prefix: "@[" | "`(") {
  const close = prefix === "@[" ? "]" : ")"
  let masked = ""
  let start = 0
  for (let i = text.indexOf(prefix); i >= 0; i = text.indexOf(prefix, start)) {
    let end = i + 2
    let depth = 1
    while (depth && end < text.length) {
      if (text[end] === prefix[1]) depth++
      if (text[end] === close) depth--
      end++
    }
    if (depth) break
    masked += text.slice(start, i + 2) + "x".repeat(end - i - 3) + close
    start = end
  }
  return masked + text.slice(start)
}

const command =
  /(?:^[ \t]*|(?<=\bin)[ \t]+)(?:@\[x*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|meta|local|scoped)\s+)*(class\s+inductive|theorem|lemma|def|abbrev|example|axiom|opaque|def_wanted|proof_wanted|variables?|notation|infix[lr]?|prefix|postfix|namespace|section|mutual|end|open|import|attribute|set_option|include|omit|instance|structure|inductive|class|syntax|macro|macro_rules|elab|elab_rules|run_cmd|alias|export|universes?|deriving|#\w+)(?![\p{L}\p{M}\p{N}_'.])|^(@\[)/gmu
const declaration =
  /^(theorem|lemma|def|abbrev|example|axiom|opaque|def_wanted|proof_wanted|structure|class|inductive|class inductive|instance)$/
const contextual = /^(variables?|notation|infix[lr]?|prefix|postfix|include|omit|open)$/
const syntaxCommand = /^(notation|infix[lr]?|prefix|postfix)$/

function headerParts(header: string, record: boolean, inductive = false) {
  let lets = 0
  let pipe = -1
  let patterns = true
  let colon = -1
  let boundary = header.length
  let body = boundary
  let parent = -1
  const parents: string[] = []
  for (const t of topLevel(header)) {
    if (t[0] === ":" && colon < 0 && parent < 0) colon = t.index
    else if (t[0] === "let") lets++
    else if (t[0] === ":=" && lets) lets--
    else if (t[0] === "match" || t[0] === "fun") {
      // A pattern match in the type is not the declaration's equations.
      patterns = false
    } else if (patterns && t[0] === "|") {
      if (inductive) {
        boundary = body = t.index
        break
      }
      if (pipe < 0) pipe = t.index
    } else if (patterns && pipe >= 0 && (t[0] === "=>" || t[0] === "↦")) {
      // Patterns may span lines or share a right-hand side.
      boundary = body = pipe
      break
    } else if (record && t[0] === "extends") {
      boundary = t.index
      parent = t.index + t[0].length
    } else if (parent >= 0 && t[0] === ",") {
      parents.push(header.slice(parent, t.index).trim())
      parent = t.index + 1
    } else if (t[0] === ":=" || t[0] === "where") {
      if (parent >= 0) {
        parents.push(header.slice(parent, t.index).trim())
        parent = -1
      } else boundary = t.index
      body = t.index + t[0].length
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

// Quoted components may contain spaces and dots. The universe suffix .{u}
// is not part of the name used for lookup or the mathematical signature.
function nameParts(text: string) {
  return Array.from(text.matchAll(/(?:^|\.)(«[^»]*»|[^\s.:«({⦃[]+)/gy), (m) => m[1])
}

// An export or alias introduces a name without a declaration body of its own.
type NameEntry = { position: Position; declaration?: Declaration }

function scopeWords(entry: string) {
  return entry.match(/(?:«[^»]*»|[^\s«(),→-])+|[(),→]|->/gu) ?? []
}

export function parseSource(source: string): Declaration[] {
  const { clean, docs } = maskComments(source)
  function docstringAt(token: number, finish: number) {
    // Walk back over whitespace and ordinary comments, but never another command.
    let end = token
    while (end && /\s/.test(clean[end - 1]) && !docs.has(end)) end--
    const start = docs.get(end)
    if (start !== undefined)
      return { raw: source.slice(start, end), start, end, source: source.slice(start, finish) }
  }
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
  const namespaces = new Set<string>()
  let opens: OpenScopes = []
  let instances = false
  const scopes: { context: string[]; namespace: string; opens: OpenScopes }[] = []
  let local: string[] = []
  const commands = [...maskGroups(maskGroups(maskLiterals(clean), "`("), "@[").matchAll(command)]
  const out: Declaration[] = []
  const names = new Map<string, NameEntry[]>()
  const introduced = new Map<string, number>()
  // A short name in a retained notation may refer to a declaration or a
  // local notation that is no longer visible when the namespace is opened.
  function remember(name: string, line: number) {
    if (!introduced.has(name)) introduced.set(name, line)
  }
  function register(components: string[], at: Position, declaration?: Declaration) {
    if (!components.length) return
    const key = nameKey(qualify(namespace, components.join(".")))
    for (let i = 1; i < components.length; i++) {
      const prefix = components.slice(0, i).join(".")
      if (prefix !== "_root_") namespaces.add(nameKey(qualify(namespace, prefix)))
    }
    remember(nameKey(components[components.length - 1]), at.line)
    const entry = { position: at, declaration }
    const previous = names.get(key)
    if (previous) previous.push(entry)
    else names.set(key, [entry])
  }
  const retained: { scope: string; code: string }[] = []
  for (const [i, match] of commands.entries()) {
    const kind = (match[1] ?? match[2]).replace(/\s+/, " ")
    const start = match.index
    const end = commands[i + 1]?.index ?? clean.length
    const code = clean.slice(start, end).trimEnd()
    let rest = code.slice(match[0].length).trimStart()
    // The source preview cannot reconstruct Lean's instance priorities. Keep
    // the flag at the definition site, including anonymous and local instances.
    if (
      kind === "instance" ||
      /\binstance\b/.test(kind === "attribute" ? code : code.slice(0, match[0].length))
    )
      instances = true
    // Retain syntax that can shadow a mathematical name or operator, not its implementation.
    const headerSyntax = /^(syntax|macro|elab)$/.test(kind) ? code.split("=>", 1)[0].trim() : ""
    const operator =
      headerSyntax &&
      (notationOperators(headerSyntax).length > 0 || notationNames(headerSyntax).length > 0)
    const syntax = syntaxCommand.test(kind) || operator
    const entry = operator ? headerSyntax : code.trim()
    if (syntax) for (const rule of notationNames(entry)) remember(rule.name, position(start).line)
    if ((contextual.test(kind) || operator) && /\s+in$/.test(code)) {
      local.push(code.replace(/\s+in$/, "").trim())
      continue
    }
    if ((kind === "set_option" || kind === "attribute") && /\s+in$/.test(code)) continue
    let visible = context
    let active = opens
    for (const command of local) {
      visible = [...visible, command]
      if (/^open\s/.test(command)) {
        active = openScopes(command, namespace, active, namespaces, position(start))
        visible = withNotation(visible, namespace, active, retained)
      }
    }
    local = []
    // Local notation lives in the lexical context. Global and scoped
    // declarations can also affect later uses outside that context.
    if (syntax && !/\blocal\b/.test(match[0]))
      retained.push({ scope: /\bscoped\b/.test(match[0]) ? nameKey(namespace) : "", code: entry })
    if (kind === "section" || kind === "mutual") {
      scopes.push({ context, namespace, opens })
      context = visible
      opens = active
    }
    if (kind === "namespace" || kind === "end") {
      const path = nameParts(rest)
      for (const part of path.length ? path : [""]) {
        if (kind === "namespace") {
          scopes.push({ context, namespace, opens })
          namespace = qualify(namespace, part)
          namespaces.add(nameKey(namespace))
          opens = active
        } else {
          const previous = scopes.pop()
          context = previous?.context ?? []
          namespace = previous?.namespace ?? ""
          opens = previous?.opens ?? []
        }
      }
    }
    if (kind === "export") {
      const words = scopeWords(rest)
      if (words[1] === "(") {
        for (const id of words.slice(2)) {
          if (id === ")") break
          register(nameParts(id), position(start))
        }
      }
    } else if (kind === "alias") {
      const lhs = rest.split(":=", 1)[0].trim().replace(/^⟨|⟩$/g, "")
      for (const id of scopeWords(lhs)) {
        if (id !== "," && id !== "_") register(nameParts(id), position(start))
      }
    } else if (kind === "open")
      opens = openScopes(entry, namespace, opens, namespaces, position(start))
    if (contextual.test(kind) || operator) context = [...context, entry]
    // Record activation before the next variable, never after its type has been parsed.
    if (kind === "open" || kind === "namespace" || kind === "end")
      context = withNotation(context, namespace, opens, retained)
    if (!declaration.test(kind) && kind !== "#check") continue
    const check = kind === "#check"
    if (kind === "instance") rest = rest.replace(/^\(\s*priority\s*:=\s*[^()]+\)\s*/, "")
    const components = kind === "example" || check ? [] : nameParts(rest)
    const name = components.join(".")
    const header = rest.slice(name.length).replace(/^\.\{[^{}]*\}/, "")
    const record = kind === "structure" || kind === "class"
    const parts = headerParts(header, record, kind.endsWith("inductive"))
    const finish = start + code.length
    const bodyStart = finish - parts.body.length
    const token = start + match[0].search(/\S/)
    const docstring = check ? undefined : docstringAt(token, finish)
    const d: Declaration = {
      kind: check ? "expr" : kind,
      name,
      namespace,
      doc: docstring ? ordinaryDoc(docstring.raw) : "",
      ...(docstring && { docstring }),
      context: visible,
      position: position(check ? start : finish - rest.length),
      end: position(finish),
      signature: check ? rest : parts.signature,
      conclusion: check ? undefined : parts.conclusion,
      conclusionStart:
        !check && parts.conclusion
          ? position(finish - header.slice(parts.colon + 1).trimStart().length)
          : undefined,
      code: source.slice(docstring && docstring.end > start ? token : start, finish),
      body: record || check ? "" : parts.body,
      bodyStart: record || check ? undefined : position(bodyStart),
      steps: record || check ? [] : proofSteps(parts.body, bodyStart, position),
    }
    // A single tactic-valued field has its own initial goal, starting after :=.
    if (kind === "instance" && !/\n\s*[\p{L}_][\p{L}\p{N}_']*\s*:=/u.test(d.body)) {
      const field = d.body.match(/^[\p{L}_][\p{L}\p{N}_']*\s*:=\s*(?=by\b)/u)
      if (field)
        d.steps = proofSteps(d.body.slice(field[0].length), bodyStart + field[0].length, position)
    }
    if (record) {
      d.parents = parts.parents
      d.fields = recordFields(parts.body, bodyStart, position)
    }
    if (name) register(components, d.position, d)
    files.set(d, { names, introduced, opens: active, instances })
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

// Match whole comparison tokens: a declaration's := is not a use of =.
export function mathOperators(text: string) {
  const code = /--|\/-/.test(text) ? maskComments(text).clean : text
  return (
    maskLiterals(code).match(
      /(?<![\p{L}\p{M}\d_'₀-₉])''|↓∩|≃o|→L|<->|->|<=|>=|!=|=>|:=|[<>=≤≥≠∧∨¬→↔∀∃∈∉⊆⊂⊥⊤⊓⊔⨅⨆]/gu,
    ) ?? []
  )
}

export function notationOperators(entry: string) {
  const ops: string[] = []
  if (!/\b(?:notation|infix[lr]?|prefix|postfix|syntax|macro|elab)\b/.test(entry)) return ops
  for (const token of entry.matchAll(/"([^"]*)"|=>/g)) {
    if (token[0] === "=>") break
    ops.push(...mathOperators(token[1]))
  }
  return ops
}

export type Notation = { name: string; value?: string }

function notationNames(entry: string): Notation[] {
  const identifier = /^[\p{L}_][\p{L}\p{M}\d_'.₀-₉]*$/u
  const command = entry.match(
    /^\s*(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped|public|private)\s+)*(notation|infix[lr]?|prefix|postfix|syntax|macro|elab)\b/,
  )
  if (!command) return []
  const body = entry.slice(command[0].length)
  const alias =
    command[1] === "notation" &&
    body.match(
      /^\s*(?::\s*\w+\s*)?(?:\(\s*(?:name|priority)\s*:=\s*[^)]*\)\s*)*"([^"]+)"\s*=>\s*(.+)$/s,
    )
  if (alias && identifier.test(alias[1].trim()))
    return [{ name: nameKey(alias[1].trim()), value: alias[2] }]
  // Pattern literals shadow names too, but their arguments are not section variables.
  const literals: Notation[] = []
  for (const token of body.matchAll(/"([^"]*)"|=>/g)) {
    if (token[0] === "=>") break
    const name = token[1].trim()
    if (identifier.test(name)) literals.push({ name: nameKey(name) })
  }
  return literals
}

// Declaration order alone does not resolve notation priorities. Keep the
// name opaque when more than one active rule can introduce it.
export function notations(d: Declaration, hover?: string | null) {
  const entries = new Map<string, Notation[]>()
  const seen = new Map<string, Notation>()
  for (const entry of d.context) {
    const names = notationNames(entry)
    if (!names.length) continue
    entries.set(entry, names)
    for (const rule of names) {
      const earlier = seen.get(rule.name)
      if (earlier) {
        earlier.value = undefined
        rule.value = undefined
      }
      seen.set(rule.name, rule)
    }
  }
  if (!entries.size) return entries
  const bound = new Set<string>()
  function reserve(text: string) {
    for (const [, group] of text.matchAll(/[({⦃[]([^(){}⦃⦄[\]:]+):/g))
      for (const word of group.trim().split(/\s+/)) bound.add(nameKey(word))
  }
  // Local aliases can depend on earlier section parameters, not on later
  // binders with the same spelling (even if hover prints those first).
  reserve(d.signature)
  const shared: Notation[] = []
  for (const entry of d.context.toReversed()) {
    if (/^variables?\s/.test(entry)) reserve(entry)
    for (const rule of entries.get(entry) ?? []) {
      if (!/^\s*(?:@\[[^\]]*\]\s*)*local\s+notation\b/.test(entry)) shared.push(rule)
      else if (rule.value?.match(/[\p{L}_][\p{L}\p{M}\d_'₀-₉]*/gu)?.some((s) => bound.has(s)))
        rule.value = undefined
      bound.add(rule.name)
    }
  }
  // An open command changes visibility, not the environment in which the
  // notation was defined. Only replay closed literals and unshadowed names.
  if (shared.length) {
    if (hover) reserve(leanBlock(hover) ?? "")
    for (const rule of shared) {
      const target = rule.value?.trim()
      if (!target || /^\d+$/.test(target)) continue
      const line = files.get(d)?.introduced.get(target)
      if (
        !/^[\p{L}_][\p{L}\p{M}\d_'₀-₉]*$/u.test(target) ||
        bound.has(target) ||
        (line !== undefined && line <= d.position.line)
      )
        rule.value = undefined
    }
  }
  return entries
}

// Walk back to each alias's activation point. A use before that point (or
// inside guillemets) denotes an identifier, not the later notation token.
export function usedAliases(d: Declaration, hover?: string | null) {
  const entries = notations(d, hover)
  const rules = new Map<string, string>()
  if (!entries.size) return { rules, collision: false }
  const used = new Set<string>()
  const quoted = new Set<string>()
  function collect(text: string) {
    const plain = text.replace(literal, (token) => {
      if (token.startsWith("«")) quoted.add(nameKey(token))
      return " "
    })
    for (const token of plain.match(/[\p{L}_][\p{L}\p{M}\d_'.₀-₉]*/gu) ?? []) used.add(token)
  }
  let opaque = false
  collect(d.signature)
  collect(d.body)
  if (hover) collect(leanBlock(hover) ?? "")
  for (const entry of d.context.toReversed()) {
    if (/^variables?\s/.test(entry)) collect(entry)
    for (const { name, value } of entries.get(entry) ?? []) {
      if (!used.delete(name)) continue
      if (!value) {
        opaque = true
        continue
      }
      rules.set(name, value)
      collect(value)
    }
  }
  const collision = opaque || [...rules.keys()].some((name) => quoted.has(name) || used.has(name))
  return { rules: new Map([...rules].reverse()), collision }
}

type OpenScopes = {
  position: Position
  path: string
  scoped: boolean
  only?: Map<string, string>
  hidden?: Set<string>
}[]

// Resolve each namespace once, where the open command occurs. Both notation
// activation and declaration lookup use the same paths, with different filters.
function openScopes(
  entry: string,
  namespace: string,
  prior: OpenScopes,
  known: Set<string>,
  position: Position,
) {
  const words = scopeWords(entry)
  const scoped = words[1] === "scoped"
  const targets = words.slice(scoped ? 2 : 1)
  const filter = targets[1]
  let only: Map<string, string> | undefined
  let hidden: Set<string> | undefined
  if (filter === "(") {
    only = new Map()
    for (const item of targets.slice(2, -1)) only.set(nameKey(item), nameKey(item))
  } else if (filter === "renaming") {
    only = new Map()
    for (let i = 2; i + 2 < targets.length; i += 4) {
      if (targets[i + 1] === "→" || targets[i + 1] === "->")
        only.set(nameKey(targets[i + 2]), nameKey(targets[i]))
    }
  } else if (filter === "hiding") hidden = new Set(targets.slice(2).map(nameKey))

  const active = [...prior]
  const current = nameParts(nameKey(namespace))
  const prefixes = only || hidden ? targets.slice(0, 1) : targets
  for (const target of prefixes) {
    const key = nameKey(target)
    const paths = new Set<string>()
    if (key.startsWith("_root_.")) paths.add(key.slice(7))
    else {
      for (let i = current.length; i >= 0; i--) {
        const candidate = qualify(current.slice(0, i).join("."), key)
        if (known.has(candidate)) {
          paths.add(candidate)
          break
        }
      }
      // Only full opens participate in resolving subsequent namespaces.
      for (const previous of active) {
        if (previous.scoped || previous.only) continue
        const candidate = qualify(previous.path, key)
        if (known.has(candidate)) paths.add(candidate)
      }
      if (!paths.size) paths.add(key)
    }
    for (const path of paths) active.push({ path, scoped, only, hidden, position })
  }
  return active
}

function withNotation(
  context: string[],
  namespace: string,
  active: OpenScopes,
  retained: { scope: string; code: string }[],
) {
  if (!retained.length) return context
  const current = nameKey(namespace)
  const extra = retained.filter(
    ({ scope, code }) =>
      !context.includes(code) &&
      (!scope ||
        current === scope ||
        current.startsWith(scope + ".") ||
        active.some((open) => !open.only && open.path === scope)),
  )
  return extra.length ? [...context, ...extra.map((s) => s.code)] : context
}

// Keep a single name index per buffer, outside the serializable declarations.
const files = new WeakMap<
  Declaration,
  {
    names: Map<string, NameEntry[]>
    introduced: Map<string, number>
    opens: OpenScopes
    instances: boolean
  }
>()

export function hasInstanceCommands(d: Declaration) {
  return files.get(d)?.instances ?? true
}

// Treat a checked proof-bearing definition as a claim without losing its scope.
export function asClaim(d: Declaration) {
  const claim = { ...d, kind: "theorem" }
  const file = files.get(d)
  if (file) files.set(claim, file)
  return claim
}

function qualify(namespace: string, name: string) {
  if (name.startsWith("_root_.")) return name.slice(7)
  return namespace ? `${namespace}.${name}` : name
}

// Only unquote ordinary identifiers in lookup keys. Keep source spelling for
// offsets and preserve components like «a.b» and «1» as distinct names.
export function nameKey(name: string) {
  if (!name.includes("«")) return name
  return name.replace(/(^|\.)«([\p{L}_][\p{L}\p{M}\d_'₀-₉]*)»(?=\.|$)/gu, "$1$2")
}

function matches(d: Declaration, spelling: string) {
  const name = nameKey(spelling)
  const file = files.get(d)
  if (!file) return []
  const { names, opens } = file
  function prior(key: string, at = d.position) {
    return (names.get(nameKey(key)) ?? [])
      .filter(
        ({ position }) =>
          position.line < at.line ||
          (position.line === at.line && position.character < at.character),
      )
      .map((entry) => entry.declaration)
  }
  if (name.startsWith("_root_.")) return prior(name.slice(7))
  // A declaration in the current namespace shadows those in its parents.
  function local(key: string) {
    for (let ns = d.namespace; ns; ns = nameParts(ns).slice(0, -1).join(".")) {
      const candidates = prior(qualify(ns, key))
      if (candidates.length) return candidates
    }
  }
  const nearest = local(name)
  if (nearest) return nearest
  const found = new Set(prior(name))
  for (const open of opens) {
    if (open.scoped || open.hidden?.has(name)) continue
    const original = open.only ? open.only.get(name) : name
    if (!original) continue
    // An explicit selection binds its target at the open command. Even an
    // imported target shadows a builtin with the same local spelling.
    const entries = prior(qualify(open.path, original), open.only ? open.position : d.position)
    if (open.only && !entries.length) found.add(undefined)
    for (const other of entries) found.add(other)
  }
  return [...found]
}

/** Resolve a unique earlier declaration, not an imported name or a local binder. */
export function resolveName(d: Declaration, name: string): Declaration | undefined {
  const choices = matches(d, name)
  return choices.length === 1 ? choices[0] : undefined
}

export function ambiguousName(d: Declaration, name: string): boolean {
  const choices = matches(d, name)
  return choices.length > 1 || choices.includes(undefined)
}

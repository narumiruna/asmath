import type { Position } from "./lean.ts"

export type Step = { text: string; start: Position; end: Position }
export type Declaration = {
  kind: string
  name: string
  position: Position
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
  let depth = 0
  let quoted = false
  for (let i = 0; i < source.length; i++) {
    if (quoted) {
      if (source[i] === "\\") i++
      else if (source[i] === '"') quoted = false
    } else if (!depth && source[i] === '"') quoted = true
    else if (!depth && source.startsWith("--", i)) {
      while (i < source.length && source[i] !== "\n") chars[i++] = " "
    } else if (source.startsWith("/-", i)) {
      depth++
      chars[i] = chars[i + 1] = " "
      i++
    } else if (depth && source.startsWith("-/", i)) {
      depth--
      chars[i] = chars[i + 1] = " "
      i++
    } else if (depth && source[i] !== "\n") chars[i] = " "
  }
  return chars.join("")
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

function proofSteps(body: string, offset: number, position: (i: number) => Position) {
  const by = body.match(/^by\b/)
  if (!by) return []
  const steps: Step[] = []
  let start = by[0].length
  let depth = 0
  function push(end: number) {
    const part = body.slice(start, end).trimEnd()
    const text = part.replace(/^(?:\s|·)+/u, "")
    if (!text) return
    const finish = offset + start + part.length
    steps.push({ text, start: position(finish - text.length), end: position(finish) })
  }
  for (const token of body.matchAll(/"(?:\\.|[^"\\])*"|<;>|[()[\]{}⟨⟩;\n]/g)) {
    const t = token[0]
    if ("([{⟨".includes(t)) depth++
    else if (")]}⟩".includes(t)) depth = Math.max(0, depth - 1)
    else if (!depth && (t === "\n" || t === ";")) {
      if (t === "\n" && /(?:^|\s)(?:exact|apply|:=)\s*$/.test(body.slice(start, token.index)))
        continue
      push(token.index)
      start = token.index + 1
    }
  }
  push(body.length)
  return steps
}

const command =
  /^[ \t]*(?:@\[[^\n]*?\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|local)\s+)*(theorem|lemma|def|abbrev|example|axiom|def_wanted|proof_wanted|variable[s]?|notation|namespace|section|end|open|import|attribute|set_option|include|omit|instance|structure|inductive|class|syntax|macro|#\w+)\b/gm
const declaration = /^(theorem|lemma|def|abbrev|example|axiom|def_wanted|proof_wanted)$/

export function parseSource(source: string): Declaration[] {
  const clean = maskComments(source)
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
  const context: string[] = []
  const scopes: number[] = []
  let local: string[] = []
  const commands = [...clean.matchAll(command)]
  const out: Declaration[] = []
  for (const [i, match] of commands.entries()) {
    const kind = match[1]
    const start = match.index
    const end = commands[i + 1]?.index ?? clean.length
    const code = clean.slice(start, end).trimEnd()
    if (kind === "namespace" || kind === "section") scopes.push(context.length)
    if (kind === "end") context.length = scopes.pop() ?? 0
    if (/^(variables?|notation|open)$/.test(kind)) {
      if (/\s+in$/.test(code)) local.push(code.replace(/\s+in$/, "").trim())
      else context.push(code.trim())
    }
    if (!declaration.test(kind) && kind !== "#check") continue
    const rest = code.slice(match[0].length).trimStart()
    if (kind === "#check") {
      out.push({
        kind: "expr",
        name: "",
        doc: "",
        context: [...context, ...local],
        position: position(start),
        code: source.slice(start, start + code.length),
        signature: rest,
        body: "",
        steps: [],
      })
      local = []
      continue
    }
    const name = kind === "example" ? "" : (rest.match(/^(?:«[^»]*»|[^\s({[:]+)/)?.[0] ?? "")
    const header = rest.slice(name.length)
    let depth = 0
    let lets = 0
    let colon = -1
    let boundary = header.length
    let body = ""
    for (const t of header.matchAll(/"(?:\\.|[^"\\])*"|[()[\]{}⟨⟩]|:=?|\b(?:where|let)\b/g)) {
      if ("([{⟨".includes(t[0])) depth++
      else if (")]}⟩".includes(t[0])) depth--
      else if (!depth && t[0] === ":" && colon < 0) colon = t.index
      else if (!depth && t[0] === "let") lets++
      else if (!depth && t[0] === ":=" && lets) lets--
      else if (!depth && (t[0] === ":=" || t[0] === "where")) {
        boundary = t.index
        body = header.slice(boundary + t[0].length).trimStart()
        break
      }
    }
    const preceding = source.slice(commands[i - 1]?.index ?? 0, start).trimEnd()
    const docStart = preceding.lastIndexOf("/--")
    const doc =
      docStart >= 0 && preceding.endsWith("-/") ? preceding.slice(docStart + 3, -2).trim() : ""
    out.push({
      kind,
      name,
      doc,
      context: [...context, ...local],
      position: position(start + code.length - rest.length),
      signature: header.slice(0, boundary).trim(),
      body,
      code: source.slice(start, start + code.length),
      bodyStart: position(start + code.length - body.length),
      conclusion: colon < 0 ? undefined : header.slice(colon + 1, boundary).trim(),
      steps: proofSteps(body, start + code.length - body.length, position),
    })
    local = []
  }
  if (!commands.length && clean.trim()) {
    out.push({
      kind: "expr",
      name: "",
      doc: "",
      context,
      position: position(0),
      code: source,
      signature: clean.trim(),
      body: "",
      steps: [],
    })
  }
  return out
}

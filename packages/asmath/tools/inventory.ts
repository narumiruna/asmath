import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { join } from "node:path"
import { isDeepStrictEqual } from "node:util"
import { fileOptions } from "../src/file-options.ts"
import type { Position } from "../src/lean.ts"
import type { Declaration } from "../src/source.ts"

type Range = { start: Position; end: Position }
type Item = Range & { kind: string; proof?: boolean | null; instanceKeyword?: Range }
type Constant = {
  name: string
  userName: string
  kind: string
  selection: Range | null
  projectionOf?: string
  auxiliary: boolean
  internal: boolean
  instance: boolean
  proof: boolean | null
  sorry: boolean
}
type Command = Item & {
  identifier?: Range
  dual?: { source: string; target: string; selection: Range }
  items: Item[]
  declarations: Constant[]
  sorry: boolean
  failed: boolean
  guarded: boolean
}
export type Inventory = {
  module?: string
  commands: Command[]
  errors: string[]
  imports: string[]
}

export function inventory(
  input: string,
  file: string,
  project?: string,
  setup = fileOptions(file, project),
): Inventory {
  const args = ["--run", join(import.meta.dirname, "Inventory.lean"), ...setup.args, file]
  const output = execFileSync(
    project ? "lake" : "lean",
    project ? ["env", "lean", ...args] : args,
    {
      cwd: project,
      input,
      encoding: "utf8",
      timeout: 120_000,
      maxBuffer: 64 << 20,
      env: { ...process.env, LEAN_NUM_THREADS: "2" },
    },
  )
  const line = output.trimEnd().split("\n").at(-1) ?? ""
  const prefix = "ASMATH_INVENTORY:"
  assert(line.startsWith(prefix), "Lean inventory did not finish")
  const result: Inventory = JSON.parse(line.slice(prefix.length))
  assert(
    Array.isArray(result.commands) &&
      Array.isArray(result.errors) &&
      (result.errors.length || Array.isArray(result.imports)),
  )
  if (setup.module && !result.errors.length)
    assert.equal(result.module, setup.module, "Wrong inventory module")
  return result
}

function compare(a: Position, b: Position) {
  return a.line - b.line || a.character - b.character
}

export function selectsInstanceKeyword(item: Item, selection: Range) {
  const { start, end } = selection
  return (
    item.kind === "Lean.Parser.Command.instance" &&
    isDeepStrictEqual(selection, item.instanceKeyword) &&
    Number.isSafeInteger(start.line) &&
    start.line >= 0 &&
    Number.isSafeInteger(start.character) &&
    start.character >= 0 &&
    Number.isSafeInteger(end.character) &&
    end.line === start.line &&
    end.character - start.character === "instance".length
  )
}

function contains(range: Range, p: Position) {
  return compare(range.start, p) <= 0 && compare(p, range.end) < 0
}

type Row = Pick<Declaration, "kind" | "name" | "namespace" | "position" | "end">

function nameMatches(row: Row, userName: string) {
  const qualified = row.name.startsWith("_root_.")
    ? row.name.slice(7)
    : [row.namespace, row.name].filter(Boolean).join(".")
  // Lean prints «Prop» as Prop. Never turn a dot inside a component into a
  // separator, or a quoted string of digits into a numeric name component.
  return (
    qualified === userName ||
    qualified.replace(/(^|\.)«([A-Za-z_][A-Za-z_0-9']*)»(?=\.|$)/g, "$1$2") === userName
  )
}

export function isDeclarationItem(item: Item) {
  return /\.(?:theorem|lemma|definition|abbrev|instance|inductive|classInductive|opaque|structure|class|axiom)$/.test(
    item.kind,
  )
}

function kindMatches(row: Row, syntax: Item, constant?: Constant) {
  const { kind, position } = row
  // Lean parses both keywords as structure. Only accept class when the name
  // follows "class " exactly: a structure keyword would not fit in this span.
  if (syntax.kind === "Lean.Parser.Command.structure") {
    const width =
      position.line === syntax.start.line ? position.character - syntax.start.character : null
    if (kind === "class") return constant?.kind === "inductive" && width === "class ".length
    if (kind === "structure" && width !== null && width < "structure".length) return false
  }
  const rowKind =
    kind === "def" ? "definition" : kind === "class inductive" ? "classInductive" : kind
  return syntax.kind.split(".").at(-1) === rowKind
}

// Match in both directions. A generated dual must not borrow the article of
// its source theorem, even when Lean gives them the same source command.
export function align(commands: Command[], rows: Row[]) {
  const byName = Map.groupBy(
    commands.flatMap((cmd) => cmd.declarations),
    (c) => c.name,
  )
  const issues: string[] = []
  const pairs = commands.map((cmd, index) => {
    const matches = (range: Range) =>
      rows.flatMap((row, i) => (contains(range, row.position) ? [i] : []))
    const inside = matches(cmd)
    let anonymousOrdinal = 0
    function pair(id: string, candidates: number[], syntax?: Item, constant?: Constant) {
      // Preserve the old display ID. Anonymous identity must not depend on
      // unrelated syntax items, nor named identity on the order of constants.
      const itemId = constant
        ? { commandIndex: index, fullName: constant.name }
        : { commandIndex: index, anonymousOrdinal: anonymousOrdinal++ }
      const selected = constant?.selection ?? syntax
      const range = selected ? { start: selected.start, end: selected.end } : null
      const syntaxKind = (syntax ?? cmd).kind
      const semanticProof = (constant ? constant.proof : syntax?.proof) ?? null
      const proof = constant?.kind === "axiom" ? false : semanticProof
      if (proof === null) issues.push(`unknown proof obligation: ${index}/${id}`)
      let row: number | null = null
      if (constant && byName.get(id)?.length !== 1)
        issues.push(`duplicate identity: ${index}/${id}`)
      else if (!candidates.length) issues.push(`missing: ${index}/${id}`)
      else if (candidates.length !== 1) issues.push(`duplicate: ${index}/${id}`)
      else {
        const i = candidates[0]
        const { end } = rows[i]
        const expected = (syntax ?? cmd).end
        // Keep the link for proof and source-status diagnostics, even on a mismatch.
        row = i
        if (!end || compare(end, expected) > 0) issues.push(`overrun: ${index}/${id}`)
        else if (compare(end, expected) < 0) issues.push(`underrun: ${index}/${id}`)
        if (syntax && !kindMatches(rows[i], syntax, constant))
          issues.push(`wrong kind: ${index}/${id}`)
      }
      return { id, row, proof, itemId, range, syntaxKind, semanticProof }
    }
    const entries = cmd.declarations.flatMap((c) => {
      if (c.auxiliary) return []
      if (!c.selection && c.internal) {
        issues.push(`unclassified: ${index}/${c.name}`)
        return []
      }
      const owners = cmd.items.filter(
        (item) => c.selection && contains(item, c.selection.start) && isDeclarationItem(item),
      )
      const [syntax] = owners
      const candidates = inside.filter((i) => {
        const row = rows[i]
        if (!c.selection) return false
        const { start, end } = c.selection
        if (row.name) return compare(start, row.position) === 0 && nameMatches(row, c.userName)
        // For an anonymous instance Lean selects the keyword itself. A dual
        // generated by an attribute may also be an instance, but selects the attribute.
        return (
          c.instance &&
          row.kind === "instance" &&
          owners.length === 1 &&
          selectsInstanceKeyword(syntax, c.selection) &&
          (!cmd.identifier || isDeepStrictEqual(c.selection, cmd.identifier)) &&
          compare(end, row.position) <= 0 &&
          contains(syntax, row.position)
        )
      })
      return [pair(c.name, candidates, syntax, c)]
    })
    for (const [n, item] of cmd.items.entries()) {
      if (item.kind === "Lean.Parser.Command.example")
        entries.push(
          pair(
            `example:${n}`,
            matches(item).filter((i) => rows[i].kind === "example"),
            item,
          ),
        )
    }
    if (cmd.failed || cmd.guarded || cmd.sorry) issues.push(`source status: ${index}`)
    if (
      !entries.length &&
      !/^(?:Lean\.Parser\.Module\.|Lean\.Parser\.Command\.(?:namespace|section|end|variable|open|universe|set_option|include|omit)$)/.test(
        cmd.kind,
      )
    )
      issues.push(`unclassified command: ${index}`)
    return entries
  })
  // No first-wins choice when two Lean items claim the same row.
  const byRow = Map.groupBy(pairs.flat(), (p) => p.row)
  for (const i of rows.keys()) {
    const claims = byRow.get(i)
    if (claims?.length === 1) continue
    for (const claim of claims ?? []) {
      issues.push(`duplicate: ${claim.itemId.commandIndex}/${claim.id}`)
      claim.row = null
    }
    issues.push(`unexpected row: ${i}`)
  }
  return { pairs, issues }
}

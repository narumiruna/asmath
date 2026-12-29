import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { join } from "node:path"
import type { Position } from "../src/lean.ts"
import type { Declaration } from "../src/source.ts"

type Range = { start: Position; end: Position }
type Item = Range & { kind: string; proof?: boolean | null }
type Constant = {
  name: string
  userName: string
  kind: string
  selection: Range | null
  auxiliary: boolean
  internal: boolean
  instance: boolean
  proof: boolean | null
  sorry: boolean
}
type Command = Item & {
  items: Item[]
  declarations: Constant[]
  sorry: boolean
  failed: boolean
  guarded: boolean
}
export type Inventory = { commands: Command[]; errors: string[]; imports: string[] }

export function inventory(input: string, file: string, project?: string): Inventory {
  const args = ["--run", join(import.meta.dirname, "Inventory.lean"), file]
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
  return result
}

function compare(a: Position, b: Position) {
  return a.line - b.line || a.character - b.character
}

function contains(range: Range, p: Position) {
  return compare(range.start, p) <= 0 && compare(p, range.end) < 0
}

type Row = Pick<Declaration, "kind" | "name" | "namespace" | "position" | "end">

// Match in both directions. A generated dual must not borrow the article of
// its source theorem, even when Lean gives them the same source command.
export function align(commands: Command[], rows: Row[]) {
  const claimed = new Set<number>()
  const issues: string[] = []
  const pairs = commands.map((cmd, index) => {
    const matches = (range: Range) =>
      rows.flatMap((row, i) => (contains(range, row.position) ? [i] : []))
    const inside = matches(cmd)
    function pair(id: string, candidates: number[], proof: boolean | null, syntax?: Item) {
      if (proof === null) issues.push(`unknown proof obligation: ${index}/${id}`)
      const [i] = candidates
      if (!candidates.length) issues.push(`missing: ${index}/${id}`)
      else if (candidates.length !== 1 || claimed.has(i)) issues.push(`duplicate: ${index}/${id}`)
      else {
        claimed.add(i)
        const { end, kind } = rows[i]
        const expected = (syntax ?? cmd).end
        if (!end || compare(end, expected) > 0) issues.push(`overrun: ${index}/${id}`)
        else if (compare(end, expected) < 0) issues.push(`underrun: ${index}/${id}`)
        if (syntax) {
          const sourceKind = syntax.kind.split(".").at(-1)
          const rowKind =
            kind === "def" ? "definition" : kind === "class inductive" ? "classInductive" : kind
          if (sourceKind !== rowKind) issues.push(`wrong kind: ${index}/${id}`)
        }
        return { id, row: i, proof }
      }
      return { id, row: null, proof }
    }
    const entries = cmd.declarations.flatMap((c) => {
      if (c.auxiliary) return []
      if (!c.selection && c.internal) {
        issues.push(`unclassified: ${index}/${c.name}`)
        return []
      }
      const candidates = inside.filter((i) => {
        const row = rows[i]
        if (!row.name)
          return (
            c.instance &&
            row.kind === "instance" &&
            cmd.declarations.filter((d) => d.instance).length === 1
          )
        const qualified = row.name.startsWith("_root_.")
          ? row.name.slice(7)
          : [row.namespace, row.name].filter(Boolean).join(".")
        return (
          qualified === c.userName &&
          !!c.selection &&
          compare(c.selection.start, row.position) === 0
        )
      })
      const syntax = cmd.items.find(
        (item) =>
          c.selection &&
          contains(item, c.selection.start) &&
          /\.(?:theorem|lemma|definition|abbrev|instance|inductive|classInductive|opaque|structure|class|axiom)$/.test(
            item.kind,
          ),
      )
      return [pair(c.name, candidates, c.kind === "axiom" ? false : (c.proof ?? null), syntax)]
    })
    for (const [n, item] of cmd.items.entries()) {
      if (item.kind === "Lean.Parser.Command.example")
        entries.push(
          pair(
            `example:${n}`,
            matches(item).filter((i) => rows[i].kind === "example"),
            item.proof ?? null,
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
  for (const i of rows.keys()) if (!claimed.has(i)) issues.push(`unexpected row: ${i}`)
  return { pairs, issues }
}

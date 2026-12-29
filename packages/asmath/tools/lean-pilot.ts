import assert from "node:assert/strict"
import { join } from "node:path"
import { isDeepStrictEqual } from "node:util"
import { extractFile, renderConclusion, renderProof } from "../src/ir.ts"
import { modifiedModules, pin, source, verify } from "./corpus.ts"
import { type Inventory, inventory, isDeclarationItem } from "./inventory.ts"

type Rows = ReturnType<typeof extractFile>["rows"]
type Command = Inventory["commands"][number]
type Range = Pick<Command, "start" | "end">

function encloses(outer: Range, inner: Range) {
  function before(a: Range["start"], b: Range["start"]) {
    return a.line < b.line || (a.line === b.line && a.character <= b.character)
  }
  return before(outer.start, inner.start) && before(inner.end, outer.end)
}

function location({ start }: Range) {
  return `${start.line}:${start.character}`
}

// Cross-check the summary against the placeholders and guards recorded by Inventory.lean.
const incompleteSyntax = new Set([
  "Lean.Parser.Term.sorry",
  "Lean.Parser.Tactic.tacticSorry",
  "Lean.Parser.Tactic.tacticAdmit",
  "Lean.guardMsgsCmd",
  "Lean.guardPanicCmd",
])

function checkedCommand(cmd: Command) {
  return (
    cmd.sorry === false &&
    cmd.failed === false &&
    cmd.guarded === false &&
    !incompleteSyntax.has(cmd.kind) &&
    !cmd.items.some((item) => incompleteSyntax.has(item.kind)) &&
    cmd.declarations.every((c) => c.sorry === false)
  )
}

// A structure and its constructor can share a selection. Only the inductive
// declaration owns the fields, and Lean supplies the projection's parent.
function outerDeclaration(cmd: Command, syntax: Command["items"]) {
  const { identifier } = cmd
  if (!identifier || !encloses(cmd, identifier)) return
  const items = syntax.filter((i) => encloses(cmd, i) && encloses(i, identifier))
  if (items.length !== 1) return
  const [item] = items
  const structure = item.kind === "Lean.Parser.Command.structure"
  const kind = item.kind === "lemma" ? "Lean.Parser.Command.theorem" : item.kind
  const owners = cmd.declarations.filter(
    (c) =>
      c.auxiliary === false &&
      c.projectionOf === undefined &&
      isDeepStrictEqual(c.selection, identifier) &&
      (structure ? c.kind === "inductive" : kind === `Lean.Parser.Command.${c.kind}`),
  )
  if (owners.length === 1) return { item, owner: owners[0], structure }
}

// The inventory, not the extractor, determines how many named source theorems to expect.
export function alignTheorems(commands: Command[], rows: Rows) {
  const all = commands.flatMap((cmd) => cmd.declarations)
  const names = Map.groupBy(all, (c) => c.name)
  const selections = Map.groupBy(
    all.flatMap((c) => (c.kind === "theorem" && !c.auxiliary && c.selection ? [c.selection] : [])),
    location,
  )
  const byName = Map.groupBy(rows, (row) => row.conclusion.name)
  const claimed = new Set<Rows[number]>()
  const issues: string[] = []
  const unlocated: { commandIndex: number; fullName: string }[] = []
  const theorems = commands.flatMap((cmd, commandIndex) => {
    const checked = checkedCommand(cmd)
    const checkedTheorem = (c: Command["declarations"][number]) =>
      checked && c.auxiliary === false && c.proof === true
    const constants = cmd.declarations.filter((c) => c.kind === "theorem" && !c.auxiliary)
    // Mathlib's `lemma` is a command macro, including inside `open … in`.
    const syntax =
      cmd.kind === "lemma"
        ? [cmd]
        : cmd.items.filter((item) => item.kind === "lemma" || isDeclarationItem(item))
    const outer = outerDeclaration(cmd, syntax)
    const items = syntax.filter(
      (item) => item.kind === "lemma" || item.kind === "Lean.Parser.Command.theorem",
    )
    for (const c of constants) {
      const range = c.selection
      if (!range) {
        unlocated.push({ commandIndex, fullName: c.name })
        if (!outer || !isDeepStrictEqual(outer.item.end, cmd.end))
          issues.push(`${commandIndex}/${c.name}: missing theorem selection`)
      } else if (!items.some((item) => encloses(item, range))) {
        if (
          !outer?.structure ||
          c.projectionOf !== outer.owner.name ||
          !isDeepStrictEqual(outer.item.end, cmd.end) ||
          !encloses(outer.item, range) ||
          selections.get(location(range))?.length !== 1
        ) {
          issues.push(`${commandIndex}/${c.name}: missing declaration syntax`)
        } else if (!checkedTheorem(c)) {
          issues.push(`${commandIndex}/${c.name}: incomplete or unchecked projection`)
        } else if (!byName.has(c.name)) {
          issues.push(`${commandIndex}/${c.name}: missing projection output`)
        }
      }
    }
    return items.map((item) => {
      const candidates = constants.filter((c) => c.selection && encloses(item, c.selection))
      const c = candidates.length === 1 ? candidates[0] : undefined
      const id = {
        commandIndex,
        fullName: c?.name,
        selection: c?.selection ?? { start: item.start, end: item.end },
      }
      const fail = (reason: string) => {
        issues.push(`${commandIndex}/${c?.name ?? item.kind}: ${reason}`)
        return { id, reason }
      }
      if (!c?.selection || !encloses(cmd, item) || names.get(c.name)?.length !== 1)
        return fail("missing or ambiguous declaration")
      if (c.projectionOf !== undefined) return fail("projection in theorem syntax")
      if (selections.get(location(c.selection))?.length !== 1) return fail("duplicate selection")
      if (outer?.owner !== c) return fail("wrong declaration identifier")
      if (items.filter((it) => c.selection && encloses(it, c.selection)).length !== 1)
        return fail("ambiguous source")
      if (!checkedTheorem(c)) return fail("incomplete or unchecked source")
      const matches = byName.get(c.name)
      if (!matches) return fail("missing output")
      if (matches.length !== 1) return fail("duplicate output")
      const [row] = matches
      if (!isDeepStrictEqual(row.selection, c.selection)) return fail("wrong selection")
      claimed.add(row)
      const ir = row.conclusion
      return { id, ir, statement: renderConclusion(ir) ?? null, proof: renderProof(ir) ?? null }
    })
  })
  // A structure can generate theorem-valued projections with their own selections.
  const other = rows
    .filter((r) => !claimed.has(r))
    .map((row) => {
      const name = row.conclusion.name
      const decls = names.get(name)
      if (
        decls?.length !== 1 ||
        byName.get(name)?.length !== 1 ||
        decls[0].kind !== "theorem" ||
        decls[0].auxiliary !== false ||
        !isDeepStrictEqual(decls[0].selection, row.selection)
      )
        issues.push(`unexpected output: ${name}`)
      return row
    })
  return { theorems, other, unlocated, issues }
}

function pilot(root: string, paths: string[]) {
  assert(paths.length, "Expected a trusted project and one or more relative source paths")
  const manifest = pin(root, paths)
  const before = modifiedModules(manifest)
  const imports = new Set<string>()
  const results = manifest.files.map((file) => {
    const code = source(manifest, file)
    const path = join(manifest.root, file.path)
    let commands: Command[] = []
    let stage = "inventory"
    try {
      const independent = inventory(code, path, manifest.project)
      commands = independent.commands
      for (const name of independent.imports ?? []) imports.add(name)
      if (independent.errors.length) throw new Error(independent.errors.join("\n"))
      const expected = independent.module
      assert(typeof expected === "string" && expected.length > 0, "Missing inventory module")
      stage = "extract"
      const { rows, module, request, ...timing } = extractFile(
        code,
        path,
        manifest.project,
        expected,
      )
      const start = performance.now()
      const aligned = alignTheorems(commands, rows)
      const renderAndAlignMs = performance.now() - start
      return { file, module, request, ...aligned, timing: { ...timing, renderAndAlignMs } }
    } catch (error) {
      const missing = alignTheorems(commands, [])
      return { file, ...missing, errors: [`${stage}: ${String(error)}`] }
    }
  })
  verify(manifest, imports, before)
  console.log(JSON.stringify({ manifest, results }))
  if (results.some((r) => "errors" in r || r.issues.length)) process.exitCode = 1
}

if (import.meta.main) pilot(process.argv[2], process.argv.slice(3))

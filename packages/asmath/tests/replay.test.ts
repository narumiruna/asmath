import assert from "node:assert/strict"
import { copyFileSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import test from "node:test"
import { parseSource } from "../src/source.ts"
import {
  buildStamp,
  checkImports,
  type Manifest,
  merge,
  openRun,
  readShard,
  writeShard,
} from "../tools/corpus.ts"
import { align, type Inventory } from "../tools/inventory.ts"

test("only a complete, nonduplicated set of results for the same inputs can be merged", (t) => {
  const dir = mkdtempSync(join(tmpdir(), "asmath-results-"))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const files = ["A.lean", "B.lean"].map((path) => ({ path, blob: "same-source" }))
  const run = { id: "candidate", files } as Manifest
  openRun(dir, run)
  assert.throws(() => openRun(dir, { ...run, id: "other" }), /manifest mismatch/)
  const [a, b] = files
  writeShard(dir, run, a, { errors: ["timeout"] })
  assert.deepEqual(readShard(dir, run, a), { errors: ["timeout"] })
  assert.equal(readShard(dir, run, b), undefined)
  assert.throws(() => [...merge(dir, run)], /Missing/)
  writeFileSync(join(dir, ".pending", "interrupted"), "{")
  writeShard(dir, run, a, { errors: [], ok: 1 })
  assert.throws(() => writeShard(dir, run, a, { errors: [], ok: 9 }), /EEXIST/)
  writeShard(dir, run, b, { errors: [], ok: 2 })
  openRun(dir, run)
  assert.deepEqual(
    [...merge(dir, run)].map((r) => r.result),
    [
      { errors: [], ok: 1 },
      { errors: [], ok: 2 },
    ],
  )
  assert.throws(() => [...merge(dir, { ...run, files: [a, a] })], /Duplicate/)
  assert.throws(() => readShard(dir, { ...run, id: "previous" }, a), /Wrong revision/)
  const [first, second] = readdirSync(dir)
    .filter((f) => /^[a-f0-9]{64}\.json$/.test(f))
    .map((f) => join(dir, f))
  copyFileSync(first, join(dir, "duplicate.json"))
  assert.throws(() => [...merge(dir, run)], /duplicate/)
  rmSync(join(dir, "duplicate.json"))
  copyFileSync(first, second)
  assert.throws(() => [...merge(dir, run)])
  writeFileSync(join(dir, "INVALID"), "changed inputs")
  assert.throws(() => openRun(dir, run), /Invalidated/)
})

test("a changed import or rebuilt module invalidates the run, not an unrelated draft", (t) => {
  const dir = mkdtempSync(join(tmpdir(), "asmath-build-"))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const stamp = () => buildStamp([dir], dir, new Set(["Draft.lean"]))
  writeFileSync(join(dir, "Dependency.olean"), "old")
  const old = stamp()
  writeFileSync(join(dir, "Draft.olean"), "unrelated")
  assert.equal(stamp(), old)
  writeFileSync(join(dir, "Dependency.olean"), "replacement")
  assert.notEqual(stamp(), old)
  const imported = new Set(["Dependency"])
  checkImports(imported, ["Draft"])
  assert.throws(() => checkImports(imported, ["Dependency"]), /Modified import/)
})

test("a generated partner cannot reuse the original article, and duplicates are not matches", () => {
  const rows = parseSource(
    "theorem left : True := by trivial\nexample : True := by trivial\nexample : True := by trivial",
  )
  const ranges = rows.map((r) => ({ start: { line: r.position.line, character: 0 }, end: r.end! }))
  const commands: Inventory["commands"] = ranges.map((range, i) => ({
    ...range,
    kind: "Lean.Parser.Command.declaration",
    sorry: false,
    guarded: false,
    failed: false,
    items: [
      {
        ...range,
        kind: i ? "Lean.Parser.Command.example" : "Lean.Parser.Command.theorem",
        proof: true,
      },
    ],
    declarations: i
      ? []
      : ["left", "right"].map((name) => ({
          kind: "theorem",
          proof: true,
          name,
          userName: name,
          selection: { start: rows[0].position, end: range.end },
          instance: false,
          internal: false,
          auxiliary: false,
          sorry: false,
        })),
  }))
  const report = align(commands, rows)
  assert.deepEqual(
    report.pairs.flat().map(({ row }) => row),
    [0, null, 1, 2],
  )
  assert.deepEqual(report.issues, ["missing: 0/right"])
  const truncated = align(commands, [
    { ...rows[0], kind: "def", end: rows[0].position },
    ...rows.slice(1),
  ])
  assert.ok(truncated.issues.includes("underrun: 0/left"))
  assert.ok(truncated.issues.includes("wrong kind: 0/left"))
  const unknown = structuredClone(commands)
  unknown[1].items[0].proof = null
  assert.ok(align(unknown, rows).issues.includes("unknown proof obligation: 1/example:0"))
  const duplicated = align(commands, [...rows, rows[0]])
  assert.equal(duplicated.pairs[0][0].row, null)
  assert.ok(duplicated.issues.includes("duplicate: 0/left"))
  assert.ok(duplicated.issues.includes("unexpected row: 3"))
  assert.ok(align(commands, rows.slice(0, 2)).issues.includes("missing: 2/example:0"))
})

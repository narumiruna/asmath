import assert from "node:assert/strict"
import test from "node:test"
import { decodeFile } from "../src/ir.ts"
import type { Inventory } from "../tools/inventory.ts"
import { alignTheorems } from "../tools/lean-pilot.ts"

const start = { line: 0, character: 8 }
const selection = { start, end: { line: 0, character: 9 } }
const range = { start: { line: 0, character: 0 }, end: { line: 0, character: 28 } }
const name = "N.t"
const row = { selection, conclusion: { name, kind: "unsupported", args: [] } }
const response = {
  schema: 1,
  request: "original",
  module: "N",
  file: "N.lean",
  rows: [row],
  frontendMs: 2,
  analysisMs: 1,
}
const decode = (changes = {}) =>
  decodeFile(JSON.stringify({ ...response, ...changes }), response.file, response.request)
const command: Inventory["commands"][number] = {
  ...range,
  kind: "Lean.Parser.Command.declaration",
  items: [{ ...range, kind: "Lean.Parser.Command.theorem" }],
  declarations: [
    {
      name,
      userName: name,
      kind: "theorem",
      selection,
      auxiliary: false,
      internal: false,
      instance: false,
      proof: true,
      sorry: false,
    },
  ],
  sorry: false,
  guarded: false,
  failed: false,
}

test("file IR rejects a different snapshot, schema, invalid position or malformed conclusion", () => {
  assert.equal(decode().rows[0].conclusion.name, name)
  for (const patch of [
    { file: "M.lean" },
    { request: "later" },
    { schema: 2 },
    { module: null },
    { rows: [{ ...row, selection: { start, end: start } }] },
    { rows: [{ ...row, selection: { ...selection, start: { line: -1, character: 8 } } }] },
    { rows: [{ selection, conclusion: { name, kind: "le", args: [] } }] },
  ])
    assert.throws(() => decode(patch))
})

test("theorem alignment keeps the inventory denominator and rejects ambiguous and stale evidence", () => {
  const { rows } = decode()
  const report = alignTheorems([command], rows)
  assert.deepEqual(report.theorems, [
    {
      id: { commandIndex: 0, fullName: name, selection },
      ir: row.conclusion,
      statement: null,
      proof: null,
    },
  ])
  assert.deepEqual(report.issues, [])
  for (const bad of [
    alignTheorems([command], []),
    alignTheorems([command], [...rows, ...rows]),
    alignTheorems([command], [{ ...rows[0], selection: range }]),
    alignTheorems([command], [{ ...rows[0], conclusion: { ...rows[0].conclusion, name: "M.t" } }]),
    alignTheorems([{ ...command, sorry: true }], rows),
    alignTheorems([{ ...command, declarations: [] }], rows),
    alignTheorems([command, command], rows),
  ]) {
    assert.ok(bad.issues.length)
    assert.ok(bad.theorems.length && bad.theorems.every((t) => "reason" in t))
  }
  const generated = alignTheorems(
    [{ ...command, items: [{ ...range, kind: "Lean.Parser.Command.structure" }] }],
    rows,
  )
  assert.deepEqual(generated, { issues: [], theorems: [], other: rows })
})

test("a missing theorem item is reported with or without a matching IR row", () => {
  const nested = {
    kind: "Lean.Parser.Term.letDecl",
    start: { line: 0, character: 16 },
    end: { line: 0, character: 24 },
  }
  for (const items of [[], [nested]]) {
    for (const rows of [decode().rows, []]) {
      const report = alignTheorems([{ ...command, items }], rows)
      assert.ok(report.issues.some((issue) => issue.includes(name)))
      assert.ok(report.theorems.every((t) => "reason" in t))
    }
  }
})

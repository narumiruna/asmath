import assert from "node:assert/strict"
import test from "node:test"
import { decodeFile } from "../src/ir.ts"
import type { Inventory } from "../tools/inventory.ts"
import { alignTheorems } from "../tools/lean-pilot.ts"

const start = { line: 0, character: 8 }
const selection = { start, end: { line: 0, character: 9 } }
const range = { start: { line: 0, character: 0 }, end: { line: 0, character: 28 } }
const name = "N.t"
const row = { selection, incomplete: false, conclusion: { name, kind: "unsupported", args: [] } }
const response = {
  schema: 2,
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
  identifier: selection,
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

function assertIncomplete(report: ReturnType<typeof alignTheorems>, fullName: string) {
  assert.ok(
    report.issues.some((issue) => issue.includes(fullName) && /incomplete/i.test(issue)),
    `Expected an incomplete diagnostic for ${fullName}, got: ${report.issues.join("; ")}`,
  )
  const results = [...report.theorems, ...(report.generated ?? [])]
  assert.ok(results.every((t) => t.id.fullName !== fullName || !("ir" in t)))
}

test("file IR rejects a different snapshot, schema, invalid position or malformed conclusion", () => {
  assert.deepEqual(decode().rows, [row])
  for (const patch of [
    { file: "M.lean" },
    { request: "later" },
    { schema: 1 },
    { schema: 3 },
    { module: null },
    { rows: [{ ...row, selection: { start, end: start } }] },
    { rows: [{ ...row, selection: { ...selection, start: { line: -1, character: 8 } } }] },
    { rows: [{ ...row, conclusion: { name, kind: "le", args: [] } }] },
  ])
    assert.throws(() => decode(patch))
})

test("file IR and theorem alignment require a boolean incomplete flag on each row", () => {
  for (const incomplete of [undefined, null, 0, 1, "false"]) {
    const rows = [{ ...row, incomplete }]
    assert.throws(() => decode({ rows }))
    // Bypass the decoder to check that alignment also rejects missing or invalid flags.
    assertIncomplete(alignTheorems([command], JSON.parse(JSON.stringify(rows))), name)
  }
})

test("file IR rejects an otherwise valid proof on an incomplete row", () => {
  const args = ["x", "y"]
  const proof = { rule: "assumption", premises: [{ name: "h", args }] }
  const proved = { ...row, conclusion: { name, kind: "le", args, proof } }
  assert.deepEqual(decode({ rows: [proved] }).rows, [proved])
  assert.throws(() => decode({ rows: [{ ...proved, incomplete: true }] }))
})

test("an incomplete source row gets no IR credit despite clean inventory flags", () => {
  const draft = { ...row, incomplete: true }
  const { rows } = decode({ rows: [draft] })
  assert.deepEqual(rows, [draft])
  const report = alignTheorems([command], rows)
  assertIncomplete(report, name)
  assert.deepEqual(
    report.theorems.map((t) => t.id.fullName),
    [name],
  )
})

test("file IR rejects a different module even when the private theorem name matches", () => {
  const expectedModule = "Mathlib.Order.Disjoint"
  const file = "Mathlib/Order/Disjoint.lean"
  const privateName = "_private.Mathlib.Order.Disjoint.0.Demo.bound"
  const rows = [{ ...row, conclusion: { ...row.conclusion, name: privateName } }]
  const decodeModule = (module: string) => {
    const json = JSON.stringify({ ...response, file, module, rows })
    return decodeFile(json, file, response.request, expectedModule)
  }
  assert.equal(decodeModule(expectedModule).rows[0].conclusion.name, privateName)
  assert.throws(() => decodeModule("Other"), /Wrong source module/)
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
  const parent = {
    ...command.declarations[0],
    name: "N",
    userName: "N",
    kind: "inductive",
    selection: { start: { line: 0, character: 2 }, end: { line: 0, character: 3 } },
    proof: false,
  }
  const field = { ...command.declarations[0], projectionOf: parent.name }
  const projected = { ...command, declarations: [field] }
  for (const parsed of [
    projected,
    { ...projected, kind: "lemma", items: [] },
    { ...projected, kind: "Lean.Parser.Command.in" },
  ]) {
    for (const output of [rows, []]) {
      const report = alignTheorems([parsed], output)
      assert.ok(report.issues.some((issue) => issue.includes(name)))
      assert.ok(report.theorems.every((theorem) => !("ir" in theorem)))
    }
  }
  const extra = { ...field, name: "N.p", userName: "N.p", selection: nested }
  const ambiguous = { ...command, declarations: [...command.declarations, extra] }
  const conflict = alignTheorems([ambiguous], rows)
  assert.ok(conflict.issues.length)
  assert.ok(conflict.theorems.every((theorem) => !("ir" in theorem)))
  const structure = {
    ...command,
    identifier: parent.selection,
    items: [{ ...range, kind: "Lean.Parser.Command.structure" }],
    declarations: [parent, field],
  }
  const generated = alignTheorems([structure], rows)
  assert.deepEqual(generated, { issues: [], theorems: [], other: rows, unlocated: [] })
  const incomplete = alignTheorems([structure], [{ ...rows[0], incomplete: true }])
  assertIncomplete(incomplete, name)
  assert.deepEqual(incomplete.theorems, [])
  assert.ok(alignTheorems([structure], []).issues.some((issue) => issue.includes(name)))
  for (const patch of [
    { projectionOf: undefined },
    { projectionOf: "M" },
    { auxiliary: true },
    { sorry: true },
    { proof: null },
  ]) {
    const wrong = { ...structure, declarations: [parent, { ...field, ...patch }] }
    assert.ok(alignTheorems([wrong], rows).issues.some((issue) => issue.includes(name)))
  }
  const draft = { ...structure, declarations: [{ ...parent, sorry: true }, field] }
  assert.ok(alignTheorems([draft], rows).issues.some((issue) => issue.includes(name)))
  for (const patch of [{ guarded: true }, { failed: true }, { sorry: true }]) {
    const wrong = { ...structure, ...patch }
    assert.ok(alignTheorems([wrong], rows).issues.some((issue) => issue.includes(name)))
  }
})

test("theorem alignment rejects missing or null status flags even with matching IR", () => {
  const { rows } = decode()
  const check = (label: string, commandFlags = {}, declarationFlags = {}) => {
    const declarations = [{ ...command.declarations[0], ...declarationFlags }]
    // The JSON round trip omits undefined flags but preserves nulls.
    const input = JSON.stringify({ ...command, ...commandFlags, declarations })
    const { theorems, issues } = alignTheorems([JSON.parse(input)], rows)
    assert.ok(
      theorems.every((t) => !("ir" in t)),
      label,
    )
    assert.ok(
      issues.some((issue) => issue.includes(name)),
      label,
    )
  }
  check("both sorry flags missing", { sorry: undefined }, { sorry: undefined })
  for (const value of [undefined, null]) {
    for (const key of ["sorry", "failed", "guarded"])
      check(`command.${key} = ${value}`, { [key]: value })
    for (const key of ["sorry", "auxiliary", "proof"])
      check(`declaration.${key} = ${value}`, {}, { [key]: value })
  }
})

const nested = {
  start: { line: 0, character: 16 },
  end: { line: 0, character: 24 },
}

test("a lemma and its to_dual target require separate declaration and IR evidence", () => {
  const source = { ...command.declarations[0], selection: nested }
  const target = { ...command.declarations[0], name: "N.u", userName: "N.u" }
  const lemma = {
    ...command,
    identifier: nested,
    items: [{ ...range, kind: "lemma" }],
    declarations: [source, target],
  }
  const dual = { source: name, target: target.name, selection }
  const attributed = { ...lemma, dual }
  const { rows } = decode({
    rows: [
      { ...row, conclusion: { ...row.conclusion, name: target.name } },
      { ...row, selection: nested },
    ],
  })
  const [targetRow, sourceRow] = rows
  const expected = ({ selection, conclusion }: typeof sourceRow) => ({
    id: { commandIndex: 0, fullName: conclusion.name, selection },
    ir: conclusion,
    statement: null,
    proof: null,
  })
  const valid = alignTheorems([attributed], rows)
  assert.deepEqual(valid.issues, [])
  assert.deepEqual(valid.theorems, [expected(sourceRow)])
  assert.deepEqual(valid.generated ?? [], [{ ...expected(targetRow), source: name }])
  assert.deepEqual(valid.other, [])

  const draftTarget = alignTheorems([attributed], [{ ...targetRow, incomplete: true }, sourceRow])
  assertIncomplete(draftTarget, target.name)
  assert.deepEqual(
    draftTarget.generated?.map((t) => t.id.fullName),
    [target.name],
  )
  assert.deepEqual(draftTarget.theorems, valid.theorems)

  const draftSource = alignTheorems([attributed], [targetRow, { ...sourceRow, incomplete: true }])
  assertIncomplete(draftSource, name)
  assert.deepEqual(
    draftSource.theorems.map((t) => t.id.fullName),
    [name],
  )
  assert.deepEqual(draftSource.generated, valid.generated)

  const reject = (input: typeof command, output = rows) => {
    const report = alignTheorems([input], output)
    assert.ok(report.issues.length)
    assert.ok((report.generated ?? []).every((t) => !("ir" in t)))
    assert.ok(report.theorems.every((t) => !("ir" in t) || t.id.fullName === name))
    return report.theorems
  }
  reject(lemma)
  reject({ ...lemma, dual: { ...dual, source: "N.other" } })
  reject({ ...lemma, dual: { ...dual, selection: nested } })
  reject({ ...lemma, dual: { ...dual, target: "N.missing" } })
  reject({ ...attributed, declarations: [source] }, [sourceRow])
  reject({ ...attributed, declarations: [source, target, target] })
  reject({ ...attributed, declarations: [source, { ...target, projectionOf: "N" }] })
  reject({ ...attributed, declarations: [source, { ...target, instance: true }] })
  const missingStatus = structuredClone(attributed)
  for (const c of missingStatus.declarations) Reflect.deleteProperty(c, "instance")
  reject(missingStatus)
  reject(attributed, [...rows, targetRow])
  const swapped = reject(attributed, [
    { ...targetRow, selection: nested },
    { ...sourceRow, selection },
  ])
  assert.ok(swapped.every((t) => !("ir" in t)))
  assert.deepEqual(reject(attributed, [sourceRow]), valid.theorems)
})

test("a missing theorem item is reported with or without a matching IR row", () => {
  for (const items of [
    [],
    [{ ...nested, kind: "Lean.Parser.Term.letDecl" }],
    [{ ...nested, kind: "Lean.Parser.Command.example" }],
    [{ ...nested, kind: "Lean.Parser.Command.definition" }],
    [{ ...nested, kind: "Lean.Parser.Command.structure" }],
    [{ ...range, kind: "Lean.Parser.Command.unknown" }],
  ]) {
    for (const rows of [decode().rows, []]) {
      const report = alignTheorems([{ ...command, items }], rows)
      assert.ok(
        report.issues.some((issue) => issue.includes(name)),
        items[0]?.kind,
      )
      assert.ok(report.theorems.every((theorem) => "reason" in theorem))
    }
  }
})

const unselected = { ...command.declarations[0], selection: null }
for (const item of [{ ...nested, kind: "Lean.Parser.Command.definition" }, command.items[0]]) {
  test(`a theorem without a selection is reported by name with ${item.kind} syntax`, () => {
    const report = alignTheorems([{ ...command, items: [item], declarations: [unselected] }], [])
    assert.ok(report.issues.some((issue) => issue.includes(name)))
  })
}

test("theorem alignment rejects evidence that contradicts clean command flags", () => {
  const { rows } = decode()
  const withItem = (kind: string) => ({
    ...command,
    items: [...command.items, { ...nested, kind }],
  })
  const control = alignTheorems([withItem("Lean.Parser.Term.letDecl")], rows)
  assert.deepEqual(control.issues, [])
  assert.ok(control.theorems.some((theorem) => theorem.id.fullName === name && "ir" in theorem))

  const reject = (input: typeof command) => {
    const { issues, theorems } = alignTheorems([input], rows)
    assert.ok(issues.some((issue) => issue.includes(name)))
    assert.ok(theorems.every((theorem) => !("ir" in theorem)))
  }
  for (const kind of [
    "Lean.Parser.Term.sorry",
    "Lean.Parser.Tactic.tacticSorry",
    "Lean.Parser.Tactic.tacticAdmit",
  ])
    reject(withItem(kind))
  for (const kind of ["Lean.guardMsgsCmd", "Lean.guardPanicCmd"]) {
    reject(withItem(kind))
    reject({ ...command, kind })
  }
  const helper = { ...unselected, name: "N.h", userName: "N.h", auxiliary: true, sorry: true }
  reject({ ...command, declarations: [...command.declarations, helper] })
})

test("an aligned theorem does not hide a theorem without a selection", () => {
  const other = { ...command.declarations[0], name: "N.u", userName: "N.u" }
  const { rows } = decode({
    rows: [{ ...row, conclusion: { ...row.conclusion, name: other.name } }],
  })
  const mixed = { ...command, declarations: [unselected, other] }
  const report = alignTheorems([{ ...mixed, identifier: undefined }], rows)
  assert.ok(report.theorems.every((theorem) => "reason" in theorem))
  assert.ok(report.issues.some((issue) => issue.includes(name)))

  const known = alignTheorems([{ ...mixed, identifier: selection }], rows)
  assert.deepEqual(known.issues, [])
  assert.deepEqual(known.unlocated, [{ commandIndex: 0, fullName: name }])
  const wrongKind = {
    ...command,
    identifier: selection,
    items: [{ ...range, kind: "Lean.Parser.Command.definition" }],
  }
  assert.ok(alignTheorems([wrongKind], []).issues.some((issue) => issue.includes(name)))
  const stale = alignTheorems([{ ...mixed, identifier: nested }], rows)
  assert.ok(stale.issues.some((issue) => issue.includes(name)))
  assert.ok(stale.theorems.every((theorem) => "reason" in theorem))
})

test("one aligned theorem does not account for another selection outside its syntax", () => {
  const second = {
    ...command.declarations[0],
    name: "N.u",
    userName: "N.u",
    selection: { start: { line: 0, character: 20 }, end: { line: 0, character: 21 } },
  }
  const mixed = {
    ...command,
    items: [{ ...command.items[0], end: { line: 0, character: 16 } }],
    declarations: [...command.declarations, second],
  }
  const [firstRow] = decode().rows
  const secondRow = {
    ...firstRow,
    selection: second.selection,
    conclusion: { ...firstRow.conclusion, name: second.name },
  }
  for (const rows of [[firstRow], [firstRow, secondRow]]) {
    const report = alignTheorems([mixed], rows)
    assert.ok(report.theorems.some((theorem) => theorem.id.fullName === name && "ir" in theorem))
    assert.ok(report.issues.some((issue) => issue.includes(second.name)))
  }
})

test("a nested definition cannot explain a stale theorem selection with or without output", () => {
  const stale = { start: { line: 0, character: 20 }, end: { line: 0, character: 21 } }
  const parsed = {
    ...command,
    identifier: selection,
    items: [{ ...nested, kind: "Lean.Parser.Command.definition" }],
    declarations: [{ ...command.declarations[0], selection: stale }],
  }
  const { rows } = decode({ rows: [{ ...row, selection: stale }] })
  for (const output of [[], rows]) {
    const report = alignTheorems([parsed], output)
    assert.ok(report.issues.some((issue) => issue.includes(name)))
    assert.ok(report.theorems.every((theorem) => "reason" in theorem))
    const lemma = alignTheorems([{ ...parsed, kind: "lemma", items: [] }], output)
    assert.ok(lemma.issues.some((issue) => issue.includes(name)))
    assert.ok(lemma.theorems.every((theorem) => "reason" in theorem))
  }
})

test("two theorem commands cannot claim the same identifier under different names", () => {
  const first = { ...command, identifier: selection }
  const other = { ...command.declarations[0], name: "N.u", userName: "N.u" }
  const second = { ...first, declarations: [other] }
  const { rows } = decode({
    rows: [row, { ...row, conclusion: { ...row.conclusion, name: other.name } }],
  })
  const report = alignTheorems([first, second], rows)
  assert.deepEqual(
    report.theorems.map((theorem) => theorem.id.fullName),
    [name, other.name],
  )
  assert.ok(report.theorems.every((theorem) => "reason" in theorem && !("ir" in theorem)))
  assert.ok(report.issues.length)
})

test("an anonymous instance must select its own keyword even if both frontends agree", () => {
  const keyword = { start, end: { line: 0, character: 16 } }
  const { rows } = decode()
  function check(identifier: typeof selection) {
    const instance = {
      ...command,
      identifier,
      items: [{ ...range, kind: "Lean.Parser.Command.instance", instanceKeyword: keyword }],
      declarations: [{ ...command.declarations[0], instance: true, selection: identifier }],
    }
    return alignTheorems([instance], [{ ...rows[0], selection: identifier }])
  }
  assert.deepEqual(check(keyword).issues, [])
  const shifted = check({ start: range.start, end: start })
  assert.ok(shifted.issues.some((issue) => issue.includes("wrong declaration identifier")))
  assert.ok(shifted.theorems.every((theorem) => !("ir" in theorem)))
})

test("a wrapped theorem requires an exact match with its parsed identifier", () => {
  const wrapped = { ...command, kind: "Lean.Parser.Command.in" }
  const { rows } = decode()
  const valid = alignTheorems([wrapped], rows)
  assert.deepEqual(valid.issues, [])
  assert.ok(valid.theorems.some((theorem) => theorem.id.fullName === name && "ir" in theorem))

  const whole = { ...wrapped, declarations: [{ ...command.declarations[0], selection: range }] }
  for (const report of [
    alignTheorems([whole], [{ ...rows[0], selection: range }]),
    alignTheorems([{ ...wrapped, identifier: undefined }], rows),
  ]) {
    assert.ok(report.issues.some((issue) => issue.includes(name)))
    assert.ok(report.theorems.every((theorem) => !("ir" in theorem)))
  }
})

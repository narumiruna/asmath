import assert from "node:assert/strict"
import { hash } from "node:crypto"
import {
  copyFileSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  realpathSync,
  renameSync,
  rmSync,
  utimesSync,
  writeFileSync,
} from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import test from "node:test"
import { createDocument, type DocumentState } from "asmath/document"
import { extractorPath } from "../src/extractor.ts"
import { LeanClient } from "../src/lean.ts"
import { type Declaration, parseSource } from "../src/source.ts"
import {
  buildStamp,
  checkImports,
  extractorRuntime,
  type Manifest,
  merge,
  openRun,
  readShard,
  writeShard,
} from "../tools/corpus.ts"
import { installHeadlessDOM } from "../tools/headless.ts"
import { align, type Inventory } from "../tools/inventory.ts"
import { articles } from "../tools/replay.ts"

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

test("a failed proof query makes a shard retryable, but an incomplete proof does not", async (t) => {
  installHeadlessDOM()
  const dir = mkdtempSync(join(tmpdir(), "asmath-retry-"))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const file = { path: "Retry.lean", blob: "same-source" }
  const run = { id: "retry", files: [file] } as Manifest
  openRun(dir, run)

  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(process.cwd(), (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  const code = "example : 1 = 1 := by rfl\nexample : True := by sorry"
  doc.show({ name: file.path, code }, true)
  const state = await ready.promise
  assert.equal(state.status, "checked", state.error)

  async function collect() {
    const errors: string[] = []
    const rows = await articles(doc, state, errors)
    const result = { errors, rows }
    writeShard(dir, run, file, result)
    const saved = readShard<typeof result>(dir, run, file)
    assert.ok(saved)
    return saved
  }

  const goals = t.mock.method(LeanClient.prototype, "goals", async () => {
    throw Error("Lean server timed out")
  })
  const failed = await collect()
  assert.ok(failed.errors[0]?.trim())
  assert.equal(failed.rows[0].completeMark, false)

  goals.mock.restore()
  const retried = await collect()
  assert.deepEqual(retried.errors, [])
  assert.equal(retried.rows[0].completeMark, true)
  assert.equal(retried.rows[1].completeMark, false)
  assert.ok(retried.rows[1].issues.length)
})

test("a timed-out optional hover cannot publish the fallback as a successful collection", async (t) => {
  installHeadlessDOM()
  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(process.cwd(), (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  doc.show({ name: "Hover.lean", code: "def one : Nat := 1" }, true)
  const state = await ready.promise
  assert.equal(state.status, "checked", state.error)
  assert.equal(doc.hadQueryFailure, false)
  const errors: string[] = []
  t.mock.timers.enable({ apis: ["setTimeout"] })
  const pending = articles(doc, state, errors)
  t.mock.timers.tick(60_000)
  t.mock.timers.reset()
  const rows = await pending
  assert.equal(rows[0].name, "one")
  assert.equal(doc.hadQueryFailure, true)
  assert.match(errors[0], /Lean query failed/)
})

test("the extractor pin tracks implementation, Lake inputs and local Lean artifacts", (t) => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "asmath-extractor-")))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const pin = () => extractorRuntime(dir)
  const write = (file: string, value: string) => {
    const path = join(dir, file)
    mkdirSync(dirname(path), { recursive: true })
    writeFileSync(path, value)
  }
  const inputs = [
    "Main.lean",
    "AsMath.lean",
    "AsMath/Sub/Order.lean",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    ".lake/build/lib/lean/AsMath/Order.olean",
    ".lake/build/lib/lean/AsMath/Order.olean.private",
  ]
  for (const file of inputs) write(file, "old")
  const before = pin()
  for (const file of inputs) {
    write(file, "new")
    assert.notDeepEqual(pin(), before, file)
    write(file, "old")
    assert.deepEqual(pin(), before, file)
  }
  write("Tests/Order.lean", "fixture")
  write(".lake/build/lib/lean/AsMath/Order.trace", "trace")
  assert.deepEqual(pin(), before)
})

test("the extractor path matches the executable produced by Lake", () => {
  const bin = join("project", ".lake", "build", "bin")
  assert.equal(extractorPath("project", "win32"), join(bin, "asmath-order.exe"))
  assert.equal(extractorPath("project", "linux"), join(bin, "asmath-order"))
})

test("the extractor pin detects installation, replacement, edits and removal of the binary", (t) => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "asmath-executable-")))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const digest = () => extractorRuntime(dir).executable
  assert.equal(digest(), null)
  const exe = extractorPath(dir)
  mkdirSync(dirname(exe), { recursive: true })
  const bytes = Buffer.alloc((1 << 20) + 1)
  writeFileSync(exe, bytes)
  utimesSync(exe, 1, 1)
  const first = digest()
  assert.equal(first, hash("sha256", bytes))
  assert.equal(digest(), first)

  // Same size and mtime; the only byte that changed is beyond the first chunk.
  bytes[bytes.length - 1] = 1
  writeFileSync(`${exe}.new`, bytes)
  utimesSync(`${exe}.new`, 1, 1)
  renameSync(`${exe}.new`, exe)
  assert.equal(digest(), hash("sha256", bytes))
  bytes[0] = 2
  writeFileSync(exe, bytes)
  assert.equal(digest(), hash("sha256", bytes))
  rmSync(exe)
  assert.equal(digest(), null)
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

function command(
  row: Declaration,
  name = row.name,
  syntax = row.kind,
): Inventory["commands"][number] {
  assert.ok(row.end)
  const range = { start: { line: row.position.line, character: 0 }, end: row.end }
  const keyword = !row.name && row.kind === "instance"
  const start = keyword ? range.start : row.position
  const end = { ...start, character: start.character + (keyword ? "instance" : row.name).length }
  return {
    ...range,
    kind: "Lean.Parser.Command.declaration",
    sorry: false,
    guarded: false,
    failed: false,
    ...(keyword && { identifier: structuredClone({ start, end }) }),
    items: [
      {
        ...range,
        kind: `Lean.Parser.Command.${syntax}`,
        proof: true,
        ...(keyword && { instanceKeyword: structuredClone({ start, end }) }),
      },
    ],
    declarations: name
      ? [
          {
            kind: row.kind,
            proof: true,
            name,
            userName: name,
            selection: { start, end },
            instance: row.kind === "instance",
            internal: false,
            auxiliary: false,
            sorry: false,
          },
        ]
      : [],
  }
}

test("a generated partner cannot reuse the original article, and duplicates are not matches", () => {
  const rows = parseSource(
    "theorem left : True := by trivial\nexample : True := by trivial\nexample : True := by trivial",
  )
  const commands = rows.map((row) => command(row))
  commands[0].declarations.push({
    ...commands[0].declarations[0],
    name: "right",
    userName: "right",
  })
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

test("identities use full Lean names and command-local example ordinals, even for missing rows", () => {
  const rows = parseSource(
    "axiom a : True\nexample : True := by trivial\nexample : True := by trivial",
  )
  const [named, first, second] = rows.map((row) => command(row))
  const constant = named.declarations[0]
  constant.name = "_private.A.0.a"
  first.end = second.end
  first.items.push({ ...first.items[0], kind: "Lean.Parser.Term.letDecl" }, ...second.items)
  const { pairs, issues } = align([named, first], rows.slice(0, 2))
  assert.deepEqual(issues, ["missing: 1/example:2"])
  assert.deepEqual(pairs[0][0], {
    id: constant.name,
    itemId: { commandIndex: 0, fullName: constant.name },
    range: constant.selection,
    syntaxKind: "Lean.Parser.Command.axiom",
    semanticProof: true,
    proof: false,
    row: 0,
  })
  assert.deepEqual(
    pairs[1].map((p) => p.itemId),
    [
      { commandIndex: 1, anonymousOrdinal: 0 },
      { commandIndex: 1, anonymousOrdinal: 1 },
    ],
  )
  assert.deepEqual(pairs[1][1].range, { start: second.start, end: second.end })
  assert.equal(pairs[1][1].row, null)
})

test("duplicating a full Lean identity cannot claim either row, even at distinct positions", () => {
  const rows = parseSource("theorem t : True := trivial\ntheorem t : True := trivial")
  const { pairs, issues } = align(
    rows.map((row) => command(row)),
    rows,
  )
  assert.deepEqual(
    pairs.flat().map((p) => p.row),
    [null, null],
  )
  assert.ok(issues.includes("duplicate identity: 0/t"))
  assert.ok(issues.includes("duplicate identity: 1/t"))
})

test("qualified names unquote ordinary components without flattening dots or numeric strings", () => {
  const [row] = parseSource("namespace «Prop»\ntheorem «P».«t» : True := trivial")
  const cmd = command(row, "Prop.P.t")
  assert.deepEqual(align([cmd], [row]).issues, [])
  for (const name of ["«P.t»", "«P».«t", "«P»", "P.t.extra"]) {
    const report = align([cmd], [{ ...row, name }])
    assert.equal(report.pairs[0][0].row, null)
    assert.ok(report.issues.includes("unexpected row: 0"))
  }
  const [numeric] = parseSource("theorem «1» : True := trivial")
  assert.equal(align([command(numeric, "1")], [numeric]).pairs[0][0].row, null)
})

test("only class-width source evidence can reconcile class with structure syntax", () => {
  const [row] = parseSource("class C : Prop where")
  const cmd = command(row, "C", "structure")
  const constant = cmd.declarations[0]
  constant.kind = "inductive"
  constant.proof = false
  assert.deepEqual(align([cmd], [row]).issues, [])
  assert.ok(align([cmd], [{ ...row, kind: "structure" }]).issues.includes("wrong kind: 0/C"))
  constant.kind = "theorem"
  assert.ok(align([cmd], [row]).issues.includes("wrong kind: 0/C"))
  const [structure] = parseSource("structure C : Prop where")
  const actual = command(structure)
  actual.declarations[0].kind = "inductive"
  assert.ok(align([actual], [{ ...structure, kind: "class" }]).issues.includes("wrong kind: 0/C"))
})

test("an anonymous instance needs keyword evidence from exactly one syntax item", () => {
  const [row] = parseSource("instance : P := by trivial")
  const cmd = command(row, "instP")
  const [item] = cmd.items
  const missing = { ...item }
  delete missing.instanceKeyword
  for (const items of [[missing], [item, { ...item }]]) {
    const report = align([{ ...cmd, items }], [row])
    assert.equal(report.pairs[0][0].row, null)
    assert.deepEqual(report.issues, ["missing: 0/instP", "unexpected row: 0"])
  }
  const duplicate = align([cmd], [row, row])
  assert.equal(duplicate.pairs[0][0].row, null)
  assert.ok(duplicate.issues.includes("duplicate: 0/instP"))
})

test("an anonymous instance rejects forged positions even when the identifier agrees", () => {
  const source = "local /- instance 🐈 -/ instance (priority := low) : P := by trivial"
  const [row] = parseSource(source)
  const cmd = command(row, "instP")
  const [decl] = cmd.declarations
  const [item] = cmd.items
  const span = (character: number, end = character + 8) => ({
    start: { line: 0, character },
    end: { line: 0, character: end },
  })
  const keyword = span(source.lastIndexOf("instance"))
  item.instanceKeyword = keyword
  cmd.identifier = keyword
  decl.selection = keyword
  const rejected = () => assert.equal(align([cmd], [row]).pairs[0][0].row, null)
  decl.selection = span(0)
  rejected()
  decl.selection = keyword
  assert.deepEqual(align([cmd], [row]).issues, [])
  decl.instance = false
  rejected()
  decl.instance = true
  for (const forged of [
    span(0),
    span(source.indexOf("instance")),
    span(source.indexOf("priority")),
    span(keyword.start.character, keyword.end.character - 1),
    span(keyword.start.character, Number.NaN),
  ]) {
    cmd.identifier = forged
    decl.selection = keyword
    rejected()
    decl.selection = forged
    rejected()
  }
  for (const invalid of [
    span(-1),
    span(0, 7),
    span(0, Number.NaN),
    span(Number.POSITIVE_INFINITY),
    span(row.position.character - 1),
  ]) {
    item.instanceKeyword = invalid
    cmd.identifier = invalid
    decl.selection = invalid
    rejected()
  }
})

test("an anonymous instance needs one unique keyword selection, not an attribute or a prefix", () => {
  const [row] = parseSource("@[dual]\ninstance : P := by trivial")
  const cmd = command(row, "instP")
  cmd.start = { line: 0, character: 0 }
  const original = cmd.declarations[0]
  const dual = {
    ...original,
    name: "instQ",
    userName: "instQ",
    selection: { start: { line: 0, character: 2 }, end: { line: 0, character: 6 } },
  }
  cmd.declarations.unshift(dual)
  const report = align([cmd], [row])
  assert.deepEqual(
    report.pairs[0].map((p) => p.row),
    [null, 0],
  )
  assert.deepEqual(report.issues, ["missing: 0/instQ"])
  assert.ok(original.selection)
  dual.selection = original.selection
  const collision = align([cmd], [row])
  assert.deepEqual(
    collision.pairs[0].map((p) => p.row),
    [null, null],
  )
  assert.ok(collision.issues.includes("unexpected row: 0"))
  cmd.declarations.shift()
  original.selection.end.character--
  assert.equal(align([cmd], [row]).pairs[0][0].row, null)
})

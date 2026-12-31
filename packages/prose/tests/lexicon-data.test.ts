import assert from "node:assert/strict"
import {
  mkdirSync,
  mkdtempSync,
  realpathSync,
  renameSync,
  rmSync,
  symlinkSync,
  unlinkSync,
  writeFileSync,
} from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import test, { type TestContext } from "node:test"
import {
  decodeLexicon,
  type Evidence,
  type Manifest,
  parseJson,
  readLexicon,
  readPhrases,
} from "../src/lexicon-data.ts"

const evidence: Evidence = {
  name: "N.Agree",
  module: "Fixture.Defs",
  parameters: ["f₁", "f₂"],
  predicate: true,
  signature: "a".repeat(64),
  definition: "b".repeat(64),
}
const manifest: Manifest = {
  format: 1,
  package: "fixture",
  source: "https://github.com/example-org/Fixture",
  revision: "c".repeat(40),
  toolchain: "4.38.0-rc2",
  declarations: [evidence],
}
const reading = "$`f₂` and $`f₁` agree (again, $`f₁`)."
const line = JSON.stringify({ name: evidence.name, reading })
const entry = { ...evidence, reading }
const bundle = { ...manifest, declarations: [entry] }

function fixture(t: TestContext) {
  const base = realpathSync(mkdtempSync(join(tmpdir(), "prose-lexicon-")))
  t.after(() => rmSync(base, { recursive: true, force: true }))
  const root = join(base, "lexicon")
  const dir = join(root, manifest.package)
  const file = join(dir, "Fixture", "Defs.jsonl")
  const baseline = join(dir, "manifest.json")
  mkdirSync(dirname(file), { recursive: true })
  writeFileSync(file, `${line}\n`)
  writeFileSync(baseline, JSON.stringify(manifest, null, 2))
  return { base, root, dir, file, baseline }
}

test("JSON member uniqueness is per object and compares decoded keys", () => {
  const data = { pairs: [{ key: '} "key": { \\' }, { key: { key: 1 } }], Key: "key" }
  assert.deepEqual(parseJson(JSON.stringify(data, null, 2)), data)
  for (const text of [
    '{"key":1,"key":2}',
    '{"key":1,"nested":{"key":1},"k\\u0065y" : 2}',
    '[{"items":[{"\\u03b1":0,"α":1}]}]',
    '{"a\\"b":1,"a\\u0022b":1}',
    '{"__proto__":null,"__proto__":{}}',
  ])
    assert.throws(() => parseJson(text), /Duplicate JSON member/, text)
  assert.throws(() => parseJson('{"key": 1,}'), SyntaxError)
})

test("maintenance needs no manifest and sorts exact names independently of module order", (t) => {
  const { root, dir, file, baseline } = fixture(t)
  unlinkSync(baseline)
  const lower = { name: "N.agree", reading }
  const greek = { name: "N.α₁'", reading }
  writeFileSync(file, `${line}\r\n${JSON.stringify(greek)}\r\n`)
  writeFileSync(join(dir, "A.jsonl"), JSON.stringify(lower))
  assert.deepEqual(readPhrases(dir), [
    { module: evidence.module, name: evidence.name, reading },
    { module: "A", ...lower },
    { module: evidence.module, ...greek },
  ])
  const declarations = [
    evidence,
    { ...evidence, name: lower.name, module: "A", predicate: false },
    { ...evidence, name: greek.name },
  ]
  writeFileSync(baseline, JSON.stringify({ ...manifest, declarations }))
  assert.deepEqual(
    readLexicon(root)[0].declarations,
    declarations.map((record) => ({ ...record, reading })),
  )
})

test("compilation is stable across packages, key order and JSON escapes", (t) => {
  const { root, file, baseline } = fixture(t)
  const first = {
    ...manifest,
    package: "Alpha",
    source: "https://github.com/a/b",
    toolchain: "4.37.1",
  }
  const dir = join(root, first.package)
  mkdirSync(join(dir, "Fixture"), { recursive: true })
  writeFileSync(join(dir, "Fixture", "Defs.jsonl"), line)
  writeFileSync(join(dir, "manifest.json"), JSON.stringify(first))
  const expected = [{ ...first, declarations: [entry] }, bundle]
  const text = JSON.stringify(readLexicon(root))
  assert.equal(text, JSON.stringify(expected))
  assert.deepEqual(decodeLexicon(text), expected)
  writeFileSync(baseline, JSON.stringify(Object.fromEntries(Object.entries(manifest).reverse())))
  writeFileSync(file, JSON.stringify({ reading, name: evidence.name }).replace("₁", "\\u2081"))
  assert.equal(JSON.stringify(readLexicon(root)), text)
  writeFileSync(file, line.replace("agree", "coincide"))
  const changed = readLexicon(root)
  assert.deepEqual(changed[0], expected[0])
  assert.equal(changed[1].declarations[0].reading, reading.replace("agree", "coincide"))
})

test("JSONL requires one exact, nonempty record per UTF-8 line and reports its location", (t) => {
  const { dir, file } = fixture(t)
  const next = { name: "N.Other", reading }
  const valid = JSON.stringify(next)
  for (const invalid of [
    "",
    "{",
    "null",
    "[]",
    `${valid} ${valid}`,
    `{"name":"old",${valid.slice(1)}`,
    `{"\\u0072eading":"old",${valid.slice(1)}`,
    JSON.stringify({ name: next.name }),
    JSON.stringify({ ...next, revision: "unreviewed" }),
    ...[0, "", "N..Other", "N/Other", "N. Other"].map((name) => JSON.stringify({ ...next, name })),
    ...[0, "", " ", `Prose: ${reading}`, `a\n${reading}`, `a\r${reading}`, `a\u2028${reading}`].map(
      (reading) => JSON.stringify({ ...next, reading }),
    ),
  ]) {
    writeFileSync(file, `${line}\n${invalid}\n`)
    assert.throws(() => readPhrases(dir), /Defs\.jsonl:2:/, invalid)
  }
  writeFileSync(file, "")
  assert.throws(() => readPhrases(dir), /Defs\.jsonl: empty/)
  writeFileSync(file, Buffer.concat([Buffer.from(`${line}\n`), Buffer.from([0xff, 10])]))
  assert.throws(() => readPhrases(dir), /Defs\.jsonl:2: invalid UTF-8/)
})

test("one package cannot repeat a name or rely on file or declaration order", (t) => {
  const { root, dir, file, baseline } = fixture(t)
  writeFileSync(file, `${line}\n${line}`)
  assert.throws(() => readPhrases(dir), /Defs\.jsonl:2: duplicate N\.Agree/)
  writeFileSync(file, `${line}\n${line.replace("N.Agree", "A")}`)
  assert.throws(() => readPhrases(dir), /Defs\.jsonl:2: .*sort by name/)
  writeFileSync(file, line)
  writeFileSync(join(dir, "Other.jsonl"), line)
  assert.throws(() => readPhrases(dir), /\.jsonl:1: duplicate N\.Agree .*\.jsonl:1/)
  unlinkSync(join(dir, "Other.jsonl"))
  for (const name of ["N.Agree", "A"]) {
    const declarations = [evidence, { ...evidence, name }]
    writeFileSync(baseline, JSON.stringify({ ...manifest, declarations }))
    assert.throws(() => readLexicon(root), /manifest\.json: .*?(duplicate|sort by name)/)
  }
})

test("a phrase must match one reviewed declaration in the same package and module", (t) => {
  const { root, file, baseline } = fixture(t)
  writeFileSync(file, `${line}\n${line.replace("N.Agree", "N.Extra")}`)
  assert.throws(() => readLexicon(root), /Defs\.jsonl:2: N\.Extra: missing manifest declaration/)
  writeFileSync(file, line.replace("N.Agree", "N.agree"))
  assert.throws(() => readLexicon(root), /manifest\.json: N\.Agree: missing phrase/)
  writeFileSync(file, line)
  const moved = { ...evidence, module: "Fixture.Moved" }
  writeFileSync(baseline, JSON.stringify({ ...manifest, declarations: [moved] }))
  assert.throws(() => readLexicon(root), /Defs\.jsonl:1: N\.Agree: .*Fixture\.Moved/)
  writeFileSync(baseline, JSON.stringify({ ...manifest, package: "another" }))
  assert.throws(() => readLexicon(root), /manifest\.json: expected package fixture/)
  unlinkSync(baseline)
  assert.throws(() => readLexicon(root), /manifest\.json/)
})

test("the manifest requires a canonical origin, version, toolchain and exact evidence", (t) => {
  const { root, baseline } = fixture(t)
  for (const bad of [
    { format: 2 },
    { extra: true },
    { package: "../fixture" },
    { revision: "a".repeat(39) },
    { revision: "z".repeat(40) },
    { toolchain: "leanprover/lean4:v4.37.1" },
    { toolchain: "4.38.0-rc" },
    { declarations: [] },
    ...["../other", "https://other/a/b", "https://github.com/./b", "https://github.com/a/.."].map(
      (source) => ({ source }),
    ),
    ...[".git", "/", "/extra", "#rev", "?ref=foo"].map((s) => ({ source: manifest.source + s })),
  ]) {
    writeFileSync(baseline, JSON.stringify({ ...manifest, ...bad }))
    assert.throws(() => readLexicon(root), /manifest\.json:/, JSON.stringify(bad))
  }
  for (const bad of [
    { reading },
    { signature: "A".repeat(64) },
    { definition: "a".repeat(63) },
    { definition: undefined },
    { module: "Fixture/Defs" },
    { predicate: 1 },
    { parameters: "f₁" },
    { parameters: ["f₁", 1] },
    { parameters: [] },
    { parameters: ["f₁", "f₁"] },
    { parameters: ["f₁", "f₂", "extra"] },
  ]) {
    const declarations = [{ ...evidence, ...bad }]
    writeFileSync(baseline, JSON.stringify({ ...manifest, declarations }))
    assert.throws(() => readLexicon(root), /(manifest\.json|Defs\.jsonl:1):/, JSON.stringify(bad))
  }
  const duplicate = JSON.stringify(manifest).replace('"name"', '"na\\u006de":"old","name"')
  writeFileSync(baseline, duplicate)
  assert.throws(() => readLexicon(root), /manifest\.json: .*Duplicate JSON member/)
})

test("both the compiler and decoder enforce the shared reading grammar", (t) => {
  const { root, file } = fixture(t)
  const hidden = `${reading} $\`inst\``
  for (const bad of ["$`f₁`", hidden, `<b>${reading}`, `**${reading}**`, `\\alpha ${reading}`]) {
    writeFileSync(file, JSON.stringify({ name: evidence.name, reading: bad }))
    assert.throws(() => readLexicon(root), /Defs\.jsonl:1: N\.Agree: invalid reading/)
    const data = [{ ...bundle, declarations: [{ ...entry, reading: bad }] }]
    assert.throws(() => decodeLexicon(JSON.stringify(data)), /N\.Agree: invalid reading/)
  }
})

test("the bundled array is validated rather than trusted as an index", () => {
  for (const bad of [
    null,
    [],
    bundle,
    [manifest],
    [bundle, bundle],
    [bundle, { ...bundle, package: "earlier" }],
    [{ ...bundle, source: "file:///tmp" }],
    [{ ...bundle, declarations: [entry, entry] }],
    [{ ...bundle, declarations: [{ ...entry, module: "../Other" }] }],
    [{ ...bundle, declarations: [{ ...entry, hidden: true }] }],
    [{ ...bundle, declarations: [{ ...entry, definition: "" }] }],
  ])
    assert.throws(() => decodeLexicon(JSON.stringify(bad)), /Lexicon/)
  const duplicate = JSON.stringify([bundle]).replace('"format"', '"format":2,"format"')
  assert.throws(() => decodeLexicon(duplicate), /Duplicate JSON member/)
})

test("only package directories and unambiguous module paths are accepted", (t) => {
  const { root, dir } = fixture(t)
  for (const path of ["A.B.jsonl", "Bad-Path.jsonl", "Defs.json", "Fixture/manifest.json"]) {
    const file = join(dir, path)
    writeFileSync(file, line)
    assert.throws(() => readLexicon(root), /invalid module file/)
    unlinkSync(file)
  }
  mkdirSync(join(dir, ".hidden"))
  assert.throws(() => readLexicon(root), /invalid module directory/)
  rmSync(dir, { recursive: true })
  mkdirSync(join(root, "bad.name"))
  assert.throws(() => readLexicon(root), /invalid package directory/)
})

test("no symlink is followed, including a linked parent, manifest or module", (t) => {
  const { base, root, dir, file, baseline } = fixture(t)
  const target = join(base, "target")
  for (const path of [root, dir, dirname(file), file, baseline]) {
    renameSync(path, target)
    symlinkSync(target, path, path === file || path === baseline ? "file" : "dir")
    assert.throws(() => readLexicon(root), /symlink/)
    assert.throws(() => readPhrases(dir), /symlink/)
    unlinkSync(path)
    renameSync(target, path)
  }
})

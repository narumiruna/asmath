import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { mkdirSync, readFileSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import test from "node:test"
import { LeanClient } from "../src/lean.ts"
import { evidence, lexiconFor, resolveImports } from "../src/lexicon.ts"
import { type Lexicon, readLexicon, readPhrases } from "../src/lexicon-data.ts"
import { projectRoot } from "../src/project.ts"
import { bindReadings, type ReadingFacts } from "../src/reading-uses.ts"
import { parseSource } from "../src/source.ts"
import { statementBlocks } from "../src/statements.ts"
import { differences, inspect } from "../tools/lexicon.ts"
import { lexiconFixture } from "./lexicon-fixture.ts"

const supported = { skip: process.platform === "win32" }
const phrases = [
  { name: "Alpha.Above", reading: "$`x` is above $`lo`." },
  { name: "Alpha.AtMost", reading: "$`a` is at most $`b`." },
  { name: "Alpha.Good", reading: "$`n` is positive." },
  { name: "Alpha.Twice", reading: "twice $`k`" },
]
const names = phrases.map((p) => p.name)

function render(root: string, code: string, index: Lexicon, facts: ReadingFacts) {
  const entries = parseSource(code)
  const readings = bindReadings(code, entries, facts, resolveImports(root, index, facts))
  return entries.map((d) => {
    const use = readings.get(d)
    const blocks = use && statementBlocks(d, undefined, use)
    return blocks
      ?.flatMap((b) =>
        "paragraph" in b ? b.paragraph.map((r) => (typeof r === "string" ? r : r.math)) : [],
      )
      .join("")
  })
}

async function snapshot(lean: LeanClient, path: string, code: string, version: number) {
  const ds = await lean.check(path, code, version, [...names, "Alpha.Defaulted"])
  assert.deepEqual(
    ds.filter((d) => d.severity === 1),
    [],
  )
  const facts = lean.readings(version)
  assert.ok(facts?.imports)
  return facts
}

test(
  "preview discovery stops at the trusted workspace, including a nested dependency",
  supported,
  async (t) => {
    const { root, alpha } = await lexiconFixture(t)
    const file = join(alpha.dir, "Alpha/Basic.lean")
    assert.equal(projectRoot(file), root)
    assert.equal(projectRoot(file, root), root)
    assert.equal(projectRoot(file, alpha.dir), undefined)
    assert.equal(projectRoot(file, join(alpha.dir, "Alpha")), undefined)
    assert.equal(projectRoot(join(root, "Example.lean"), alpha.dir), undefined)
    assert.equal(projectRoot(join(root, "Example.lean"), root), root)
  },
)

test("review a module offline and apply only its verified uses", supported, async (t) => {
  const { root, path, code, env, alpha } = await lexiconFixture(t)
  const previous = process.env
  process.env = env
  t.after(() => {
    process.env = previous
  })
  const dir = join(root, "lexicon/alpha")
  const module = join(dir, "Alpha/Basic.jsonl")
  mkdirSync(join(dir, "Alpha"), { recursive: true })
  const write = (rows: typeof phrases) =>
    writeFileSync(module, `${rows.map((p) => JSON.stringify(p)).join("\n")}\n`)
  write(phrases)
  const manifest = await inspect(root, "alpha", readPhrases(dir))
  assert.equal(manifest.revision, alpha.rev)
  assert.equal(manifest.source, alpha.url)
  assert.doesNotMatch(JSON.stringify(manifest), /\.olean|\/tmp\//)
  const baseline = join(dir, "manifest.json")
  write(phrases.slice(1))
  writeFileSync(
    baseline,
    JSON.stringify({ ...manifest, declarations: manifest.declarations.slice(1) }),
  )
  const prior = readLexicon(join(root, "lexicon"))
  write(phrases)
  assert.throws(() => readLexicon(join(root, "lexicon")), /Alpha\.Above/)
  writeFileSync(baseline, JSON.stringify(manifest))
  const index = readLexicon(join(root, "lexicon"))
  const unrelated = "import Mathlib.Data.Nat.Prime.Defs\n#check Nat.succ 7"
  assert.deepEqual(lexiconFor(root, unrelated, parseSource(unrelated)), [])
  for (const code of [
    unrelated.replace("Nat.succ", "Nat.Prime"),
    "import Mathlib\nopen Nat renaming Prime → P\n#check P 7",
  ]) {
    assert(lexiconFor(root, code, parseSource(code)).some((pkg) => pkg.package === "mathlib"))
  }

  const lean = new LeanClient(root, true)
  t.after(() => lean.close())
  const first = await snapshot(lean, path, code, 1)
  assert.deepEqual(first.imports?.map(evidence), manifest.declarations)
  const rows = render(root, code, index, first)
  assert.match(rows[0] ?? "", /means that n is positive/)
  for (const i of [1, 2, 5, 6]) assert.equal(rows[i], "7 is positive.")
  assert.match(rows[3] ?? "", /Suppose that n is positive\.Then n is positive\./)
  // Beta.Good, a binder, the local Good, defaults and the explicit instance override.
  for (const i of [4, 7, 8, 9, 10, 17, 18, 21]) assert.equal(rows[i], undefined, String(i))
  assert.match(rows[11] ?? "", /and n is positive/)
  assert.equal(rows[12], "6 + 1 is above 0.")
  assert.equal(rows[13], rows[12])
  assert.equal(rows[14], "The predicate on \\mathbb{N} holds for x exactly when x is above 0.")
  assert.match(rows[15] ?? "", /to be twice 21/)
  assert.equal(rows[16], "twice 21.")
  assert.equal(rows[20], "1 is at most 2.")

  const old = render(root, code, prior, first)
  assert.deepEqual(
    rows.flatMap((r, i) => (r === old[i] ? [] : [i])),
    [12, 13, 14],
  )
  // A wording-only edit changes the same three uses without new evidence.
  write(
    phrases.map((p) =>
      p.name === "Alpha.Above" ? { ...p, reading: "$`x` exceeds $`lo`, so $`lo` is smaller." } : p,
    ),
  )
  const edited = render(root, code, readLexicon(join(root, "lexicon")), first)
  assert.deepEqual(
    edited.flatMap((r, i) => (r === rows[i] ? [] : [i])),
    [12, 13, 14],
  )
  assert.equal(edited[13], "6 + 1 exceeds 0, so 0 is smaller.")

  const original = first.imports?.find((d) => d.name === "Alpha.Good")
  assert.ok(original)
  for (const change of [
    { definition: "" },
    { signature: "" },
    { parameters: ["x"] },
    { predicate: false },
    { module: "Bridge" },
    { package: "beta" },
    { toolchain: "stale" },
    { artifact: join(root, "Basic.olean") },
  ]) {
    const imports = first.imports?.map((d) => (d === original ? { ...d, ...change } : d))
    const matches = resolveImports(root, index, { ...first, imports })
    assert.equal(matches.has(original.name), false, JSON.stringify(change))
    assert(matches.has("Alpha.Above"))
  }
  const duplicate = { ...first, imports: [...(first.imports ?? []), original] }
  assert(!resolveImports(root, index, duplicate).has(original.name))
  for (const changed of [
    { source: "https://github.com/other/alpha" },
    { revision: "f".repeat(40) },
  ])
    assert.equal(resolveImports(root, [{ ...index[0], ...changed }], first).size, 0)

  const mixed =
    code.replace("def Good ", "/-- Prose: $`noSuchParam` is local. -/\ndef Good ") +
    `
theorem independent (n : Nat) (_h : Beta.Good (n := n))
    (g h : Alpha.Good n) : Alpha.Good n := g
`
  const second = await snapshot(lean, path, mixed, 2)
  const after = render(root, mixed, index, second)
  assert.equal(after[10], undefined)
  assert.match(after.at(-1) ?? "", /Beta\.Good.*n is positive\.Then n is positive\./)
  assert.equal(lean.readings(1), undefined)
  const removed = await snapshot(lean, path, "import Beta.Basic\n#check Beta.Good 7", 3)
  assert.deepEqual(removed.imports, [])
  assert.equal(resolveImports(root, index, removed).size, 0)
  const reopened = await snapshot(lean, join(root, "Reopened.lean"), code, 4)
  assert.deepEqual(render(root, code, index, reopened), rows)

  const custom = `import Bridge
local instance : Union Nat := ⟨fun a _ => a⟩
local instance : Inter Nat := ⟨fun a _ => a⟩
#check Alpha.Good (0 ∪ 7)
#check Alpha.Good (7 ∩ 0)
#check Alpha.Good 7
`
  const overloaded = await snapshot(lean, path, custom, 5)
  assert.deepEqual(render(root, custom, index, overloaded).slice(-3), [
    undefined,
    undefined,
    "7 is positive.",
  ])
})

test(
  "a different pin or a rebuilt artifact cannot inherit a reviewed definition",
  supported,
  async (t) => {
    const { root, code, env, path, alpha } = await lexiconFixture(t)
    const previous = process.env
    process.env = env
    t.after(() => {
      process.env = previous
    })
    const requests = phrases.map((p) => ({ ...p, module: "Alpha.Basic" }))
    const before = await inspect(root, "alpha", requests)
    const index = [
      {
        ...before,
        declarations: before.declarations.map((d, i) => ({ ...d, reading: phrases[i].reading })),
      },
    ]
    const file = join(alpha.dir, "Alpha/Basic.lean")
    const source = readFileSync(file, "utf8")
    // Change only the loaded olean. Leave the lock, Git HEAD and direct source unchanged.
    writeFileSync(file, source.replace("0 < n", "n = 0").replace("(lo x : Nat)", "(x lo : Nat)"))
    execFileSync(
      "lean",
      [
        "--setup",
        ".lake/build/Alpha.Basic.setup.json",
        "-o",
        ".lake/build/lib/lean/Alpha/Basic.olean",
        "Alpha/Basic.lean",
      ],
      { cwd: alpha.dir, env },
    )
    writeFileSync(file, source)
    const changed = await inspect(root, "alpha", requests)
    const [above, , good] = changed.declarations
    assert.notEqual(above.signature, before.declarations[0].signature)
    assert.deepEqual(above.parameters, ["x", "lo"])
    assert.equal(good.signature, before.declarations[2].signature)
    assert.notEqual(good.definition, before.declarations[2].definition)
    assert.deepEqual(
      differences(before, changed).map((s) => s.split(" ")[0]),
      ["changed", "unchanged", "changed", "unchanged"],
    )
    const absent = { module: "Alpha.Basic", name: "Alpha.Removed" }
    const lost = { module: "Alpha.Missing", name: "Alpha.Lost" }
    await assert.rejects(
      inspect(root, "alpha", [lost, absent, ...requests], before),
      (error: Error) => {
        assert.match(error.message, /Alpha.Lost: Alpha.Missing/)
        assert.match(error.message, /missing or unsupported Alpha.Removed/)
        assert.match(error.message, /changed Alpha.Basic: Alpha.Good/)
        assert.match(error.message, /unchanged Alpha.Basic: Alpha.Twice/)
        return true
      },
    )
    const moved = { ...above, module: "Elsewhere" }
    assert.deepEqual(
      differences(
        { ...before, declarations: [moved, before.declarations[1]] },
        { ...before, declarations: [above, good] },
      ).map((s) => s.split(" ")[0]),
      ["moved", "missing", "removed"],
    )
    const lean = new LeanClient(root, true)
    t.after(() => lean.close())
    const stale = await snapshot(lean, path, code, 1)
    assert.deepEqual(
      [...resolveImports(root, index, stale).keys()],
      ["Alpha.AtMost", "Alpha.Twice"],
    )

    const next = await lexiconFixture(t, "0 < n -- same definition, new commit")
    process.env = next.env
    assert.notEqual(next.alpha.rev, alpha.rev)
    const other = new LeanClient(next.root, true)
    t.after(() => other.close())
    const facts = await snapshot(other, next.path, next.code, 1)
    assert.deepEqual(facts.imports?.map(evidence), before.declarations)
    assert.equal(resolveImports(next.root, index, facts).size, 0)
    assert.equal(resolveImports(root, index, facts).size, 0)
  },
)

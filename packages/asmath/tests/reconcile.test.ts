import assert from "node:assert/strict"
import test from "node:test"
import { parseSource } from "../src/source.ts"
import { compareVersions, reconcile, validateHistory } from "../tools/reconcile.ts"

const path = "Lib/Test.lean"
const code = "theorem one : True := by trivial"
const id = `old/${path}/theorem/one/0/8`

function file(source: string) {
  return {
    f: path,
    commit: "old",
    checkout: "checkout",
    status: "checked",
    held: false,
    errors: [],
    rows: parseSource(source).map(({ kind, name, position }) => ({
      kind,
      name,
      position,
      prose: false,
    })),
  }
}

function history(): Parameters<typeof validateHistory> {
  const record = file(code)
  const all: [number, number, string][] = [
    [1, 25, "exact"],
    [2, 2, "apply"],
  ]
  const gap = {
    key: id,
    file: path,
    kind: "theorem",
    name: "one",
    line: 1,
    column: 8,
    stage: "inference" as const,
    at: 1,
    reason: "exact",
    all,
    was: "full",
  }
  const after = {
    files: 1,
    decl: 1,
    prose: 0,
    proof: 1,
    full: 0,
    empty: 0,
    gap: 1,
    exact: 0,
    errors: 0,
    render: 0,
  }
  return [
    [
      {
        ...record,
        rows: [{ ...record.rows[0], outcome: "missing", missing: structuredClone(all) }],
      },
    ],
    [gap],
    {
      length: 1,
      unique: 1,
      errors: [],
      lost: [],
      remaining: 1,
      regress: [[id, all[0]]],
      groups: { Lib: { after } },
    },
  ]
}

test("validates all historical sites, overlaps and regression keys separately from first markers", () => {
  const args = history()
  const counts = validateHistory(...args)
  assert.equal(counts.sites, 2)
  assert.equal(counts.overlap, 1)
  assert.equal(counts.union, 1)
  assert.equal(counts.exact, 0)
  assert.equal(counts.firstMarkers.exact, 1)
  assert.equal(counts.regress[0][0], id)
  args[1][0].all[1][1]++
  assert.throws(() => validateHistory(...args))
})

test("empty traces have no inference sites; the one-based trace anchor is the body start", () => {
  const [files, gaps, summary] = history()
  Object.assign(files[0].rows[0], {
    outcome: "empty",
    missing: [],
    reason: "no trace",
    bodyStart: { line: 2, character: 4 },
  })
  Object.assign(gaps[0], { stage: "trace", at: 3, reason: "no trace", all: [], was: "missing" })
  const args: Parameters<typeof validateHistory> = [
    files,
    gaps,
    { ...summary, regress: [], groups: {} },
  ]
  const result = validateHistory(...args)
  assert.equal(result.unfinished, 1)
  assert.equal(result.sites, 0)
  gaps[0].at--
  assert.throws(() => validateHistory(...args))
})

test("duplicates, missing records, and disagreements with historical summaries fail closed", () => {
  const [files, gaps, summary] = history()
  assert.throws(() => validateHistory([...files, ...files], gaps, summary), /duplicate file/)
  assert.throws(() => validateHistory(files, [...gaps, ...gaps], summary), /duplicate unsupported/)
  assert.throws(() => validateHistory(files, [], { ...summary, remaining: 0 }))
  assert.throws(() => validateHistory(files, gaps, { ...summary, regress: [] }))
  assert.throws(() => validateHistory(files, gaps, { ...summary, groups: { Lib: { after: {} } } }))
  files[0].rows.push(files[0].rows[0])
  assert.throws(() => validateHistory(files, gaps, summary), /duplicate row/)
})

function pin(head: string, sources: Record<string, string>) {
  return {
    head,
    projectHead: head,
    toolchain: "lean-1",
    lake: "manifest",
    lean: { version: "v1" },
    asmath: { head: "base", node: "26" },
    dependencies: [{ dir: "/mathlib", head: "a" }],
    diagnostic: false,
    files: Object.entries(sources).map(([path, blob]) => ({ path, blob })),
  }
}

test("compares source pins by path and exact blob, including edits to premises", () => {
  const premise = "theorem t (h : P) : P := h"
  const stronger = "theorem t (h : P) (k : Q) : P := h"
  const before = pin("old", {
    [path]: premise,
    "Stable.lean": "same",
    "Old.lean": code,
    "Gone.lean": "gone",
  })
  const after = pin("new", {
    [path]: stronger,
    "Stable.lean": "same",
    "Moved.lean": code,
    "New.lean": "new",
  })
  after.toolchain = "lean-2"
  after.lake = "new manifest"
  after.lean.version = "v2"
  after.asmath = { head: "next", node: "27" }
  assert.deepEqual(compareVersions(before, after), {
    from: "old",
    to: "new",
    versions: [
      { key: "projectHead", from: "old", to: "new" },
      { key: "toolchain", from: "lean-1", to: "lean-2" },
      { key: "lake", from: "manifest", to: "new manifest" },
      { key: "lean", from: "v1", to: "v2" },
      { key: "asmath", from: "base", to: "next" },
      { key: "node", from: "26", to: "27" },
    ],
    added: [{ path: "New.lean", blob: "new" }],
    moved: [{ from: "Old.lean", to: "Moved.lean", blob: code }],
    changed: [{ path, from: premise, to: stronger }],
    deleted: [{ path: "Gone.lean", blob: "gone" }],
    translation: "unverified",
  })
})

test("dependency-only changes do not inherit coverage even when all source blobs match", () => {
  const before = pin("same", { [path]: code })
  const after = structuredClone(before)
  before.dependencies.push({ dir: "/gone", head: "c" })
  after.dependencies = [
    { dir: "/new", head: "d" },
    { dir: "/mathlib", head: "b" },
  ]
  const result = compareVersions(before, after)
  assert.deepEqual(result.versions, [
    { key: "/mathlib", from: "a", to: "b" },
    { key: "/gone", from: "c", to: null },
    { key: "/new", from: null, to: "d" },
  ])
  assert.deepEqual([...result.added, ...result.changed, ...result.deleted, ...result.moved], [])
  assert.equal(result.translation, "unverified")
})

test("copies in either tree, including surviving copies, cannot establish a move", () => {
  const one = pin("one", { [path]: code })
  const two = pin("two", { "A.lean": code, "B.lean": code })
  for (const [before, after] of [
    [one, two],
    [two, one],
  ]) {
    const result = compareVersions(before, after)
    assert.deepEqual(result.moved, [])
    assert.deepEqual(result.deleted, before.files)
    assert.deepEqual(result.added, after.files)
  }
  const other = pin("other", { "A.lean": code, [path]: code })
  assert.deepEqual(compareVersions(two, other).moved, [])
})

test("samples and duplicate pins are not complete source manifests", () => {
  const source = pin("v", { [path]: code })
  assert.throws(() => compareVersions({ ...source, diagnostic: true }, source), /sample/)
  const duplicate = structuredClone(source)
  duplicate.files.push(...source.files)
  assert.throws(() => compareVersions(source, duplicate), /duplicate source/)
  source.dependencies.push(...source.dependencies)
  assert.throws(() => compareVersions(source, source), /duplicate dependency/)
})

function compare(old: string, current: Record<string, string>, record = file(old)) {
  // The fixture uses the source itself as a content-addressed blob.
  return reconcile(
    [record],
    "new",
    new Map([[path, old]]),
    new Map(Object.entries(current)),
    (s) => s,
  )
}

test("an unchanged Git blob still requires a matching old source key at its UTF-16 position", () => {
  const src = `/- 𐐀 -/ ${code}`
  const record = file(src)
  const [same] = compare(src, { [path]: src }, record)
  assert.equal(same.oldKey, `old/${path}/theorem/one/0/17`)
  assert.equal(same.newKey, `new/${path}/theorem/one/0/17`)
  assert.equal(same.disposition, "same-blob")
  record.rows[0].position.character--
  const [missing] = compare(src, { [path]: src }, record)
  assert.equal(missing.disposition, "old-unmatched")
  assert.equal(missing.newKey, null)
})

test("distinguishes shifts, moves, source edits, and deleted paths, not proof outcomes", () => {
  const [moved] = compare(code, { "Lib/New.lean": `\n${code}` })
  assert.equal(moved.disposition, "moved")
  assert.equal(moved.pathDeleted, true)
  assert.equal(moved.newKey, "new/Lib/New.lean/theorem/one/1/8")
  assert.equal(compare(code, { [path]: `\n${code}` })[0].disposition, "moved")
  assert.equal(compare(code, { [path]: `${code}\n` })[0].disposition, "same-source")
  const edited = code.replace("trivial", "simp")
  assert.equal(compare(code, { [path]: edited })[0].disposition, "changed")
  assert.equal(compare(code, { [path]: edited, "Copy.lean": code })[0].disposition, "ambiguous")
  assert.equal(compare(code, {})[0].disposition, "deleted-path")
  assert.equal(compare(code, { [path]: "" })[0].disposition, "unresolved")
  assert.equal(compare(code, { [path]: `namespace Other\n${code}` })[0].newKey, null)
})

test("multiple matches and competing claims on one candidate remain ambiguous", () => {
  const [copies] = compare(code, { "A.lean": code, "B.lean": code })
  assert.equal(copies.disposition, "ambiguous")
  assert.equal(copies.candidates?.length, 2)
  assert.equal(copies.newKey, null)
  const example = "example : True := by trivial"
  const claims = compare(`${example}\n${example}`, { [path]: example })
  assert.equal(claims.length, 2)
  for (const claim of claims) {
    assert.equal(claim.disposition, "ambiguous")
    assert.equal(claim.newKey, null)
  }
  assert.equal(compare(example, { [path]: "example : True := by simp" })[0].newKey, null)
})

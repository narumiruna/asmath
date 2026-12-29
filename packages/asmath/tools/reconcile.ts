// node reconcile.ts ASSETS OPTIMLIB OPTIMLIB_SHA MATHLIB MATHLIB_SHA > report.json
// Historical source candidates only. Neither parser agreement nor deletion closes a gap.
import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { type Declaration, parseSource } from "../src/source.ts"
import type { Manifest, SourceFile } from "./corpus.ts"

type Site = [number, number, string]
type Identity = Pick<Declaration, "kind" | "name" | "position">
type Row = Identity & {
  prose: boolean
  outcome?: "full" | "missing" | "empty"
  missing?: Site[]
  reason?: string
  formulaErrors?: unknown[]
  bad?: unknown[]
  bodyStart?: Declaration["bodyStart"]
}
type File = {
  commit: string
  checkout: string
  f: string
  held: boolean
  status: string
  errors: unknown[]
  rows: Row[]
}
type Gap = {
  key: string
  file: string
  kind: string
  name: string
  line: number
  column: number
  at: number
  stage: "inference" | "trace"
  reason: string
  all: Site[]
  was: string
}
type Summary = {
  length: number
  unique: number
  remaining: number
  errors: unknown[]
  lost: unknown[]
  regress: [string, Site][]
  groups: Record<string, { after: unknown }>
}

function key(commit: string, path: string, { kind, name, position }: Identity) {
  return [commit, path, kind, name, position.line, position.character].join("/")
}

function frequencies<T>(rows: T[], label: (row: T) => string) {
  return Object.fromEntries([...Map.groupBy(rows, label)].map(([k, v]) => [k, v.length]))
}

function counts(files: File[]) {
  const rows = files.flatMap((file) => file.rows)
  const count = (outcome: Row["outcome"]) => rows.filter((r) => r.outcome === outcome).length
  return {
    files: files.length,
    decl: rows.length,
    prose: rows.filter((r) => r.prose).length,
    proof: rows.length - count(undefined),
    full: count("full"),
    empty: count("empty"),
    gap: count("missing"),
    // groups.after.exact counts rows with ONLY exact gaps, unlike gapFirst.
    exact: rows.filter((r) => r.missing?.length && r.missing.every((m) => m[2] === "exact")).length,
  }
}

export function validateHistory(files: File[], unsupported: Gap[], summary: Summary) {
  assert.equal(new Set(files.map((file) => file.f)).size, files.length, "duplicate file")
  assert.equal(files.length, summary.length)
  assert.equal(files.length, summary.unique)
  assert.deepEqual(summary.errors, [])
  assert.deepEqual(summary.lost, [])
  const gaps = new Map(unsupported.map((g) => [g.key, g]))
  assert.equal(gaps.size, unsupported.length, "duplicate unsupported key")
  assert.equal(gaps.size, summary.remaining)
  const seen = new Set<string>()
  let overlap = 0
  for (const { f, commit, rows, status, errors } of files) {
    assert.equal(status, "checked", f)
    assert.deepEqual(errors, [], f)
    for (const row of rows) {
      const id = key(commit, f, row)
      assert(!seen.has(id), `duplicate row ${id}`)
      seen.add(id)
      assert.equal(typeof row.prose, "boolean", id)
      assert.deepEqual(row.bad ?? [], [], id)
      assert.deepEqual(row.formulaErrors ?? [], [], id)
      for (const coordinate of [row.position.line, row.position.character]) {
        assert(Number.isInteger(coordinate) && coordinate >= 0, id)
      }
      const proof = ["theorem", "lemma", "example"].includes(row.kind)
      if (proof) assert(row.outcome && ["full", "missing", "empty"].includes(row.outcome), id)
      else assert.equal(row.outcome, undefined, id)
      const gap = gaps.get(id)
      assert.equal(!!gap, row.outcome === "missing" || row.outcome === "empty", id)
      if (!gap) {
        assert.deepEqual(row.missing ?? [], [], id)
        continue
      }
      if (!row.prose) overlap++
      assert.equal(gap.file, f, id)
      assert.equal(gap.kind, row.kind, id)
      assert.equal(gap.name, row.name, id)
      assert.equal(gap.line, row.position.line + 1, id)
      assert.equal(gap.column, row.position.character, id)
      assert.deepEqual(gap.all, row.missing, id)
      for (const [line, column, marker] of gap.all) {
        assert(Number.isInteger(line) && line > 0 && Number.isInteger(column) && column >= 0, id)
        assert(typeof marker === "string" && marker, id)
      }
      const first = gap.all[0]
      assert.equal(!!first, row.outcome === "missing", id)
      assert.equal(gap.stage, first ? "inference" : "trace", id)
      assert.equal(gap.at, first ? first[0] : (row.bodyStart?.line ?? -1) + 1, id)
      assert.equal(gap.reason, first ? first[2] : row.reason, id)
    }
  }
  for (const id of gaps.keys()) assert(seen.has(id), `orphan gap ${id}`)
  const regress = unsupported.filter((g) => g.was === "full").map((g) => [g.key, g.all[0]])
  assert.deepEqual(regress.toSorted(), summary.regress.toSorted(), "historical regressions")

  // The named sample and the two historical held files overlap the directory totals.
  const groups = Object.keys(summary.groups)
  for (const group of groups) {
    const subset = files.filter(({ f, held }) =>
      group === "six" ? !held && groups.includes(f) : f === group || f.startsWith(`${group}/`),
    )
    assert.deepEqual(
      summary.groups[group].after,
      { ...counts(subset), errors: 0, render: 0 },
      group,
    )
  }
  const firstMarkers = frequencies(
    unsupported.filter((g) => g.all.length),
    (g) => g.all[0][2],
  )
  const totals = counts(files)
  const noProse = totals.decl - totals.prose
  const sites = unsupported.reduce((n, g) => n + g.all.length, 0)
  return {
    ...totals,
    unfinished: gaps.size,
    sites,
    noProse,
    overlap,
    union: noProse + gaps.size - overlap,
    regress,
    firstMarkers,
  }
}

type Tree = Map<string, string>

// A Git-only snapshot has no observed Lean or AsMath runtime.
type SourcePin = Pick<
  Manifest,
  "head" | "projectHead" | "toolchain" | "lake" | "dependencies" | "diagnostic" | "files"
> & {
  lean?: Pick<Manifest["lean"], "version">
  asmath?: Pick<Manifest["asmath"], "head" | "node">
}

function index(pin: SourcePin) {
  assert.equal(pin.diagnostic, false, "A sample cannot establish file additions or deletions")
  const paths = new Map(pin.files.map(({ path, blob }) => [path, blob]))
  assert.equal(paths.size, pin.files.length, "duplicate source path")
  const versions = new Map([
    ["projectHead", pin.projectHead],
    ["toolchain", pin.toolchain],
    ["lake", pin.lake],
    ["lean", pin.lean?.version],
    ["asmath", pin.asmath?.head],
    ["node", pin.asmath?.node],
  ])
  for (const { dir, head } of pin.dependencies) {
    assert(!versions.has(dir), `duplicate dependency: ${dir}`)
    versions.set(dir, head)
  }
  return { paths, versions, blobs: Map.groupBy(pin.files, (file) => file.blob) }
}

// Compare complete source manifests for one library, without reading source or
// carrying proof outcomes forward. Only blobs unique in both trees can move.
export function compareVersions(before: SourcePin, after: SourcePin) {
  const old = index(before)
  const current = index(after)
  const keys = new Set([...old.versions.keys(), ...current.versions.keys()])
  const versions = [...keys].flatMap((key) => {
    const from = old.versions.get(key) ?? null
    const to = current.versions.get(key) ?? null
    return from === to ? [] : [{ key, from, to }]
  })
  const moved = []
  const deleted: SourceFile[] = []
  const changed = []
  for (const file of before.files) {
    const { path, blob } = file
    const next = current.paths.get(path)
    if (next !== undefined) {
      if (next !== blob) changed.push({ path, from: blob, to: next })
      continue
    }
    const copies = current.blobs.get(blob)
    if (old.blobs.get(blob)?.length === 1 && copies?.length === 1 && !old.paths.has(copies[0].path))
      moved.push({ from: path, to: copies[0].path, blob })
    else deleted.push(file)
  }
  const destinations = new Set(moved.map((move) => move.to))
  const added = after.files.filter(({ path }) => !old.paths.has(path) && !destinations.has(path))
  return {
    from: before.head,
    to: after.head,
    versions,
    added,
    moved,
    changed,
    deleted,
    translation: "unverified",
  }
}

// Only added/modified files can contain a newly relocated declaration. Never
// match across libraries, and don't promote short-name coincidences to moves.
export function reconcile(
  files: File[],
  target: string,
  before: Tree,
  after: Tree,
  read: (blob: string) => string,
) {
  const changed = files.some(({ f }) => before.get(f) !== after.get(f))
  const candidates = (path: string, blob: string) =>
    parseSource(read(blob)).map((d) => ({
      path,
      blob,
      d,
      newKey: key(target, path, d),
    }))
  const additions = changed
    ? [...after].flatMap(([path, blob]) =>
        before.get(path) === blob ? [] : candidates(path, blob),
      )
    : []
  const byName = Map.groupBy(additions, ({ d }) => d.name)
  const matches = files.flatMap(({ commit, f, rows }) => {
    const oldBlob = before.get(f)
    assert(oldBlob, `missing historical blob: ${f}`)
    const original = Map.groupBy(candidates(f, oldBlob), ({ d }) => key(commit, f, d))
    return rows.map((row) => {
      const oldKey = key(commit, f, row)
      const [old, duplicate] = original.get(oldKey) ?? []
      const source = { oldKey, oldBlob, pathDeleted: !after.has(f) }
      if (!old || duplicate) return { ...source, disposition: "old-unmatched", choices: [] }
      if (after.get(f) === oldBlob) return { ...source, disposition: "same-blob", choices: [old] }
      const pool = (byName.get(row.name) ?? []).filter(
        ({ d }) => d.kind === row.kind && d.namespace === old.d.namespace,
      )
      const exact = pool.filter(
        ({ d }) =>
          d.code === old.d.code && JSON.stringify(d.context) === JSON.stringify(old.d.context),
      )
      // A copy elsewhere competes with an edit at the old path. Do not pick one.
      const local = pool.filter(({ path }) => path === f && row.name)
      const choices = [...new Set([...exact, ...local])]
      if (exact.length) {
        const disposition = exact[0].newKey === old.newKey ? "same-source" : "moved"
        return { ...source, disposition, choices }
      }
      if (choices.length) return { ...source, disposition: "changed", choices }
      return {
        ...source,
        disposition: source.pathDeleted ? "deleted-path" : "unresolved",
        choices: [],
      }
    })
  })
  const claims = Map.groupBy(
    matches.flatMap((m) => m.choices),
    (c) => c.newKey,
  )
  return matches.map(({ choices, disposition, ...source }) => {
    const ambiguous = choices.length > 1 || (claims.get(choices[0]?.newKey)?.length ?? 0) > 1
    const match = ambiguous ? undefined : choices[0]
    return {
      ...source,
      disposition: ambiguous ? "ambiguous" : disposition,
      newKey: match?.newKey ?? null,
      newBlob: match?.blob ?? null,
      candidates: ambiguous ? choices.map((c) => c.newKey) : undefined,
    }
  })
}

function repository(files: File[], cwd: string, target: string) {
  function git(...args: string[]) {
    return execFileSync("git", ["--no-replace-objects", "--no-lazy-fetch", ...args], {
      cwd,
      encoding: "utf8",
      maxBuffer: 32 * 1024 * 1024,
    })
  }
  function tree(commit: string) {
    assert.match(commit, /^[0-9a-f]{40}$/)
    assert.equal(git("cat-file", "-t", commit).trim(), "commit")
    const blobs: Tree = new Map()
    for (const entry of git("ls-tree", "-rz", commit).split("\0")) {
      const match = /^100\d{3} blob (\w+)\t(.*\.lean)$/s.exec(entry)
      if (match) blobs.set(match[2], match[1])
    }
    return blobs
  }
  const { commit, checkout } = files[0]
  const before = tree(commit)
  const checked = checkout === commit ? before : tree(checkout)
  for (const file of files) {
    assert.equal(file.commit, commit)
    assert.equal(file.checkout, checkout)
    assert.equal(checked.get(file.f), before.get(file.f), `checkout mismatch: ${file.f}`)
  }
  const rows = reconcile(files, target, before, tree(target), (blob) =>
    git("cat-file", "blob", blob),
  )
  return { commit, checkout, target, rows }
}

if (import.meta.main) {
  const [assets, optimlib, optimSha, mathlib, mathSha] = process.argv.slice(2)
  assert(process.argv.length === 7, "Expected ASSETS OPTIMLIB OPTIMLIB_SHA MATHLIB MATHLIB_SHA")
  const read = (file: string) => readFileSync(join(assets, file), "utf8")
  const files: File[] = [0, 1].flatMap((i) =>
    read(`final${i}.jsonl`)
      .trim()
      .split("\n")
      .map((line) => JSON.parse(line)),
  )
  const unsupported: Gap[] = JSON.parse(read("unsupported.json"))
  const historical = validateHistory(files, unsupported, JSON.parse(read("summary.json")))
  const gaps = new Map(unsupported.map((g) => [g.key, g]))
  const rows = new Map(
    files.flatMap(({ commit, f, rows }) => rows.map((row) => [key(commit, f, row), row] as const)),
  )
  const libraries = [
    ["Optimlib", optimlib, optimSha],
    ["Mathlib", mathlib, mathSha],
  ].map(([library, cwd, target]) => {
    const subset = files.filter(({ f }) => f.startsWith("Mathlib/") === (library === "Mathlib"))
    const result = repository(subset, cwd, target)
    const items = result.rows.map((match) => {
      const row = rows.get(match.oldKey)
      assert(row)
      const gap = gaps.get(match.oldKey)
      const old = {
        prose: row.prose,
        outcome: row.outcome,
        stage: gap?.stage,
        reason: gap?.reason,
        at: gap?.at,
        all: gap?.all,
        was: gap?.was,
      }
      return { ...match, old, translation: "unverified" }
    })
    const dispositions = frequencies(items, (item) => item.disposition)
    return { library, ...result, historical: counts(subset), dispositions, rows: items }
  })
  console.log(JSON.stringify({ historical, libraries }, null, 2))
}

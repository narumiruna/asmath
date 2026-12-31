import type { coverageInput } from "./coverage-input.ts"
import type { Site } from "./coverage-sites.ts"

type Input = Awaited<ReturnType<typeof coverageInput>>
type FileResult = Input["files"][number] & { unattributed?: number; observed?: number }
export type Scan = Omit<Input, "root" | "files"> & {
  files: FileResult[]
  lexicon: string
  toolchain?: string
  sites: Site[]
}

function counts(sites: Site[]) {
  const result = {
    observed: sites.length,
    rendered: 0,
    missing: 0,
    incompatible: 0,
    unsupported: 0,
    unverified: 0,
  }
  for (const site of sites) result[site.status]++
  return result
}

function identity(site: Site) {
  const { package: pkg, source, revision } = site
  return { package: pkg, source, revision }
}

function order(a: string, b: string) {
  return a < b ? -1 : a > b ? 1 : 0
}

function rank(sites: Site[]) {
  const group = Map.groupBy(sites, (s) => JSON.stringify([identity(s), s.module, s.target]))
  return [...group.values()]
    .map((rows) => {
      const { module, target, parameters } = rows[0]
      const files = new Set(rows.map((s) => s.path))
      const statements = new Set(
        rows.map((s) => JSON.stringify([s.path, s.owner.line, s.owner.character])),
      )
      return {
        ...identity(rows[0]),
        module,
        target,
        parameters,
        statements: statements.size,
        files: files.size,
        sites: rows.length,
        sample: { path: rows[0].path, line: rows[0].range.start.line },
      }
    })
    .sort(
      (a, b) =>
        b.statements - a.statements ||
        b.files - a.files ||
        b.sites - a.sites ||
        order(a.package, b.package) ||
        order(a.source ?? "", b.source ?? "") ||
        order(a.revision ?? "", b.revision ?? "") ||
        order(a.module, b.module) ||
        order(a.target, b.target),
    )
}

export function report(scan: Scan) {
  const errors = scan.files.flatMap((f) => (f.error ? [{ path: f.path, reason: f.error }] : []))
  const groups = Map.groupBy(scan.sites, (s) => JSON.stringify(identity(s)))
  const packages = [...groups]
    .sort(([a], [b]) => order(a, b))
    .map(([, rows]) => {
      return { ...identity(rows[0]), ...counts(rows) }
    })
  const missing = scan.sites.filter((s) => s.status === "missing")
  return {
    format: 1,
    complete: !errors.length,
    measure:
      "Direct imported definitions in bodies, propositional hypotheses, conclusions and #check only; excludes nested uses, local names and proofs.",
    ...scan,
    errors,
    unattributed: scan.files.reduce((total, f) => total + (f.unattributed ?? 0), 0),
    totals: counts(scan.sites),
    packages,
    candidates: rank(missing.filter((s) => s.reason === "no-entry")),
    onboarding: rank(missing.filter((s) => s.reason === "new-package")),
  }
}

export function coverageText(result: ReturnType<typeof report>) {
  const { files, excluded, errors, complete, totals, candidates, onboarding } = result
  const ratio = !complete
    ? "partial"
    : totals.observed
      ? `${((100 * totals.rendered) / totals.observed).toFixed(1)}%`
      : "N/A"
  const summary = (s: typeof totals) =>
    `${s.rendered}/${s.observed} rendered, ${s.missing} missing, ${s.incompatible} incompatible, ${s.unsupported} unsupported, ${s.unverified} unverified`
  const units = (n: number, word: string) => `${n} ${word}${n === 1 ? "" : "s"}`
  const lines = [
    `Lexicon coverage: ${result.scope === "file" ? `sample ${files[0].path}` : "project"} (${ratio})`,
    result.measure,
    `Files: ${files.length - errors.length} checked, ${errors.length} failed, ${excluded.length} excluded`,
    `Sites: ${summary(totals)}; ${result.unattributed} unattributed`,
  ]
  for (const pkg of result.packages)
    lines.push(
      `  ${pkg.package || "unknown"} @ ${pkg.revision?.slice(0, 8) ?? "?"}: ${summary(pkg)}`,
    )
  for (const f of files) if (f.modified) lines.push(`Modified: ${f.path}`)
  for (const e of errors) lines.push(`Error: ${e.path}: ${e.reason}`)
  for (const status of ["incompatible", "unverified", "unsupported"] as const) {
    const groups = Map.groupBy(
      result.sites.filter((s) => s.status === status),
      (s) => `${s.package || "unknown"}: ${s.reason}`,
    )
    for (const [label, rows] of groups) {
      const { mismatch, target, path, range } = rows[0]
      const detail = mismatch ? ` (expected ${mismatch.expected}, observed ${mismatch.actual})` : ""
      lines.push(
        `${status} ${label}${detail}: ${units(rows.length, "site")}, e.g. ${target} at ${path}:${range.start.line + 1}`,
      )
    }
  }
  for (const [title, ranked] of [
    ["Missing entries", candidates],
    ["Packages needing review", onboarding],
  ] as const) {
    if (!ranked.length) continue
    lines.push(`${title} (potential impact):`)
    for (const item of ranked.slice(0, 10)) {
      lines.push(
        `  ${item.package} / ${item.target}: ${units(item.statements, "statement")}, ${units(item.files, "file")}, ${units(item.sites, "site")} — ${item.sample.path}:${item.sample.line + 1}`,
      )
    }
    if (ranked.length > 10) lines.push(`  ${ranked.length - 10} more; see --json`)
  }
  return `${lines.join("\n")}\n`
}

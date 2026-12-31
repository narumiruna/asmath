import { lstatSync, readdirSync, realpathSync } from "node:fs"
import { isAbsolute, join, normalize, sep } from "node:path"
import { isDeepStrictEqual } from "node:util"
import { fileVersion, InputsChanged } from "./coverage-input.ts"
import type { LeanClient } from "./lean.ts"
import { conflict, declarationConflict, referenced, resolveImports } from "./lexicon.ts"
import { identifier, type Lexicon } from "./lexicon-data.ts"
import { identifyPackage, verifiedArtifact } from "./lexicon-project.ts"
import {
  type Application,
  bindReadings,
  type ImportedReading,
  type ImportedTarget,
  type ObservedSite,
  type ReadingFacts,
} from "./reading-uses.ts"
import { parseReading } from "./readings.ts"
import type { Declaration } from "./source.ts"
import { checked, statementEntry } from "./statement-entry.ts"

export type Site = Omit<ObservedSite, "application"> & {
  path: string
  package: string
  source?: string
  revision?: string
  module: string
  parameters: string[]
  entry: boolean
  status: "rendered" | "unverified" | "incompatible" | "unsupported" | "missing"
  reason: string
  mismatch?: { field: string; expected: unknown; actual: unknown }
}

// Re-exports, notation and instances can change a result without appearing
// in the list of defining modules. Compare the entire prepared build, not
// just the modules that supplied directly observed definitions.
function buildStamps(root: string, packages: string[]) {
  const builds = new Map<string, string>()
  const dirs = new Map<string, string>()
  function visit(dir: string) {
    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      const path = join(dir, entry.name)
      if (entry.isDirectory()) visit(path)
      else if (
        entry.isFile() &&
        /\.(?:olean(?:\.private|\.server)?|ir(?:\.sig)?)$/.test(entry.name)
      )
        builds.set(path, fileVersion(path, root, dirs))
    }
  }
  for (const pkg of packages) {
    const dir = join(pkg, ".lake/build/lib/lean")
    if (
      lstatSync(dir, { throwIfNoEntry: false })?.isDirectory() &&
      realpathSync.native(dir) === dir
    )
      visit(dir)
  }
  return builds
}

/** Keep one owner per package and recheck the loaded modules before publishing a run. */
export function provenance(root: string, packages: string[]) {
  const builds = buildStamps(root, packages)
  const owners = new Map<string, { consumer: string; value: ReturnType<typeof identifyPackage> }>()
  const modules = new Map<
    string,
    { path: string; consumer: string; valid: boolean; unchanged: () => boolean }
  >()
  let changed = false
  function owner(name: string, consumer: string) {
    const previous = owners.get(name)
    if (previous?.consumer === consumer) return previous.value
    const value = identifyPackage(root, name)
    if (previous && !isDeepStrictEqual(previous.value, value)) changed = true
    owners.set(name, { consumer, value })
    return value
  }
  function verify(target: ImportedTarget, consumer: string) {
    const { module, artifact } = target
    const pkg = owner(target.package, consumer)
    if (!pkg) return false
    const key = `${target.package}/${module}`
    const previous = modules.get(key)
    if (previous) {
      if (previous.path !== artifact || (previous.consumer !== consumer && !previous.unchanged()))
        changed = true
      previous.consumer = consumer
      return previous.valid && previous.path === artifact
    }
    // Keep the first verification outcome even if the direct source is dirty.
    // Only compare paths captured in the local snapshot, never worker input alone.
    const valid = verifiedArtifact(pkg.dir, module, artifact)
    const initial = builds.get(artifact)
    function sameBuild() {
      if (!initial) return !valid
      try {
        return realpathSync.native(artifact) === artifact && initial === fileVersion(artifact, root)
      } catch {
        return false
      }
    }
    if (!sameBuild()) changed = true
    modules.set(key, {
      path: artifact,
      consumer,
      valid,
      unchanged: () => verifiedArtifact(pkg.dir, module, artifact) === valid && sameBuild(),
    })
    return valid
  }
  function unchanged() {
    if (changed || !isDeepStrictEqual(builds, buildStamps(root, packages))) return false
    for (const [name, original] of owners)
      if (!isDeepStrictEqual(original.value, identifyPackage(root, name))) return false
    for (const entry of modules.values()) if (!entry.unchanged()) return false
    return true
  }
  // Recheck each consumer's loaded artifacts, including intermediate re-exports.
  // Never stat a worker path that was not in the initial build snapshot.
  function covers(paths: string[]) {
    const dirs = new Map<string, string>()
    for (const path of paths) {
      if (!isAbsolute(path) || path.split(sep).includes("..")) return false
      const file = normalize(path)
      const initial = builds.get(file)
      if (!initial) return false
      if (fileVersion(file, root, dirs) !== initial) throw new InputsChanged()
    }
    return true
  }
  return { owner, verify, unchanged, covers }
}

function key({ owner, range, role, target }: Application | ObservedSite) {
  return JSON.stringify([
    owner.line,
    owner.character,
    range.start.line,
    range.start.character,
    range.end.line,
    range.end.character,
    role,
    target,
  ])
}

function trial(target: ImportedTarget): ImportedReading | undefined {
  if (!target.name.split(".").every((part) => identifier.test(part))) return
  const slots = target.parameters.map((name) => `$\`${name}\``).join(" ")
  const template = parseReading(`Prose: ${slots}`, target.parameters)
  if (template) return { target, template }
}

/** Only the first pass measures actual output. Each subsequent trial asks whether
 * one new definition could pass the same guards, without changing that output. */
export async function classifySites(
  root: string,
  path: string,
  code: string,
  entries: Declaration[],
  index: Lexicon,
  active: Lexicon,
  facts: ReadingFacts,
  pins: ReturnType<typeof provenance>,
  lean: LeanClient,
  version: number,
) {
  const observed = facts.coverage
  if (!observed) throw Error("missing snapshot")
  // Pin all decisions, including rejected imports, before the first hover.
  // Paper and the report must use the same evidence for this snapshot.
  const checks = {
    owner: (name: string) => pins.owner(name, path),
    verify: (target: ImportedTarget) => pins.verify(target, path),
  }
  const imports = resolveImports(root, active, facts, checks)
  for (const target of observed.targets) checks.verify(target)
  const inspections = new Map<Declaration, Awaited<ReturnType<typeof checked>>>()
  const bound = new Set<string>()
  const applied = new Set<string>()
  async function measure(applications: Application[], only?: ImportedReading) {
    const words = only ? new Map(imports).set(only.target.name, only) : imports
    const owners = new Set<Declaration>()
    const tentative = new Set<string>()
    const declarations =
      only && observed?.support ? observed.support.declarations : facts.declarations
    const readings = bindReadings(
      code,
      entries,
      { declarations, applications },
      words,
      (app, d) => {
        if (typeof app.target !== "string" || (only && app.target !== only.target.name)) return
        owners.add(d)
        const id = key(app)
        bound.add(id)
        return () => tentative.add(id)
      },
    )
    for (const d of owners) {
      const inspection = inspections.get(d) ?? (await checked(d, version, lean))
      inspections.set(d, inspection)
      tentative.clear()
      const result = statementEntry(d, inspection, readings.get(d))
      if (result.usedReadings) for (const id of tentative) applied.add(id)
    }
  }
  await measure(facts.applications)
  const targets = Map.groupBy(observed.targets, (target) => target.name)
  const probes = new Map<string, ImportedReading>()
  const unique = new Set<string>()
  const rows = observed.sites.map((site): Site => {
    const { owner, range, role, target: name, application } = site
    const id = key(site)
    if (unique.has(id) || (application && key(application) !== id)) throw Error("inconsistent site")
    unique.add(id)
    const matches = targets.get(name)
    if (!matches?.length) throw Error("missing target")
    const target = matches[0]
    const pkg = index.find((item) => item.package === target.package)
    const expected = pkg?.declarations.find((entry) => entry.name === name)
    const checkout = checks.owner(target.package)
    const row = {
      path,
      owner,
      range,
      role,
      target: name,
      package: target.package,
      module: target.module,
      parameters: target.parameters,
      entry: !!expected,
      source: checkout?.source,
      revision: checkout?.revision,
    }
    if (matches.length !== 1) return { ...row, status: "unverified", reason: "ambiguous-target" }
    if (!checkout) return { ...row, status: "unverified", reason: "checkout" }
    if (!checks.verify(target)) return { ...row, status: "unverified", reason: "artifact" }
    if (target.toolchain !== observed.toolchain) throw Error("inconsistent toolchain")
    if (expected && (!target.signature || !target.definition))
      return { ...row, status: "unverified", reason: "declaration-evidence" }
    const mismatch =
      (pkg &&
        (conflict(pkg, checkout, ["source", "revision"]) ||
          conflict(pkg, target, ["toolchain"]))) ||
      (expected && declarationConflict(expected, target))
    if (mismatch) return { ...row, status: "incompatible", reason: mismatch.field, mismatch }
    if (!application)
      return {
        ...row,
        status: "unsupported",
        reason: target.parameters.length ? "application" : "declaration",
      }
    if (expected) {
      if (applied.has(id)) return { ...row, status: "rendered", reason: "paragraph" }
      return { ...row, status: "unsupported", reason: bound.has(id) ? "statement" : "binding" }
    }
    if (!active.some((p) => p.package === target.package) && !referenced(code, entries, name))
      return { ...row, status: "unsupported", reason: "activation" }
    const candidate = trial(target)
    if (!candidate) return { ...row, status: "unsupported", reason: "slots" }
    probes.set(name, candidate)
    return { ...row, status: "missing", reason: pkg ? "no-entry" : "new-package" }
  })
  if (probes.size) {
    // Unknown named premises can be necessary to validate assignments even when
    // only one of the surrounding applications has a template.
    const companions = observed.support?.applications ?? facts.applications
    const apps = new Map(companions.map((app) => [key(app), app]))
    for (const site of observed.sites) if (site.application) apps.set(key(site), site.application)
    const byLine = Map.groupBy(apps.values(), (app) => app.owner.line)
    const lines = new Map<string, Set<number>>()
    for (const { target, owner } of observed.sites) {
      if (!probes.has(target)) continue
      const group = lines.get(target) ?? new Set<number>()
      group.add(owner.line)
      lines.set(target, group)
    }
    for (const [name, probe] of probes) {
      const relevant = [...(lines.get(name) ?? [])].flatMap((line) => byLine.get(line) ?? [])
      await measure(relevant, probe)
    }
    for (const row of rows) {
      if (row.status !== "missing" || applied.has(key(row))) continue
      row.status = "unsupported"
      row.reason = bound.has(key(row)) ? "statement" : "binding"
    }
  }
  return rows
}

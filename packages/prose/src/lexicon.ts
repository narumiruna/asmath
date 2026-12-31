import { createHash } from "node:crypto"
import { existsSync, readFileSync } from "node:fs"
import { basename, join } from "node:path"
import { isDeepStrictEqual } from "node:util"
import { decodeLexicon, type Evidence, type Lexicon, readLexicon } from "./lexicon-data.ts"
import { identifyPackage, verifiedArtifact } from "./lexicon-project.ts"
import type { ImportedReading, ImportedTarget, ReadingFacts } from "./reading-uses.ts"
import { parseReading } from "./readings.ts"

let bundled: Lexicon | undefined

// Only the checkout reads the authored data. An installation never searches the
// user's project or a parent of the installation for a replacement dictionary.
export function loadLexicon(): Lexicon {
  const dir = import.meta.dirname
  return basename(dir) === "src"
    ? readLexicon(join(dir, "../../../lexicon"))
    : decodeLexicon(readFileSync(join(dir, "lexicon.json"), "utf8"))
}

function cachedLexicon() {
  bundled ??= loadLexicon()
  return bundled
}

// This only gates work, never identity. Direct uses (including open/export)
// generally retain the last name component unless explicitly renamed.
export function referenced(code: string, entries: { code: string }[], name: string) {
  const short = name.slice(name.lastIndexOf(".") + 1)
  return code.includes("renaming") || entries.some((entry) => entry.code.includes(short))
}

export function lexiconFor(
  root: string,
  code: string,
  entries: { code: string }[],
  index?: Lexicon,
): Lexicon {
  if (!/\bimport\b/.test(code) || !existsSync(join(root, "lake-manifest.json"))) return []
  try {
    const data = index ?? cachedLexicon()
    return data.filter((pkg) => pkg.declarations.some((d) => referenced(code, entries, d.name)))
  } catch {
    return []
  }
}

// The Lean worker supplies the structural representation of both expressions,
// not their pretty-printed types. The format is scoped to a Lean version.
export function evidence(target: ImportedTarget): Evidence {
  const digest = (text: string) => createHash("sha256").update(text).digest("hex")
  const { name, module, parameters, predicate, signature, definition } = target
  return {
    name,
    module,
    parameters,
    predicate,
    signature: digest(signature),
    definition: digest(definition),
  }
}

export function conflict<K extends string>(
  expected: Record<K, unknown>,
  actual: Record<K, unknown>,
  keys: readonly K[],
) {
  for (const field of keys) {
    if (!isDeepStrictEqual(expected[field], actual[field]))
      return { field, expected: expected[field], actual: actual[field] }
  }
}

export function declarationConflict(expected: Evidence, actual: ImportedTarget) {
  return conflict(expected, evidence(actual), [
    "name",
    "module",
    "parameters",
    "predicate",
    "signature",
    "definition",
  ])
}

export function resolveImports(
  root: string,
  lexicon: Lexicon,
  facts: ReadingFacts,
  checks = {
    owner: (name: string) => identifyPackage(root, name),
    verify: (target: ImportedTarget, dir: string) =>
      verifiedArtifact(dir, target.module, target.artifact),
  },
) {
  const readings = new Map<string, ImportedReading>()
  if (!facts.imports?.length) return readings
  const used = new Set(facts.applications.map((app) => app.target))
  const unique = new Map<string, ImportedTarget | undefined>()
  for (const target of facts.imports) {
    if (used.has(target.name)) unique.set(target.name, unique.has(target.name) ? undefined : target)
  }
  for (const pkg of lexicon) {
    const targets = pkg.declarations.flatMap(({ reading, ...expected }) => {
      const actual = unique.get(expected.name)
      if (
        !actual?.signature ||
        !actual.definition ||
        conflict(pkg, actual, ["package", "toolchain"]) ||
        declarationConflict(expected, actual)
      )
        return []
      return [{ target: actual, reading }]
    })
    if (!targets.length) continue
    const owner = checks.owner(pkg.package)
    if (!owner || conflict(pkg, owner, ["source", "revision"])) continue
    const artifacts = new Map<string, string>()
    for (const { target, reading } of targets) {
      if (!artifacts.has(target.module)) {
        if (!checks.verify(target, owner.dir)) continue
        artifacts.set(target.module, target.artifact)
      }
      if (artifacts.get(target.module) !== target.artifact) continue
      const template = parseReading(`Prose: ${reading}`, target.parameters)
      if (template) readings.set(target.name, { target, template })
    }
  }
  return readings
}

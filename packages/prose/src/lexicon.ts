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
export function lexiconFor(root: string, code: string, entries: { code: string }[]): Lexicon {
  if (!/\bimport\b/.test(code) || !existsSync(join(root, "lake-manifest.json"))) return []
  try {
    const dir = import.meta.dirname
    bundled ??=
      basename(dir) === "src"
        ? readLexicon(join(dir, "../../../lexicon"))
        : decodeLexicon(readFileSync(join(dir, "lexicon.json"), "utf8"))
    // Avoid starting the custom worker just because a module name appeared in
    // the import header. A direct use (including open/export) retains the last
    // name component unless it was explicitly renamed. This only gates work;
    // it never selects a reading.
    if (code.includes("renaming")) return bundled
    return bundled.filter((pkg) =>
      pkg.declarations.some((d) => {
        const short = d.name.slice(d.name.lastIndexOf(".") + 1)
        return entries.some((entry) => entry.code.includes(short))
      }),
    )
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

export function resolveImports(root: string, lexicon: Lexicon, facts: ReadingFacts) {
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
        actual.package !== pkg.package ||
        actual.toolchain !== pkg.toolchain ||
        !isDeepStrictEqual(expected, evidence(actual))
      )
        return []
      return [{ target: actual, reading }]
    })
    if (!targets.length) continue
    const owner = identifyPackage(root, pkg.package)
    if (!owner || owner.revision !== pkg.revision || owner.source !== pkg.source) continue
    const artifacts = new Map<string, string>()
    for (const { target, reading } of targets) {
      if (!artifacts.has(target.module)) {
        if (!verifiedArtifact(owner.dir, target.module, target.artifact)) continue
        artifacts.set(target.module, target.artifact)
      }
      if (artifacts.get(target.module) !== target.artifact) continue
      const template = parseReading(`Prose: ${reading}`, target.parameters)
      if (template) readings.set(target.name, { target, template })
    }
  }
  return readings
}

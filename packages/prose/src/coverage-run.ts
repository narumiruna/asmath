import { createHash } from "node:crypto"
import { join } from "node:path"
import { isDeepStrictEqual } from "node:util"
import { coverageEnvironment, coverageInput, coverageSource } from "./coverage-input.ts"
import { report, type Scan } from "./coverage-report.ts"
import { classifySites, provenance } from "./coverage-sites.ts"
import { fileOptions } from "./file-options.ts"
import { LeanClient, readingWorker } from "./lean.ts"
import { lexiconFor } from "./lexicon.ts"
import type { Lexicon } from "./lexicon-data.ts"
import { parseSource } from "./source.ts"

function digest(index: Lexicon) {
  return createHash("sha256").update(JSON.stringify(index)).digest("hex")
}

function names(index: Lexicon) {
  return [...new Set(index.flatMap((pkg) => pkg.declarations.map((d) => d.name)))]
}

/** Fresh inputs per invocation. Never share a server or a failed file's counts. */
export async function scanCoverage(input: string, load: () => Lexicon) {
  const before = await coverageInput(input)
  const { root, files, ...meta } = before
  const pins = provenance(root)
  const index = load()
  const reviewed = names(index)
  const scan: Scan = { ...meta, files: [], sites: [], lexicon: digest(index) }
  for (const file of files) {
    const result: Scan["files"][number] = { ...file }
    scan.files.push(result)
    if (file.error) continue
    let error = "source-changed"
    let lean: LeanClient | undefined
    try {
      const path = join(root, file.path)
      const code = await coverageSource(root, file)
      if (!readingWorker()) {
        result.error = "worker-unavailable"
        continue
      }
      error = "setup-rejected"
      const env = coverageEnvironment(root)
      fileOptions(path, root, env)
      error = "source-changed"
      await coverageSource(root, file)
      error = "check-failed"
      const entries = parseSource(code)
      const active = lexiconFor(root, code, entries, index)
      lean = new LeanClient(root, true, env)
      const diagnostics = await lean.check(path, code, 1, names(active), reviewed)
      const failure = diagnostics.find((d) => d.severity === 1)
      if (failure) {
        result.error = `lean-error:L${failure.line + 1}`
        continue
      }
      const facts = lean.readings(1)
      if (!facts?.coverage?.toolchain) {
        result.error = "worker-snapshot-unavailable"
        continue
      }
      scan.toolchain ??= facts.coverage.toolchain
      if (scan.toolchain !== facts.coverage.toolchain) {
        result.error = "toolchain-changed"
        continue
      }
      error = "collection-failed"
      const sites = await classifySites(
        root,
        file.path,
        code,
        entries,
        index,
        active,
        facts,
        pins,
        lean,
        1,
      )
      if (lean.hadQueryFailure) {
        result.error = "query-failed"
        continue
      }
      result.unattributed = facts.coverage.unattributed
      result.observed = sites.length
      for (const site of sites) scan.sites.push(site)
    } catch {
      result.error = error
    } finally {
      await lean?.close()
    }
  }
  if (
    !isDeepStrictEqual(before, await coverageInput(input)) ||
    !pins.unchanged() ||
    scan.lexicon !== digest(load())
  )
    throw Error("Coverage inputs changed; discard the results and rerun on stable inputs.")
  return report(scan)
}

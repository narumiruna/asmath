import { createHash } from "node:crypto"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { isDeepStrictEqual } from "node:util"
import {
  coverageEnvironment,
  coverageInput,
  coverageSource,
  guardProject,
  InputsChanged,
} from "./coverage-input.ts"
import { report, type Scan } from "./coverage-report.ts"
import { classifySites, provenance } from "./coverage-sites.ts"
import { decodeSetup, lakeSetup } from "./file-options.ts"
import { LeanClient, readingWorker } from "./lean.ts"
import { lexiconFor } from "./lexicon.ts"
import { type Lexicon, parseJson } from "./lexicon-data.ts"
import { lakeProject } from "./project.ts"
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
  const checkProject = guardProject(before)
  let pins: ReturnType<typeof provenance> | undefined
  const index = load()
  const reviewed = names(index)
  const scan: Scan = { ...meta, files: [], sites: [], lexicon: digest(index) }
  for (const file of files) {
    const result: Scan["files"][number] = { ...file }
    scan.files.push(result)
    if (file.error) continue
    let error = "source-changed"
    let lean: LeanClient | undefined
    let setupDir: string | undefined
    const path = join(root, file.path)
    try {
      const code = await coverageSource(root, file)
      const worker = readingWorker()
      if (!worker) {
        result.error = "worker-unavailable"
        continue
      }
      checkProject(path)
      error = "setup-rejected"
      const { env, packages } = coverageEnvironment(root)
      pins ??= provenance(root, packages)
      checkProject(path)
      if (lakeProject(root)) {
        const setup = JSON.stringify(parseJson(lakeSetup(path, root, env)))
        decodeSetup(setup)
        // Feed the exact validated setup to the server, not a second Lake
        // lookup. Import artifact maps can be too large for the environment.
        setupDir = mkdtempSync(resolve(tmpdir(), "prose-setup-"))
        env.PROSE_LAKE_SETUP = join(setupDir, "setup.json")
        writeFileSync(env.PROSE_LAKE_SETUP, setup, { flag: "wx" })
        env.LAKE = worker
      } else {
        env.LAKE = ""
      }
      checkProject(path)
      error = "source-changed"
      await coverageSource(root, file)
      error = "check-failed"
      const entries = parseSource(code)
      const active = lexiconFor(root, code, entries, index)
      lean = new LeanClient(root, true, env)
      const diagnostics = await lean.check(path, code, 1, names(active), reviewed)
      if (setupDir) {
        error = "setup-rejected"
        if (readFileSync(join(setupDir, "used"), "utf8") !== path) throw Error("wrong setup")
        error = "check-failed"
      }
      const failure = diagnostics.find((d) => d.severity === 1)
      if (failure) {
        result.error = `lean-error:L${failure.line + 1}`
        continue
      }
      const facts = lean.readings(1)
      if (!facts?.coverage?.toolchain || !Array.isArray(facts.coverage.artifacts)) {
        result.error = "worker-snapshot-unavailable"
        continue
      }
      scan.toolchain ??= facts.coverage.toolchain
      if (scan.toolchain !== facts.coverage.toolchain) {
        result.error = "toolchain-changed"
        continue
      }
      if (!pins.covers(facts.coverage.artifacts)) {
        result.error = "untracked-build"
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
    } catch (cause) {
      if (cause instanceof InputsChanged) throw cause
      result.error = error
    } finally {
      await lean?.close()
      if (setupDir) rmSync(setupDir, { recursive: true, force: true })
      checkProject(path)
    }
  }
  if (
    !isDeepStrictEqual(before, await coverageInput(input)) ||
    (pins && !pins.unchanged()) ||
    scan.lexicon !== digest(load())
  )
    throw new InputsChanged()
  return report(scan)
}

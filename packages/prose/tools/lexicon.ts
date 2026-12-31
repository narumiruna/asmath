import { execFileSync } from "node:child_process"
import { existsSync, readFileSync, writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { isDeepStrictEqual } from "node:util"
import { LeanClient } from "../src/lean.ts"
import { evidence } from "../src/lexicon.ts"
import {
  decodeLexicon,
  type Evidence,
  identifier,
  lakePackage,
  type Manifest,
  parseJson,
  readLexicon,
  readPhrases,
} from "../src/lexicon-data.ts"
import { identifyPackage, verifiedArtifact } from "../src/lexicon-project.ts"

const root = resolve(import.meta.dirname, "../../../lexicon")

// Check a virtual import header in the prepared consumer. Never add commands to
// the library or try to derive signatures by parsing Lean source as text.
export async function inspect(
  project: string,
  pkg: string,
  requests: { module: string; name: string }[],
): Promise<Manifest> {
  const owner = identifyPackage(project, pkg)
  if (!owner) throw Error(`Cannot verify Git package ${pkg} in ${project}`)
  const modules = new Set(requests.map((r) => r.module))
  const lines = [...modules].map((module) => {
    if (!module.split(".").every((part) => identifier.test(part)))
      throw Error(`Invalid module ${module}`)
    return `import ${module}`
  })
  const client = new LeanClient(project, true)
  try {
    const errors = await client.check(
      join(project, "ProseLexicon.lean"),
      `${lines.join("\n")}\n`,
      1,
      requests.map((r) => r.name),
    )
    const error = errors.find((d) => d.severity === 1)
    if (error) throw Error(error.message)
    const imports = client.readings(1)?.imports
    if (!imports) throw Error("Reading worker unavailable; check Lean and worker settings")
    const declarations: Evidence[] = []
    for (const request of requests) {
      const target = imports.find((t) => t.name === request.name)
      if (!target)
        throw Error(`${pkg}: missing or unsupported ${request.name} in ${request.module}`)
      if (target.package !== pkg || target.module !== request.module)
        throw Error(`${request.name}: moved to ${target.package}/${target.module}`)
      if (!verifiedArtifact(owner.dir, target.module, target.artifact))
        throw Error(`${request.name}: unverified source or artifact ${target.artifact}`)
      declarations.push(evidence(target))
    }
    if (!declarations.length || !isDeepStrictEqual(owner, identifyPackage(project, pkg)))
      throw Error(`Empty or changed package ${pkg}`)
    return {
      format: 1,
      package: pkg,
      source: owner.source,
      revision: owner.revision,
      toolchain: imports[0].toolchain,
      declarations,
    }
  } finally {
    client.close()
  }
}

export function differences(before: Manifest | undefined, after: Manifest) {
  const old = new Map(before?.declarations.map((d) => [d.name, d]))
  const changes = after.declarations.map((d) => {
    const prev = old.get(d.name)
    old.delete(d.name)
    const status = !prev
      ? "missing"
      : prev.module !== d.module
        ? "moved"
        : isDeepStrictEqual(prev, d)
          ? "unchanged"
          : "changed"
    return `${status} ${d.module}: ${d.name} (${d.parameters.join(", ")})`
  })
  for (const d of old.values()) changes.push(`removed ${d.module}: ${d.name}`)
  return changes
}

async function run(args: string[]) {
  if (!args.length) {
    for (const pkg of readLexicon(root))
      console.log(`${pkg.package}: ${pkg.declarations.length} reviewed entries`)
    return
  }
  const [mode, dir, pkg, module, name] = args
  if (
    !dir ||
    !pkg ||
    !lakePackage.test(pkg) ||
    !(mode === "inspect"
      ? args.length === 5
      : (mode === "check" || mode === "update") && args.length === 3)
  )
    throw Error(
      "Usage: npm run lexicon -- [check|update PROJECT PACKAGE | inspect PROJECT PACKAGE MODULE DECLARATION]",
    )
  const project = resolve(dir)
  if (mode === "inspect") {
    console.log(JSON.stringify(await inspect(project, pkg, [{ module, name }]), null, 2))
    return
  }
  const folder = join(root, pkg)
  const phrases = readPhrases(folder)
  const next = await inspect(project, pkg, phrases)
  const file = join(folder, "manifest.json")
  const previous = existsSync(file)
    ? (parseJson(readFileSync(file, "utf8")) as Manifest)
    : undefined
  console.log(`${pkg}: ${next.source} @ ${next.revision} (Lean ${next.toolchain})`)
  if (previous) {
    for (const key of ["package", "source", "revision", "toolchain"] as const)
      if (previous[key] !== next[key])
        console.log(`changed ${key}: ${previous[key]} → ${next[key]}`)
  }
  for (const line of differences(previous, next)) console.log(line)
  const indexed = next.declarations.map((entry, i) => ({ ...entry, reading: phrases[i].reading }))
  decodeLexicon(JSON.stringify([{ ...next, declarations: indexed }]))
  if (mode === "update") {
    const formatted = execFileSync("biome", ["format", `--stdin-file-path=${file}`], {
      input: JSON.stringify(next),
    })
    writeFileSync(file, formatted)
  } else if (!isDeepStrictEqual(previous, next)) throw Error(`${file}: review required`)
}

if (import.meta.main) {
  run(process.argv.slice(2)).catch((error) => {
    console.error(error.message)
    process.exitCode = 1
  })
}

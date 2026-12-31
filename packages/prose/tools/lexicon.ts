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
  previous?: Manifest,
): Promise<Manifest> {
  const owner = identifyPackage(project, pkg)
  if (!owner) throw Error(`Cannot verify Git package ${pkg} in ${project}`)
  const client = new LeanClient(project, true)
  try {
    const verified = new Map<string, Evidence>()
    const failures = new Map<string, string>()
    let version = 0
    let toolchain: string | undefined
    // A missing module must not hide changes in other modules. Keep the final
    // declaration order independent of the order in which modules were checked.
    for (const [module, group] of Map.groupBy(requests, (r) => r.module)) {
      if (!module.split(".").every((part) => identifier.test(part)))
        throw Error(`Invalid module ${module}`)
      const diagnostics = await client.check(
        join(project, "ProseLexicon.lean"),
        `import ${module}\n`,
        ++version,
        group.map((r) => r.name),
      )
      const error = diagnostics.find((d) => d.severity === 1)
      if (error) {
        for (const { name } of group) failures.set(name, `${name}: ${module}: ${error.message}`)
        continue
      }
      const imports = client.readings(version)?.imports
      if (!imports) throw Error("Reading worker unavailable; check Lean and worker settings")
      for (const { name } of group) {
        const target = imports.find((t) => t.name === name)
        if (!target) failures.set(name, `missing or unsupported ${name} in ${module}`)
        else if (target.package !== pkg || target.module !== module)
          failures.set(name, `${name}: moved to ${target.package}/${target.module}`)
        else if (!verifiedArtifact(owner.dir, target.module, target.artifact))
          failures.set(name, `${name}: unverified source or artifact ${target.artifact}`)
        else {
          toolchain ??= target.toolchain
          if (toolchain !== target.toolchain) throw Error("Lean version changed during inspection")
          verified.set(name, evidence(target))
        }
      }
    }
    if (!isDeepStrictEqual(owner, identifyPackage(project, pkg)))
      throw Error(`Changed package ${pkg}`)
    const declarations = requests.flatMap(({ name }) => verified.get(name) ?? [])
    if (failures.size) {
      const prior = previous?.declarations.filter((d) => !failures.has(d.name))
      const changes = differences(prior && { declarations: prior }, { declarations })
      throw Error(`${pkg}: ${[...failures.values(), ...changes].join("\n")}`)
    }
    if (!toolchain) throw Error(`Empty package ${pkg}`)
    return {
      format: 1,
      package: pkg,
      source: owner.source,
      revision: owner.revision,
      toolchain,
      declarations,
    }
  } finally {
    client.close()
  }
}

type Declarations = Pick<Manifest, "declarations">

export function differences(before: Declarations | undefined, after: Declarations) {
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
  const file = join(folder, "manifest.json")
  const previous = existsSync(file)
    ? (parseJson(readFileSync(file, "utf8")) as Manifest)
    : undefined
  const next = await inspect(project, pkg, phrases, previous)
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

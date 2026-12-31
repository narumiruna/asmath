import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { resolve } from "node:path"
import { lakeProject } from "./project.ts"

export type FileOptions = { module?: string; args: string[] }

export function decodeSetup(json: string): FileOptions {
  const { name, options, plugins, dynlibs } = JSON.parse(json)
  assert(typeof name === "string" && name.trim().length, "Missing Lake module name")
  assert.deepEqual(plugins, [], "Offline checking does not load Lake plugins")
  assert.deepEqual(dynlibs, [], "Offline checking does not load Lake dynamic libraries")
  assert(options && typeof options === "object" && !Array.isArray(options), "Missing Lake options")
  for (const [key, value] of Object.entries(options)) {
    // This process-wide restriction must be set before imports. Weak keys and
    // string values are only resolved later, when it is too late to enforce it.
    if (key === "meta.restrict" || key === "weak.meta.restrict")
      assert.equal(value, false, "Offline checking cannot enforce meta.restrict")
    assert(
      key.length &&
        (typeof value === "boolean" ||
          typeof value === "string" ||
          (typeof value === "number" && Number.isSafeInteger(value) && value >= 0)),
      `Invalid Lean option: ${key}`,
    )
  }
  // Lake cannot assign a module to an unsaved file. Lean still resolves the path.
  const args = ["--options", JSON.stringify(options)]
  return name === "_unknown" ? { args } : { module: name, args }
}

// Trusted offline checks only. Ask for the owning library's server options without
// requesting any imports from disk. Both frontends elaborate the header in stdin.
export function fileOptions(file: string, project?: string, env = process.env): FileOptions {
  if (!project || !lakeProject(project)) return { args: [] }
  const header = JSON.stringify({ imports: [], isModule: false })
  const result = execFileSync(
    "lake",
    ["--no-build", "--no-cache", "setup-file", resolve(project, file), header],
    { cwd: project, env, encoding: "utf8", timeout: 30_000, killSignal: "SIGKILL", stdio: "pipe" },
  )
  return decodeSetup(result)
}

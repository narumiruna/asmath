import { isUtf8 } from "node:buffer"
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { lstatSync, readFileSync, realpathSync, statSync } from "node:fs"
import { devNull } from "node:os"
import { delimiter, dirname, isAbsolute, join, parse, resolve, sep } from "node:path"
import { lakePackage, parseJson } from "./lexicon-data.ts"
import { lakeProject, projectFile, projectRoot } from "./project.ts"

type Source = { path: string; digest?: string; modified?: boolean; error?: string }
type Input = {
  root: string
  scope: "file" | "project"
  head?: string
  config: string
  files: Source[]
  excluded: { path: string; reason: string }[]
}

const lakefiles = ["lakefile.lean", "lakefile.toml"]
const markers = [...lakefiles, ".git"]
const dependencies = new Set([".lake", "lake-packages", "lean_packages", "node_modules"])
const utf8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true })

function digest(bytes: Buffer | string) {
  return createHash("sha256").update(bytes).digest("hex")
}

function entry(path: string) {
  return lstatSync(path, { throwIfNoEntry: false })
}

function readLocal(path: string) {
  if (!entry(path)?.isFile() || realpathSync.native(path) !== path) throw Error("unsafe-file")
  return readFileSync(path)
}

function configFiles(root: string) {
  return [...lakefiles, "lake-manifest.json", "lean-toolchain"].map((name) => {
    const path = join(root, name)
    const file = entry(path)
    if (!file) return null
    if (!file.isFile()) throw Error("unsafe-config")
    return path
  })
}

// Only local plumbing. Never consult the index, filters, replacement objects or a parent checkout.
function gitBytes(root: string, ...args: string[]) {
  return execFileSync(
    "git",
    [
      "--git-dir=.git",
      "--no-replace-objects",
      "--no-lazy-fetch",
      "--literal-pathspecs",
      "-c",
      `core.hooksPath=${devNull}`,
      "-c",
      "core.fsmonitor=false",
      ...args,
    ],
    {
      cwd: root,
      env: {
        PATH: process.env.PATH,
        GIT_CONFIG_GLOBAL: devNull,
        GIT_CONFIG_NOSYSTEM: "1",
        GIT_ALLOW_PROTOCOL: "",
        GIT_OPTIONAL_LOCKS: "0",
      },
      stdio: ["ignore", "pipe", "ignore"],
      timeout: 10_000,
      killSignal: "SIGKILL",
      maxBuffer: 32 << 20,
    },
  )
}

function git(root: string, ...args: string[]) {
  return utf8.decode(gitBytes(root, ...args))
}

const objectId = /^(?:[a-f0-9]{40}|[a-f0-9]{64})$/

function revision(root: string) {
  const repo = join(root, ".git")
  const dir = entry(repo)
  if (!dir) return
  if (
    !dir.isDirectory() ||
    !entry(join(repo, "config"))?.isFile() ||
    !entry(join(repo, "objects"))?.isDirectory() ||
    !entry(join(repo, "refs"))?.isDirectory() ||
    entry(join(repo, "packed-refs"))?.isSymbolicLink() ||
    entry(join(repo, "commondir")) ||
    entry(join(repo, "objects/info/alternates"))
  )
    throw Error("unsafe-checkout")
  // Git can resolve a loose branch through a symlink or another symbolic ref.
  const value = readLocal(join(repo, "HEAD")).toString().trimEnd()
  if (!objectId.test(value)) {
    if (!value.startsWith("ref: refs/") || value.includes("..")) throw Error("unsafe-head")
    const ref = join(repo, value.slice(5))
    if (entry(ref) && !objectId.test(readLocal(ref).toString().trimEnd())) throw Error("unsafe-ref")
  }
  const keys = git(root, "config", "--file=.git/config", "--no-includes", "--name-only", "-zl")
  if (
    keys
      .split("\0")
      .some((key) => /^(include.*\.path|core\.worktree|extensions\.worktreeconfig)$/i.test(key))
  )
    throw Error("unsafe-checkout")
  const result = git(root, "rev-parse", "--show-toplevel", "--revs-only", "HEAD", "HEAD^{commit}")
  if (result === `${root}\n`) return // Unborn branch: still usable for an explicit sample.
  const head = result.split("\n")[1]
  if (!objectId.test(head) || result !== `${root}\n${head}\n${head}\n`) throw Error("invalid-head")
  return head
}

// Even setup-file --no-build can materialize a missing dependency, change
// its origin, or check out the locked revision. Do not let Lake repair inputs.
function prepared(root: string) {
  const manifest = parseJson(utf8.decode(readLocal(join(root, "lake-manifest.json")))) as Record<
    string,
    unknown
  >
  if (
    !Array.isArray(manifest.packages) ||
    (manifest.packagesDir ?? ".lake/packages") !== ".lake/packages" ||
    (manifest.lakeDir ?? ".lake") !== ".lake" ||
    (process.env.LAKE_PKG_URL_MAP && process.env.LAKE_PKG_URL_MAP !== "{}")
  )
    throw Error("unsupported-layout")
  const packages = [root]
  for (const dep of manifest.packages) {
    const name = typeof dep.name === "string" ? dep.name.replace(/^«(.*)»$/, "$1") : ""
    if (!lakePackage.test(name)) throw Error("unsupported-dependency")
    if (dep.type === "path" && !dep.copy) {
      // A local dependency can re-export a Git package. Pin its build, but
      // never grant it Lexicon ownership or follow a path outside the project.
      const path = dep.dir
      if (typeof path !== "string" || !path || isAbsolute(path) || path.split(sep).includes(".."))
        throw Error("unsupported-dependency")
      const dir = resolve(root, path)
      if (dir === root || realpathSync.native(dir) !== dir || !lakeProject(dir))
        throw Error("unprepared-dependency")
      packages.push(dir)
      continue
    }
    if (dep.type !== "git" || typeof dep.url !== "string" || !dep.url)
      throw Error("unsupported-dependency")
    const dir = join(root, ".lake/packages", name)
    if (
      realpathSync.native(dir) !== dir ||
      !dep.rev ||
      revision(dir) !== dep.rev ||
      git(dir, "remote", "get-url", "origin").trimEnd() !== dep.url
    )
      throw Error("unprepared-dependency")
    packages.push(dir)
  }
  return packages
}

function executable(root: string, name: string) {
  for (const dir of process.env.PATH?.split(delimiter) ?? []) {
    const path = resolve(root, dir, name)
    const file = statSync(path, { throwIfNoEntry: false })
    if (file?.isFile() && file.mode & 0o111) return { path, file }
  }
}

function installedToolchain(elan: string, root: string, env: NodeJS.ProcessEnv) {
  function run(...args: string[]) {
    return execFileSync(elan, args, {
      cwd: root,
      env,
      stdio: "pipe",
      encoding: "utf8",
      timeout: 10_000,
      killSignal: "SIGKILL",
    })
  }
  let state: string
  try {
    state = run("dump-state", "--no-net")
  } catch {
    // Older distro packages do not have dump-state. Only accept an explicit
    // installed pin or a single marked default, not a channel to be resolved.
    const list = run("toolchain", "list").trim().split("\n")
    let name = env.ELAN_TOOLCHAIN
    for (let dir = root; !name; dir = dirname(dir)) {
      const file = join(dir, "lean-toolchain")
      if (entry(file)) {
        name = readLocal(file).toString().trim()
        break
      }
      if (dir === dirname(dir)) break
    }
    name ??= list.find((line) => line.includes("(default)"))?.split(" ")[0]
    if (name && list.some((line) => line.split(" ")[0] === name)) return name
    throw Error("toolchain-not-installed")
  }
  const { toolchains } = JSON.parse(state)
  const name = toolchains.resolved_active?.live?.Ok ?? toolchains.resolved_active?.cached
  if (
    !name ||
    !toolchains.installed.some((t: { resolved_name: string }) => t.resolved_name === name)
  )
    throw Error("toolchain-not-installed")
  return name
}

export function coverageEnvironment(root: string) {
  const lake = lakeProject(root)
  const packages = lake ? prepared(root) : []
  if (lake) {
    // The server normally honors LAKE even when the command on PATH differs.
    const override = process.env.LAKE
    if (override !== undefined && override !== executable(root, "lake")?.path)
      throw Error("conflicting-lake")
  }
  const env: NodeJS.ProcessEnv = { ...process.env }
  for (const key of Object.keys(env)) if (key.startsWith("GIT_")) delete env[key]
  Object.assign(env, {
    GIT_ALLOW_PROTOCOL: "",
    GIT_NO_LAZY_FETCH: "1",
    GIT_OPTIONAL_LOCKS: "0",
    GIT_CONFIG_GLOBAL: devNull,
    GIT_CONFIG_NOSYSTEM: "1",
    LAKE_NO_CACHE: "true",
  })
  // The elan proxies can download a toolchain even for a version query.
  const elan = executable(root, "elan")
  if (
    elan &&
    (lake ? ["lake", "lean"] : ["lean"]).some((name) => {
      const proxy = executable(root, name)
      return proxy?.file.ino === elan.file.ino && proxy.file.dev === elan.file.dev
    })
  ) {
    env.ELAN_TOOLCHAIN = installedToolchain(elan.path, root, env)
  }
  return { env, packages }
}

function tree({ root, head, excluded }: Input, sample?: string) {
  const entries = new Map<string, { mode: string; blob: string }>()
  if (!head) return entries
  const args = sample ? ["--", sample] : []
  // Git paths are byte strings. Do not let an unrelated path break the scan,
  // or map two distinct filenames to the same replacement character.
  const bytes = gitBytes(root, "ls-tree", "-rz", head, ...args)
  for (let start = 0; start < bytes.length; ) {
    const end = bytes.indexOf(0, start)
    if (end < 0) throw Error("invalid-tree")
    const row = bytes.subarray(start, end)
    start = end + 1
    const tab = row.indexOf(9)
    if (tab < 0) throw Error("invalid-tree")
    const match = /^(100644|100755|120000|160000) (?:blob|commit) ([0-9a-f]+)$/.exec(
      utf8.decode(row.subarray(0, tab)),
    )
    if (!match) throw Error("invalid-tree")
    const [, mode, blob] = match
    const path = row.subarray(tab + 1)
    if (!isUtf8(path)) {
      if (mode === "160000" || path.subarray(-5).equals(Buffer.from(".lean")))
        excluded.push({ path: `unsafe-${digest(path)}`, reason: "unsafe-path" })
      continue
    }
    entries.set(utf8.decode(path), { mode, blob })
  }
  return entries
}

// Inspect every ancestor before looking for a nested project's (possibly untracked) markers.
function exclusion(root: string, path: string, tracked?: ReadonlyMap<string, unknown>) {
  const parts = path.split("/")
  if (
    /[\\\p{Cc}\p{Cf}\p{Zl}\p{Zp}]/u.test(path) ||
    parts.some((part) => !part || part === ".." || part === ".")
  )
    return "unsafe-path"
  if (parts.at(-1) === "lakefile.lean") return "lakefile"
  let prefix = ""
  for (const part of parts) {
    if (dependencies.has(part)) return "dependency"
    if (part.startsWith(".")) return "hidden"
    prefix = prefix ? `${prefix}/${part}` : part
    if (entry(join(root, prefix))?.isSymbolicLink()) return "symlink"
    if (
      prefix !== path &&
      markers.some((name) => tracked?.has(`${prefix}/${name}`) || entry(join(root, prefix, name)))
    )
      return "nested-project"
  }
}

function collect(input: Input, sample?: string) {
  const { root, head, files, excluded } = input
  const tracked = tree(input, sample)
  for (const path of sample ? [sample] : [...tracked.keys()].sort()) {
    const item = tracked.get(path)
    if (!path.endsWith(".lean") && item?.mode !== "160000") continue
    try {
      const reason =
        exclusion(root, path, tracked) ??
        (item?.mode === "160000" ? "submodule" : item?.mode === "120000" ? "symlink" : undefined)
      if (reason) {
        excluded.push({ path: reason === "unsafe-path" ? `unsafe-${digest(path)}` : path, reason })
        continue
      }
      const bytes = readLocal(join(root, path))
      const file: Source = { path, digest: digest(bytes) }
      if (head) {
        const blob = createHash(head.length === 40 ? "sha1" : "sha256")
          .update(`blob ${bytes.length}\0`)
          .update(bytes)
          .digest("hex")
        file.modified = blob !== item?.blob
      }
      if (!isUtf8(bytes)) file.error = "invalid-utf8"
      files.push(file)
    } catch {
      files.push({ path, error: "unreadable-source" })
    }
  }
  if (sample && excluded.length) throw Error("excluded-source")
  return input
}

function configDigest(root: string) {
  return digest(JSON.stringify(configFiles(root).map((path) => path && digest(readLocal(path)))))
}

export class InputsChanged extends Error {
  constructor() {
    super("Coverage inputs changed; discard the results and rerun on stable inputs.")
  }
}

// Local identities never enter the report. Renaming and restoring a directory
// can leave all its files unchanged, so include each parent up to the Lake root.
// A directory cache belongs to one synchronous pass, never to the whole scan.
export function fileVersion(path: string, root?: string, dirs = new Map<string, string>()): string {
  let prefix = ""
  if (root && path !== root) {
    const dir = dirname(path)
    if (dir === path) throw new InputsChanged()
    prefix = dirs.get(dir) ?? fileVersion(dir, root, dirs)
    dirs.set(dir, prefix)
  }
  const file = lstatSync(path, { bigint: true, throwIfNoEntry: false })
  if (!file || file.isSymbolicLink()) throw new InputsChanged()
  return `${prefix}/${file.dev}:${file.ino}:${file.size}:${file.mtimeNs}:${file.ctimeNs}`
}

export function guardProject({ root, head, config, files }: Input) {
  function versions() {
    return configFiles(root)
      .map((path) => path && fileVersion(path))
      .join("/")
  }
  const initial = versions()
  const project = lakeProject(root) ? root : undefined
  const sources = new Map<string, string>()
  const dirs = new Map<string, string>()
  for (const file of files) {
    if (file.error) continue
    const path = join(root, file.path)
    sources.set(path, fileVersion(path, project, dirs))
  }
  return (path: string) => {
    try {
      if (
        realpathSync.native(root) === root &&
        projectRoot(path) === root &&
        realpathSync.native(path) === path &&
        sources.get(path) === fileVersion(path, project) &&
        revision(root) === head &&
        configDigest(root) === config &&
        versions() === initial
      )
        return
    } catch {
      // A checkout or config that became unreadable also invalidates the run.
    }
    throw new InputsChanged()
  }
}

export async function coverageInput(input: string): Promise<Input> {
  try {
    // resolve() alone would erase a symlink followed by ".." before checking it.
    let path = isAbsolute(input) ? parse(input).root : process.cwd()
    for (const part of input.split(sep)) {
      if (!part) continue
      path = join(path, part)
      if (entry(path)?.isSymbolicLink()) throw Error("unsafe-path")
    }
    if (!input || realpathSync.native(input) !== path) throw Error("unsafe-path")
    const project = entry(path)?.isDirectory()
    const root = project ? path : projectRoot(path)
    if (project && !lakeProject(root)) throw Error("invalid-project")
    const file = project ? undefined : await projectFile(root, path)
    if (file && file.path !== path) throw Error("unsafe-path")
    const config = configDigest(root)
    const head = revision(root)
    if (project && !head) throw Error("missing-head")
    return collect(
      { root, scope: project ? "project" : "file", head, config, files: [], excluded: [] },
      file?.name,
    )
  } catch {
    throw Error("Expected a local Lake project at its Git root or a saved .lean source file.")
  }
}

export async function coverageSource(root: string, file: Source): Promise<string> {
  try {
    if (
      file.error ||
      !file.digest ||
      realpathSync.native(root) !== root ||
      !file.path.endsWith(".lean") ||
      exclusion(root, file.path)
    )
      throw Error("unsafe-source")
    configFiles(root)
    const bytes = readLocal(join(root, file.path))
    if (digest(bytes) !== file.digest) throw Error("digest-mismatch")
    return utf8.decode(bytes)
  } catch {
    throw Error("source-changed")
  }
}

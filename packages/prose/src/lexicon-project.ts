import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { lstatSync, readFileSync, realpathSync } from "node:fs"
import { devNull } from "node:os"
import { join, resolve } from "node:path"
import { github, identifier, lakePackage, type Manifest, parseJson } from "./lexicon-data.ts"

type Checkout = Pick<Manifest, "source" | "revision"> & { dir: string }

const commitId = /^[0-9a-f]{40}$/

function sourceOf(url: unknown) {
  if (typeof url !== "string") return
  const source = url
    .replace(/^git@github\.com:/, "https://github.com/")
    .replace(/\/$/, "")
    .replace(/\.git$/i, "")
  if (github.test(source)) return source
}

function regular(path: string, limit = Infinity) {
  const file = lstatSync(path)
  return file.isFile() && file.size <= limit && realpathSync.native(path) === path
}

// Git can resolve a loose branch through a symlink. Only accept a detached
// commit, a direct loose ref or a ref that Git resolves from packed-refs.
function directHead(repo: string) {
  const head = join(repo, "HEAD")
  if (!regular(head, 4096)) return false
  const value = readFileSync(head, "utf8").trimEnd()
  if (commitId.test(value)) return true
  if (!value.startsWith("ref: refs/") || value.includes("..")) return false
  const ref = join(repo, value.slice(5))
  if (!lstatSync(ref, { throwIfNoEntry: false })) return regular(join(repo, "packed-refs"))
  return regular(ref, 4096) && commitId.test(readFileSync(ref, "utf8").trimEnd())
}

function directRepository(dir: string) {
  const repo = join(dir, ".git")
  return (
    regular(join(repo, "config"), 1 << 20) &&
    lstatSync(join(repo, "objects")).isDirectory() &&
    lstatSync(join(repo, "refs")).isDirectory() &&
    directHead(repo) &&
    !lstatSync(join(repo, "packed-refs"), { throwIfNoEntry: false })?.isSymbolicLink() &&
    !lstatSync(join(repo, "commondir"), { throwIfNoEntry: false }) &&
    !lstatSync(join(repo, "objects/info/alternates"), { throwIfNoEntry: false })
  )
}

// Read plumbing only. Do not discover a parent repository, follow replacements,
// inherit Git overrides or let a partial clone fetch a missing object.
function git(dir: string, ...args: string[]) {
  return execFileSync(
    "git",
    ["--no-lazy-fetch", "--no-replace-objects", "-C", dir, "--git-dir=.git", ...args],
    {
      env: {
        PATH: process.env.PATH,
        GIT_CONFIG_GLOBAL: devNull,
        GIT_CONFIG_NOSYSTEM: "1",
        GIT_ALLOW_PROTOCOL: "",
        GIT_OPTIONAL_LOCKS: "0",
      },
      encoding: "utf8",
      stdio: ["ignore", "pipe", "ignore"],
      timeout: 750,
      killSignal: "SIGKILL",
      maxBuffer: 8192,
    },
  )
}

function checkout(dir: string): Checkout | undefined {
  if (!directRepository(dir)) return
  // Require one literal origin. Includes and redirected worktrees are unsupported.
  const config = git(
    dir,
    "config",
    "--file=.git/config",
    "--no-includes",
    "--get-regexp",
    String.raw`^(remote\.origin\.url|include.*\.path|core\.worktree|extensions\.worktreeconfig)$`,
  )
  const source = sourceOf(/^remote\.origin\.url (.*)\n$/.exec(config)?.[1])
  if (!source) return
  const result = git(dir, "rev-parse", "--show-toplevel", "HEAD", "HEAD^{commit}")
  const [root, revision, commit] = result.split("\n")
  if (root === dir && revision === commit && commitId.test(revision))
    return { dir, source, revision }
}

/** Never follow a path supplied by a Lake lockfile. Only the requested owner matters. */
export function identifyPackage(root: string, pkg: string): Checkout | undefined {
  try {
    if (!root || !lakePackage.test(pkg)) return
    const project = resolve(root)
    const file = join(project, "lake-manifest.json")
    if (realpathSync.native(root) !== project || !regular(file, 1 << 20)) return
    const text = new TextDecoder("utf-8", { fatal: true }).decode(readFileSync(file))
    const lock = parseJson(text) as Record<string, unknown>
    if (
      typeof lock.name !== "string" ||
      !lock.name ||
      !Array.isArray(lock.packages) ||
      (lock.lakeDir !== undefined && lock.lakeDir !== ".lake") ||
      (lock.packagesDir !== undefined && lock.packagesDir !== ".lake/packages")
    )
      return
    const matches = lock.packages.filter((p) => p?.name === pkg)
    if (lock.name === pkg) return matches.length ? undefined : checkout(project)
    if (matches.length !== 1) return
    const [pin] = matches
    const source = sourceOf(pin.url)
    if (
      !source ||
      pin.type !== "git" ||
      typeof pin.rev !== "string" ||
      !commitId.test(pin.rev) ||
      pin.subDir != null ||
      pin.subdir != null ||
      pin.dir != null ||
      pin.path != null ||
      (pin.manifestFile !== undefined && pin.manifestFile !== "lake-manifest.json") ||
      (pin.configFile !== undefined && !["lakefile.lean", "lakefile.toml"].includes(pin.configFile))
    )
      return
    const actual = checkout(join(project, ".lake/packages", pkg))
    if (actual?.source === source && actual.revision === pin.rev) return actual
  } catch {
    return
  }
}

/** The worker checks the loaded declaration. Also require the direct module's committed source. */
export function verifiedArtifact(dir: string, module: string, path: string): boolean {
  try {
    if (resolve(dir) !== dir || module.length > 4096) return false
    const parts = module.split(".")
    if (!parts.every((part) => identifier.test(part))) return false
    const name = parts.join("/")
    if (path !== join(dir, ".lake/build/lib/lean", `${name}.olean`) || !regular(path)) return false
    for (const suffix of [".private", ".server"]) {
      const sidecar = lstatSync(path + suffix, { throwIfNoEntry: false })
      if (sidecar && !sidecar.isFile()) return false
    }
    const file = `${name}.lean`
    const source = join(dir, file)
    if (!regular(source, 4 << 20) || !directRepository(dir)) return false
    // Compare raw bytes with HEAD's regular blob, not the index or a filtered diff.
    const bytes = readFileSync(source)
    const hash = createHash("sha1").update(`blob ${bytes.length}\0`).update(bytes).digest("hex")
    const entry = git(dir, "ls-tree", "-l", "HEAD", "--", file)
    const blob = /^100(?:644|755) blob ([0-9a-f]{40}) +([0-9]+)\t/.exec(entry)
    return blob?.[1] === hash && Number(blob[2]) === bytes.length
  } catch {
    return false
  }
}

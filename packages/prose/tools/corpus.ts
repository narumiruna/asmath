import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { createHash, randomUUID } from "node:crypto"
import {
  closeSync,
  existsSync,
  globSync,
  linkSync,
  mkdirSync,
  openSync,
  readdirSync,
  readFileSync,
  readSync,
  realpathSync,
  renameSync,
  statSync,
  unlinkSync,
  writeFileSync,
} from "node:fs"
import { delimiter, join, resolve, sep } from "node:path"
import { extractorPath } from "../src/extractor.ts"

function git(cwd: string, ...args: string[]) {
  return execFileSync("git", ["--no-replace-objects", ...args], {
    cwd,
    encoding: "utf8",
    maxBuffer: 32 << 20,
  }).trimEnd()
}

function revision(root: string) {
  assert.equal(git(root, "rev-parse", "--show-toplevel"), root, "Expected a repository root")
  return git(root, "rev-parse", "HEAD")
}

function digest(data: string | Buffer) {
  return createHash("sha256").update(data).digest("hex")
}

// Only the executable is large. Cache its digest, never its bytes or a whole runtime pin.
let cachedExecutable: { key: string; digest: string } | undefined

function executableDigest(path: string) {
  function key() {
    const info = statSync(path, { bigint: true, throwIfNoEntry: false })
    if (!info) return
    assert(info.isFile() && realpathSync(path) === path, "Expected a local extractor executable")
    return [path, info.dev, info.ino, info.size, info.mtimeNs, info.ctimeNs].join(":")
  }
  const before = key()
  if (!before) {
    cachedExecutable = undefined
    return null
  }
  if (cachedExecutable?.key === before) return cachedExecutable.digest
  const hash = createHash("sha256")
  const chunk = Buffer.alloc(1 << 20)
  const fd = openSync(path, "r")
  try {
    for (;;) {
      const n = readSync(fd, chunk)
      if (!n) break
      hash.update(chunk.subarray(0, n))
    }
  } finally {
    closeSync(fd)
  }
  assert.equal(key(), before, "Extractor changed while hashing")
  cachedExecutable = { key: before, digest: hash.digest("hex") }
  return cachedExecutable.digest
}

export function extractorRuntime(root: string) {
  const files = globSync(
    [
      "Main.lean",
      "Prose.lean",
      "Prose/**/*.lean",
      "lakefile.toml",
      "lakefile.lean",
      "lake-manifest.json",
      "lean-toolchain",
      ".lake/build/lib/lean/**/*.{olean,olean.private,olean.server,ilean,ir,so,dll,dylib}",
    ],
    { cwd: root },
  )
    .map((file) => file.split(sep).join("/"))
    .sort()
  return {
    files: files.map((file) => {
      const path = join(root, file)
      assert.equal(realpathSync(path), path, `Expected a local extractor input: ${file}`)
      return [file, digest(readFileSync(path))]
    }),
    executable: executableDigest(extractorPath(root)),
  }
}

function runtime() {
  const root = resolve(import.meta.dirname, "../../..")
  const files = ["package-lock.json", "packages/prose/package.json"]
  for (const name of ["src", "tools", "web"]) {
    const dir = `packages/prose/${name}`
    for (const file of readdirSync(join(root, dir)).sort()) files.push(`${dir}/${file}`)
  }
  return {
    node: process.version,
    head: revision(root),
    files: files.map((path) => [path, digest(readFileSync(join(root, path)))]),
    extractor: extractorRuntime(join(root, "packages/prose-lean")),
  }
}

function changes(root: string) {
  const dirty = git(
    root,
    "status",
    "--porcelain=v1",
    "-z",
    "--untracked-files=all",
    "--no-renames",
    "--",
    "*.lean",
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
  )
  return dirty
    .split("\0")
    .filter(Boolean)
    .map((item) => item.slice(3))
}

// Source revisions alone do not identify the compiled modules that Lean reads.
// This is a local change detector, not a check that a build was correct.
export function buildStamp(roots: string[], projectDir: string, excluded: Set<string>) {
  const revision = createHash("sha256")
  for (const root of roots) {
    if (!existsSync(root)) continue
    for (const file of readdirSync(root, { recursive: true, encoding: "utf8" }).sort()) {
      const match = /^(.*?)\.(?:olean(?:\.private|\.server)?|ir|so|dll|dylib)$/.exec(file)
      if (!match || (root === projectDir && excluded.has(match[1].split(sep).join("/") + ".lean")))
        continue
      const info = statSync(join(root, file), { bigint: true })
      revision.update(
        JSON.stringify([
          root,
          file,
          String(info.ino),
          String(info.size),
          String(info.mtimeNs),
          String(info.ctimeNs),
        ]),
      )
    }
  }
  return revision.digest("hex")
}

function environment(cwd: string, modified: string[]) {
  const run = (exe: string, ...args: string[]) =>
    execFileSync(exe, args, { cwd, encoding: "utf8" }).trim()
  const version = run("lean", "--version")
  assert.equal(
    run("lake", "env", "lean", "--version"),
    version,
    "Lake and LSP use different Lean versions",
  )
  const paths = run("lake", "env", process.execPath, "-p", "process.env.LEAN_PATH || ''")
    .split(delimiter)
    .filter(Boolean)
    .map((p) => resolve(cwd, p))
  return {
    version,
    paths,
    override: process.env.ELAN_TOOLCHAIN,
    leanPath: process.env.LEAN_PATH,
    artifacts: buildStamp(paths, join(cwd, ".lake/build/lib/lean"), new Set(modified)),
  }
}

export function pin(input: string, subset: string[] = [], cwd = input) {
  const root = realpathSync(input)
  const project = realpathSync(cwd)
  const head = revision(root)
  const packages = JSON.parse(readFileSync(join(project, "lake-manifest.json"), "utf8"))
  const dependencies = packages.packages.map((p: { name: string; rev: string }) => {
    const dir = realpathSync(join(project, packages.packagesDir, p.name))
    const actual = revision(dir)
    assert.equal(actual, p.rev, `Unexpected revision for ${p.name}`)
    assert.deepEqual(changes(dir), [], `Modified dependency: ${p.name}`)
    return { dir, head: actual }
  }) as { dir: string; head: string }[]
  const diagnostic = subset.length > 0
  if (root !== project)
    assert(
      diagnostic && dependencies.some((dep) => dep.dir === root),
      "Only a pinned project dependency can be sampled",
    )
  const modified = changes(project)
  if (!diagnostic) {
    assert.equal(modified.length, 0, "Full replay needs clean Lean sources and project inputs")
    assert(
      existsSync(join(project, ".lake/build/lib/lean")),
      "Full replay needs local Lake build products; build the project and its dependencies first",
    )
  }
  for (const item of modified) {
    assert(
      !["lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"].includes(item),
      "Modified Lean project configuration",
    )
  }
  const files = git(root, "ls-tree", "-rz", head)
    .split("\0")
    .flatMap((row) => {
      if (!row.endsWith(".lean")) return []
      const match = /^100\d{3} blob (\w+)\t(.+)$/s.exec(row)
      assert(match, `Not an ordinary Lean source: ${row}`)
      const [, blob, path] = match
      if (diagnostic && !subset.includes(path)) return []
      assert(root !== project || !modified.includes(path), `Modified source: ${path}`)
      return [{ path, blob }]
    })
  assert(
    files.length && (!diagnostic || files.length === subset.length),
    "Missing or duplicate Lean files",
  )
  const manifest = {
    root,
    project,
    head,
    tree: git(root, "rev-parse", `${head}^{tree}`),
    projectHead: revision(project),
    lean: environment(project, modified),
    toolchain: readFileSync(join(project, "lean-toolchain"), "utf8").trim(),
    lake: digest(readFileSync(join(project, "lake-manifest.json"))),
    dependencies,
    // Keep the field name used by archived replay manifests.
    asmath: runtime(),
    diagnostic,
    files,
  }
  return { ...manifest, id: digest(JSON.stringify(manifest)) }
}

export type Manifest = ReturnType<typeof pin>
export type SourceFile = Manifest["files"][number]

// A sample is never full coverage. Unrelated drafts may change outside the
// selected files, but no changed project module may enter the import closure.
export function modifiedModules(m: Manifest) {
  return m.diagnostic
    ? changes(m.project).map((path) => path.replace(/\.lean$/, "").replaceAll("/", "."))
    : []
}

export function verify(m: Manifest, imports: Set<string>, before: string[]) {
  const fresh = pin(m.root, m.diagnostic ? m.files.map((file) => file.path) : [], m.project)
  assert.equal(fresh.id, m.id, "Inputs changed during replay; discard these results")
  checkImports(imports, [...before, ...modifiedModules(m)])
}

export function checkImports(imports: Set<string>, modified: string[]) {
  for (const name of modified) assert(!imports.has(name), `Modified import: ${name}`)
}

export function source(m: Manifest, file: SourceFile) {
  const path = join(m.root, file.path)
  assert.equal(realpathSync(path), path)
  const code = readFileSync(path)
  const blob = createHash(file.blob.length === 40 ? "sha1" : "sha256")
    .update(`blob ${code.length}\0`)
    .update(code)
    .digest("hex")
  assert.equal(blob, file.blob, `Source differs from the pinned blob: ${file.path}`)
  return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(code)
}

export function openRun(dir: string, m: Manifest) {
  mkdirSync(dir, { recursive: true })
  assert(!existsSync(join(dir, "INVALID")), "Invalidated replay; use a fresh output directory")
  const path = join(dir, "manifest.json")
  const pending = join(dir, ".pending")
  mkdirSync(pending, { recursive: true })
  if (!existsSync(path)) {
    assert(
      readdirSync(dir).every((name) => name === ".pending") || existsSync(path),
      "Expected an empty output directory",
    )
    const temp = join(pending, randomUUID())
    writeFileSync(temp, JSON.stringify(m), { flag: "wx" })
    try {
      linkSync(temp, path)
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== "EEXIST") throw error
    } finally {
      unlinkSync(temp)
    }
  }
  assert(
    readFileSync(path, "utf8") === JSON.stringify(m),
    "Replay manifest mismatch; use a fresh output directory",
  )
}

function filename(file: SourceFile) {
  return `${digest(file.path)}.json`
}

export function writeShard<T extends { errors: string[] }>(
  dir: string,
  m: Manifest,
  file: SourceFile,
  result: T,
) {
  const path = join(dir, filename(file))
  const record = { id: m.id, file, result }
  // Keep partial writes out of the merge set. The run can resume after a crash.
  const pending = join(dir, ".pending")
  const temp = join(pending, randomUUID())
  writeFileSync(temp, JSON.stringify({ ...record, checksum: digest(JSON.stringify(record)) }), {
    flag: "wx",
  })
  // A retry can supersede a failure, never a published collection. Even
  // concurrent workers must not silently overwrite one another's results.
  const failed = join(pending, filename(file))
  if (result.errors.length) {
    assert(!existsSync(path), "Duplicate successful collection")
    renameSync(temp, failed)
  } else {
    try {
      linkSync(temp, path)
    } finally {
      unlinkSync(temp)
    }
    if (existsSync(failed)) unlinkSync(failed)
  }
}

export function readShard<T>(dir: string, m: Manifest, file: SourceFile): T | undefined {
  const published = join(dir, filename(file))
  const path = existsSync(published) ? published : join(dir, ".pending", filename(file))
  if (!existsSync(path)) return
  const { id, file: actual, result, checksum } = JSON.parse(readFileSync(path, "utf8"))
  assert.equal(id, m.id, `Wrong revision: ${file.path}`)
  assert(
    Array.isArray(result.errors) && (path === published) === (result.errors.length === 0),
    "Invalid shard state",
  )
  assert.deepEqual(actual, file)
  assert.equal(
    checksum,
    digest(JSON.stringify({ id, file, result })),
    `Corrupt result: ${file.path}`,
  )
  return result
}

export function* merge<T>(dir: string, m: Manifest) {
  const expected = ["manifest.json", ".pending", ...m.files.map(filename)]
  assert.equal(new Set(expected).size, expected.length, "Duplicate input")
  const allowed = new Set(expected)
  assert(
    readdirSync(dir).every((name) => allowed.has(name)),
    "Missing, duplicate or unexpected output",
  )
  assert.equal(
    readFileSync(join(dir, "manifest.json"), "utf8"),
    JSON.stringify(m),
    "Manifest mismatch",
  )
  for (const file of m.files) {
    const result = readShard<T>(dir, m, file)
    assert(result, `Missing result: ${file.path}`)
    yield { file, result }
  }
}

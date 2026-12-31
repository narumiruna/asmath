import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import {
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  renameSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs"
import { devNull, tmpdir } from "node:os"
import { dirname, join, relative } from "node:path"
import test, { type TestContext } from "node:test"
import {
  coverageEnvironment,
  coverageInput,
  coverageSource,
  guardProject,
} from "../src/coverage-input.ts"

const source = "#check Nat\n"
const digest = (data: string | Buffer) => createHash("sha256").update(data).digest("hex")

function fixture(t: TestContext) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "prose-input-")))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const root = join(dir, "sample")
  const path = (name: string) => join(root, name)
  function write(name: string, data: string | Buffer = source) {
    mkdirSync(dirname(path(name)), { recursive: true })
    writeFileSync(path(name), data)
  }
  function git(...args: string[]) {
    return execFileSync("git", ["-c", `core.hooksPath=${devNull}`, ...args], {
      cwd: root,
      encoding: "utf8",
      env: {
        PATH: process.env.PATH,
        GIT_CONFIG_GLOBAL: devNull,
        GIT_CONFIG_NOSYSTEM: "1",
        GIT_ALLOW_PROTOCOL: "",
        GIT_AUTHOR_NAME: "Fixture",
        GIT_AUTHOR_EMAIL: "fixture@example.invalid",
        GIT_COMMITTER_NAME: "Fixture",
        GIT_COMMITTER_EMAIL: "fixture@example.invalid",
      },
    }).trim()
  }
  function project() {
    write("lakefile.toml", 'name = "sample"\n')
    if (!existsSync(path(".git"))) git("init", "--template=", "--initial-branch=main", "-q")
    git("add", "-f", ".")
    git("commit", "-qm", "fixture")
    return git("rev-parse", "HEAD")
  }
  return { root, path, write, git, project }
}

test("a distro elan proxy must use an installed version without fetching", (t) => {
  const { root, path, write } = fixture(t)
  write(
    "elan",
    `#!/bin/sh
case "$*" in
  "dump-state --no-net") exit 1 ;;
  "toolchain list") echo "leanprover/lean4:v4.37.1 (default)" ;;
  *) touch unexpected;exit 1 ;;
esac
`,
  )
  chmodSync(path("elan"), 0o755)
  symlinkSync("elan", path("lean"))
  const env = process.env
  process.env = { ...env, PATH: root, GIT_DIR: "unused" }
  delete process.env.ELAN_TOOLCHAIN
  t.after(() => {
    process.env = env
  })
  write("lean-toolchain", "leanprover/lean4:v4.37.1")
  const { env: options } = coverageEnvironment(root)
  assert.equal(options.ELAN_TOOLCHAIN, "leanprover/lean4:v4.37.1")
  assert.equal(options.GIT_ALLOW_PROTOCOL, "")
  assert.equal(options.GIT_DIR, undefined)
  write("lean-toolchain", "leanprover/lean4:v4.99.0")
  assert.throws(() => coverageEnvironment(root), /toolchain-not-installed/)
  assert(!existsSync(path("unexpected")))
})

test("project selects sorted HEAD sources, not the index, and checks raw worktree bytes", async (t) => {
  const { root, path, write, project, git } = fixture(t)
  write("Z.lean")
  write("A folder/α.lean")
  write("a.txt")
  const head = project()
  write("Z.lean", "staged")
  write("Added.lean")
  git("add", "Z.lean", "Added.lean")
  write("Draft.lean")
  const code = "\ufeff#check Nat\r\n"
  write("Z.lean", code)
  write(".gitattributes", "*.lean text eol=lf filter=unexpected\n")
  git("config", "filter.unexpected.clean", "touch unexpected; cat")
  git("config", "core.fsmonitor", "touch unexpected")
  write(`.git/refs/replace/${head}`, `${"a".repeat(40)}\n`)
  const index = readFileSync(path(".git/index"))
  const original = process.env.GIT_DIR
  process.env.GIT_DIR = path("not-a-repository")
  t.after(() => {
    if (original === undefined) delete process.env.GIT_DIR
    else process.env.GIT_DIR = original
  })
  const input = await coverageInput(root)
  assert.equal(input.root, root)
  assert.equal(input.scope, "project")
  assert.equal(input.head, head)
  assert.match(input.config, /^[a-f0-9]{64}$/)
  assert.deepEqual(input.files, [
    { path: "A folder/α.lean", digest: digest(source), modified: false },
    { path: "Z.lean", digest: digest(code), modified: true },
  ])
  assert.equal(await coverageSource(root, input.files[1]), code)
  assert.deepEqual(await coverageInput(root), input)
  assert.deepEqual(readFileSync(path(".git/index")), index)
  assert(!existsSync(path("unexpected")))
})

test("exclude unsafe paths, symlinks, nested projects, dependencies and submodules", async (t) => {
  const { root, path, write, project, git } = fixture(t)
  const exclusions = {
    ".hidden/A.lean": "hidden",
    ".lake/packages/Dep/Lib.lean": "dependency",
    "A/.Draft.lean": "hidden",
    "Dir/Child.lean": "symlink",
    "Link.lean": "symlink",
    "Nested/File.lean": "nested-project",
    "New/File.lean": "nested-project",
    "NewGit/File.lean": "nested-project",
    "Old/File.lean": "nested-project",
    "Replaced.lean": "symlink",
    "lake-packages/Lib.lean": "dependency",
    "lakefile.lean": "lakefile",
    "node_modules/File.lean": "dependency",
  }
  for (const name of Object.keys(exclusions)) write(name)
  write("Good.lean")
  write("Nested/lakefile.toml")
  write("Old/lakefile.toml")
  write("bad\nline.lean")
  rmSync(path("Link.lean"))
  symlinkSync("Good.lean", path("Link.lean"))
  const rev = project()
  git("update-index", "--add", "--cacheinfo", `160000,${rev},Submodule`)
  git("commit", "-qm", "synthetic gitlink")
  rmSync(path("Old/lakefile.toml"))
  write("New/lakefile.lean")
  write("NewGit/.git")
  rmSync(path("Link.lean"))
  write("Link.lean")
  rmSync(path("Replaced.lean"))
  symlinkSync("Good.lean", path("Replaced.lean"))
  renameSync(path("Dir"), path("../outside"))
  symlinkSync(path("../outside"), path("Dir"))
  const { files, excluded } = await coverageInput(root)
  assert.deepEqual(
    files.map((file) => file.path),
    ["Good.lean"],
  )
  assert.deepEqual(Object.fromEntries(excluded.map(({ path, reason }) => [path, reason])), {
    ...exclusions,
    Submodule: "submodule",
    [`unsafe-${digest("bad\nline.lean")}`]: "unsafe-path",
  })
})

test("non-UTF-8 Git paths do not hide independent Lean sources", async (t) => {
  const { root, write, project, git } = fixture(t)
  write("Good.lean")
  project()
  // Add the raw names to Git even on filesystems which cannot store them.
  const raw = (suffix: string) => Buffer.concat([Buffer.from([0xff]), Buffer.from(suffix)])
  const prefix = Buffer.from(`100644 ${git("rev-parse", "HEAD:Good.lean")}\t`)
  const records = [".txt", ".lean"].flatMap((suffix) => [prefix, raw(suffix), Buffer.of(0)])
  execFileSync("git", ["update-index", "-z", "--index-info"], {
    cwd: root,
    input: Buffer.concat(records),
    env: { PATH: process.env.PATH, GIT_CONFIG_GLOBAL: devNull, GIT_CONFIG_NOSYSTEM: "1" },
  })
  git("commit", "-qm", "raw filenames")
  const { files, excluded } = await coverageInput(root)
  assert.deepEqual(files, [{ path: "Good.lean", digest: digest(source), modified: false }])
  assert.deepEqual(excluded, [{ path: `unsafe-${digest(raw(".lean"))}`, reason: "unsafe-path" }])
})

test("deleted, nonregular and malformed selected sources are failures, not exclusions", async (t) => {
  const { root, path, write, project } = fixture(t)
  for (const name of ["A.lean", "B.lean", "C.lean", "D.lean"]) write(name)
  project()
  rmSync(path("A.lean"))
  rmSync(path("B.lean"))
  mkdirSync(path("B.lean"))
  const bytes = Buffer.from([0xff])
  write("C.lean", bytes)
  const { files, excluded } = await coverageInput(root)
  assert.deepEqual(excluded, [])
  assert.deepEqual(files, [
    { path: "A.lean", error: "unreadable-source" },
    { path: "B.lean", error: "unreadable-source" },
    { path: "C.lean", error: "invalid-utf8", digest: digest(bytes), modified: true },
    { path: "D.lean", digest: digest(source), modified: false },
  ])
  await assert.rejects(coverageSource(root, { path: "C.lean", digest: digest(bytes) }))
  assert.equal(await coverageSource(root, files[3]), source)
})

test("a saved file uses the CLI owner, including standalone and untracked samples", async (t) => {
  const { root, path, write, project } = fixture(t)
  write("Lib/Only.lean")
  const file = path("Lib/Only.lean")
  const standalone = await coverageInput(relative(process.cwd(), file))
  assert.equal(standalone.root, dirname(file))
  assert.equal(standalone.head, undefined)
  assert.equal(standalone.scope, "file")
  assert.deepEqual(standalone.files, [{ path: "Only.lean", digest: digest(source) }])
  const head = project()
  assert.deepEqual((await coverageInput(file)).files, [
    { path: "Lib/Only.lean", digest: digest(source), modified: false },
  ])
  write("Lib/*.lean")
  const draft = await coverageInput(path("Lib/*.lean"))
  assert.equal(draft.root, root)
  assert.equal(draft.scope, "file")
  assert.equal(draft.head, head)
  assert.deepEqual(draft.files, [{ path: "Lib/*.lean", digest: digest(source), modified: true }])
  write("Lib/lakefile.toml", "")
  const nested = await coverageInput(file)
  assert.equal(nested.root, dirname(file))
  assert.equal(nested.head, undefined)
  await assert.rejects(coverageInput(nested.root))
})

test("reject symlink traversal even when .. would erase the link from the normalized path", async (t) => {
  const { root, path, project, write } = fixture(t)
  write("File.lean")
  project()
  write("../other/sample/File.lean")
  mkdirSync(path("../other/child"))
  symlinkSync(path("../other/child"), path("../link"))
  const indirect = `${dirname(root)}/link/../sample`
  assert.notEqual(realpathSync.native(indirect), root)
  for (const selected of [indirect, `${indirect}/File.lean`])
    await assert.rejects(coverageInput(selected))
  symlinkSync(root, path("../back"))
  await assert.rejects(coverageInput(`${dirname(root)}/back/../sample`))
  assert.equal((await coverageInput(`${root}/../sample`)).root, root)
})

test("reject non-project directories, unsafe samples and redirected configuration", async (t) => {
  const { root, path, write, project, git } = fixture(t)
  write("File.lean")
  write("lakefile.lean")
  write(".lake/packages/Dep/lakefile.toml")
  write(".lake/packages/Dep/File.lean")
  write("Other.txt")
  await assert.rejects(coverageInput(root))
  git("init", "--template=", "--initial-branch=main", "-q")
  await assert.rejects(coverageInput(root))
  assert.equal((await coverageInput(path("File.lean"))).head, undefined)
  project()
  const [source] = (await coverageInput(root)).files
  symlinkSync(root, path("../alias"))
  symlinkSync(path("File.lean"), path("Alias.lean"))
  for (const name of [
    "../alias",
    "../alias/File.lean",
    "Alias.lean",
    "Other.txt",
    "lakefile.lean",
    ".lake/packages/Dep/File.lean",
  ]) {
    await assert.rejects(coverageInput(path(name)), (error: Error) => !error.message.includes(root))
  }
  for (const name of [
    "lakefile.lean",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    ".git/config",
    ".git/HEAD",
    ".git/refs/heads/main",
    ".git",
  ]) {
    if (!existsSync(path(name))) write(name)
    renameSync(path(name), path(`${name}-real`))
    symlinkSync(path(`${name}-real`), path(name))
    await assert.rejects(coverageInput(root))
    await assert.rejects(coverageInput(path("File.lean")))
    if (!name.startsWith(".git")) await assert.rejects(coverageSource(root, source))
    rmSync(path(name))
    renameSync(path(`${name}-real`), path(name))
  }
  git("config", "include.path", "./other")
  await assert.rejects(coverageInput(root))
  git("config", "--unset", "include.path")
  rmSync(path("lakefile.lean"))
  rmSync(path("lakefile.toml"))
  await assert.rejects(coverageInput(root))
})

test("restoring a source directory cannot conceal a different setup header", async (t) => {
  const { root, path, write, project } = fixture(t)
  const name = "Lib/Sub/File.lean"
  write(name, "import Alpha")
  project()
  write("Other/Sub/File.lean", "import Beta")
  const input = await coverageInput(root)
  const check = guardProject(input)
  check(path(name))
  renameSync(path("Lib"), path("Saved"))
  renameSync(path("Other"), path("Lib"))
  assert.equal(readFileSync(path(name), "utf8"), "import Beta")
  renameSync(path("Lib"), path("Other"))
  renameSync(path("Saved"), path("Lib"))
  assert.deepEqual(await coverageInput(root), input)
  assert.throws(() => check(path(name)), /inputs changed/)
})

test("a restored config or a new project owner invalidates the setup", async (t) => {
  const { root, path, write, project } = fixture(t)
  const name = "Lib/File.lean"
  write(name)
  project()
  const initial = await coverageInput(root)
  const check = guardProject(initial)
  check(path(name))
  write("replacement", readFileSync(path("lakefile.toml")))
  renameSync(path("replacement"), path("lakefile.toml"))
  assert.deepEqual(await coverageInput(root), initial)
  assert.throws(() => check(path(name)), /inputs changed/)
  const fresh = guardProject(initial)
  write("Lib/lakefile.toml")
  assert.throws(() => fresh(path(name)), /inputs changed/)
})

test("re-pinning detects config drift; source use rechecks containment, scope and exact bytes", async (t) => {
  const { root, path, write, project } = fixture(t)
  const name = "Lib/File.lean"
  write(name)
  project()
  const initial = await coverageInput(root)
  for (const config of ["lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]) {
    const previous = await coverageInput(root)
    write(config, "changed")
    const fresh = await coverageInput(root)
    assert.notEqual(fresh.config, previous.config)
    assert.deepEqual(fresh.files, initial.files)
  }
  const [file] = initial.files
  write(name, "changed")
  await assert.rejects(coverageSource(root, file), /source-changed/)
  write(name)
  write("../Outside.lean")
  await assert.rejects(coverageSource(root, { ...file, path: "../Outside.lean" }))
  write("Lib/lakefile.toml")
  await assert.rejects(coverageSource(root, file))
  assert.deepEqual((await coverageInput(root)).files, [])
  rmSync(path("Lib/lakefile.toml"))
  renameSync(path("Lib"), path("../linked"))
  symlinkSync(path("../linked"), path("Lib"))
  await assert.rejects(coverageSource(root, file))
})

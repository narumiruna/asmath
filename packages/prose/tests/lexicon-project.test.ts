import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import {
  mkdirSync,
  mkdtempSync,
  realpathSync,
  renameSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import test, { type TestContext } from "node:test"
import { deflateSync } from "node:zlib"
import { identifyPackage, verifiedArtifact } from "../src/lexicon-project.ts"

const source = "def Good (n : Nat) : Prop := 0 < n\n"
const url = "https://github.com/example/lib"

// Minimal loose Git objects: no checkout, staging area, hooks, network or Lean installation.
function repository(dir: string, origin: string) {
  const git = join(dir, ".git")
  function object(type: string, data: string | Buffer) {
    const body = Buffer.from(data)
    const bytes = Buffer.concat([Buffer.from(`${type} ${body.length}\0`), body])
    const id = createHash("sha1").update(bytes).digest("hex")
    const path = join(git, "objects", id.slice(0, 2), id.slice(2))
    mkdirSync(dirname(path), { recursive: true })
    writeFileSync(path, deflateSync(bytes))
    return id
  }
  const tree = (entry: string, id: string) =>
    object("tree", Buffer.concat([Buffer.from(`${entry}\0`), Buffer.from(id, "hex")]))
  const defs = tree("100644 Defs.lean", object("blob", source))
  const top = tree("40000 Library", defs)
  const who = "Fixture <fixture@example.invalid> 946684800 +0000"
  const rev = object("commit", `tree ${top}\nauthor ${who}\ncommitter ${who}\n\n${origin}\n`)
  mkdirSync(join(git, "refs/heads"), { recursive: true })
  writeFileSync(join(git, "config"), `[remote "origin"]\nurl = ${origin}\n`)
  writeFileSync(join(git, "HEAD"), `${rev}\n`)
  const file = join(dir, "Library/Defs.lean")
  const artifact = join(dir, ".lake/build/lib/lean/Library/Defs.olean")
  for (const path of [file, artifact]) mkdirSync(dirname(path), { recursive: true })
  writeFileSync(file, source)
  writeFileSync(artifact, "built")
  return { rev, file, artifact }
}

function fixture(t: TestContext) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "prose-project-")))
  t.after(() => rmSync(root, { recursive: true, force: true }))
  const app = repository(root, "git@github.com:example/app.git")
  writeFileSync(join(root, ".git/HEAD"), "ref: refs/heads/main\n")
  writeFileSync(join(root, ".git/packed-refs"), `${app.rev} refs/heads/main\n`)
  const dir = join(root, ".lake/packages/lib")
  const lib = repository(dir, `${url}.git/`)
  const pin = { name: "lib", type: "git", url, rev: lib.rev, inputRev: "v1.0", subDir: null }
  const lock = { name: "app", packages: [pin] }
  const manifest = join(root, "lake-manifest.json")
  writeFileSync(manifest, JSON.stringify(lock))
  return { root, dir, app, lib, pin, lock, manifest }
}

test("root and pinned dependency require their own Git provenance", (t) => {
  const { root, dir, app, lib, manifest, lock, pin } = fixture(t)
  const owner = { dir: root, source: "https://github.com/example/app", revision: app.rev }
  assert.deepEqual(identifyPackage(root, "app"), owner)
  assert.deepEqual(identifyPackage(root, "lib"), { dir, source: url, revision: lib.rev })
  assert.equal(identifyPackage(root, "other"), undefined)
  assert(verifiedArtifact(root, "Library.Defs", app.artifact))
  assert(!verifiedArtifact(root, "Library.Defs", lib.artifact))
  writeFileSync(manifest, JSON.stringify({ ...lock, packages: [{ ...pin, rev: "v1.0" }] }))
  assert.equal(identifyPackage(root, "lib"), undefined)
  assert.deepEqual(identifyPackage(root, "app"), owner)
  const sameAsRoot = { ...pin, rev: owner.revision, url: owner.source }
  writeFileSync(manifest, JSON.stringify({ ...lock, packages: [sameAsRoot] }))
  rmSync(join(dir, ".git"), { recursive: true })
  assert.equal(identifyPackage(root, "lib"), undefined)
  rmSync(manifest)
  for (const name of ["app", "lib"]) assert.equal(identifyPackage(root, name), undefined)
})

test("ambiguous, malformed or nonstandard Lake locks do not select a checkout", (t) => {
  const { root, pin, lock, manifest } = fixture(t)
  for (const changed of [
    { packages: [pin, pin] },
    { name: "lib" },
    { packagesDir: "elsewhere" },
    { lakeDir: "elsewhere" },
    ...[
      { type: "path" },
      { subDir: "nested" },
      { dir: "../lib" },
      { path: "../lib" },
      { configFile: "other/lakefile.toml" },
      { manifestFile: "../lake-manifest.json" },
      { url: `${url}-fork` },
      { rev: "a".repeat(40), inputRev: pin.rev },
    ].map((fields) => ({ packages: [{ ...pin, ...fields }] })),
  ]) {
    writeFileSync(manifest, JSON.stringify({ ...lock, ...changed }))
    assert.equal(identifyPackage(root, "lib"), undefined, JSON.stringify(changed))
  }
  for (const text of ["{", "null", `{"name":"wrong",${JSON.stringify(lock).slice(1)}`]) {
    writeFileSync(manifest, text)
    assert.equal(identifyPackage(root, "lib"), undefined)
  }
  writeFileSync(manifest, JSON.stringify({ ...lock, name: "../lib" }))
  assert.equal(identifyPackage(root, "../lib"), undefined)
})

test("an inherited, ambiguous or unsupported origin and an unresolvable HEAD fail closed", (t) => {
  const { root, dir, lock, manifest, pin } = fixture(t)
  const config = join(root, ".git/config")
  for (const value of [
    "http://github.com/example/lib",
    "https://github.com.evil/example/lib",
    "https://user@github.com/example/lib",
    `${url}?query`,
    `${url}/../other`,
    `${url}\nurl = ${url}`,
  ]) {
    writeFileSync(config, `[remote "origin"]\nurl = ${value}\n`)
    assert.equal(identifyPackage(root, "app"), undefined, value)
  }
  writeFileSync(config, `[include]\npath = ${join(dir, ".git/config")}\n`)
  assert.equal(identifyPackage(root, "app"), undefined)
  const missing = "a".repeat(40)
  writeFileSync(join(dir, ".git/HEAD"), `${missing}\n`)
  writeFileSync(manifest, JSON.stringify({ ...lock, packages: [{ ...pin, rev: missing }] }))
  assert.equal(identifyPackage(root, "lib"), undefined)
})

test("only the exact loaded artifact with the raw committed source is eligible", (t) => {
  const { dir, lib } = fixture(t)
  const { file, artifact } = lib
  const verify = () => verifiedArtifact(dir, "Library.Defs", artifact)
  writeFileSync(join(dir, ".gitattributes"), "*.lean text eol=lf\n")
  for (const suffix of [".private", ".server"]) writeFileSync(artifact + suffix, "built")
  assert(verify())
  for (const path of [
    artifact.slice(1),
    `${artifact}.server`,
    artifact.replace("/.lake", "/./.lake"),
  ])
    assert(!verifiedArtifact(dir, "Library.Defs", path))
  for (const module of ["Library/Defs", "Library..Defs", "Library.Else", "../Library.Defs"])
    assert(!verifiedArtifact(dir, module, artifact))
  writeFileSync(file, source.replace("0", "1"))
  assert(!verify())
  writeFileSync(file, source.replace("\n", "\r\n"))
  assert(!verify())
  rmSync(file)
  assert(!verify())
  writeFileSync(file, source)
  assert(verify())
  const moved = artifact.replace("Defs.olean", "Moved.olean")
  renameSync(artifact, moved)
  writeFileSync(file.replace("Defs.lean", "Moved.lean"), source)
  assert(!verify())
  assert(!verifiedArtifact(dir, "Library.Moved", moved))
})

test("symlinks cannot redirect the lock, checkout, Git metadata, source or loaded artifacts", (t) => {
  const { root, dir, manifest, app, lib } = fixture(t)
  function redirect(path: string, check: () => void) {
    renameSync(path, `${path}-real`)
    symlinkSync(`${path}-real`, path)
    check()
    rmSync(path)
    renameSync(`${path}-real`, path)
  }
  for (const path of [manifest, dir, join(dir, ".git"), join(dir, ".git/config")])
    redirect(path, () => assert.equal(identifyPackage(root, "lib"), undefined))
  for (const path of [join(root, ".git/HEAD"), join(root, ".git/packed-refs")])
    redirect(path, () => assert.equal(identifyPackage(root, "app"), undefined))
  const ref = join(root, ".git/refs/heads/main")
  writeFileSync(ref, `${app.rev}\n`)
  redirect(ref, () => assert.equal(identifyPackage(root, "app"), undefined))
  for (const path of [lib.file, dirname(lib.file), dirname(lib.artifact), lib.artifact])
    redirect(path, () => assert(!verifiedArtifact(dir, "Library.Defs", lib.artifact)))
  for (const suffix of [".server", ".private"]) {
    symlinkSync(lib.artifact, lib.artifact + suffix)
    assert(!verifiedArtifact(dir, "Library.Defs", lib.artifact))
    rmSync(lib.artifact + suffix)
  }
})

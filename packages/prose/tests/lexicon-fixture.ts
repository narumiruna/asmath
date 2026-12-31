import { execFileSync } from "node:child_process"
import { mkdir, mkdtemp, realpath, rm, writeFile } from "node:fs/promises"
import { devNull, tmpdir } from "node:os"
import { delimiter, dirname, join } from "node:path"
import type { TestContext } from "node:test"

const code = `import Bridge

def GoodCopy (n : Nat) : Prop := Alpha.Good n
#check Alpha.Good 7
#check Alpha.Good (n := 7)
theorem keepGood (n : Nat) (h : Alpha.Good n) : Alpha.Good n := h

#check Beta.Good 7
#check Bridge.Good 7

section
open Alpha
#check Good 7
theorem shadow (Good : Nat → Prop) (h : Good 7) : Good 7 := h
end

section
open Beta
#check Good 7
end

namespace Mix
def Good (n : Nat) : Prop := n = 3
#check Good 7
theorem mixed (n : Nat) (h : Good n) (g : Alpha.Good n) : Good n ∧ Alpha.Good n := ⟨h, g⟩
end Mix

#check Alpha.Above 0 (6 + 1)
#check Alpha.Above (x := 6 + 1) (lo := 0)
#check Alpha.Above 0
def answer : Nat := Alpha.Twice 21
#check Alpha.Twice 21
#check Alpha.Defaulted 7
#check Alpha.Defaulted 7 9

abbrev reversed : LE Nat := ⟨fun a b => b ≤ a⟩
#check Alpha.AtMost 1 2
#check Alpha.AtMost (inst := reversed) 1 2
`

const lib = (dir: string) => join(dir, ".lake/build/lib/lean")

// Use real, reproducible Git pins without inheriting Git directories, templates or user settings.
export function commitFixture(dir: string, files: string[], url: string) {
  const env = {
    PATH: process.env.PATH,
    GIT_ALLOW_PROTOCOL: "",
    GIT_CONFIG_GLOBAL: devNull,
    GIT_CONFIG_NOSYSTEM: "1",
    GIT_AUTHOR_NAME: "Fixture",
    GIT_AUTHOR_EMAIL: "fixture@example.invalid",
    GIT_AUTHOR_DATE: "2000-01-01T00:00:00Z",
    GIT_COMMITTER_NAME: "Fixture",
    GIT_COMMITTER_EMAIL: "fixture@example.invalid",
    GIT_COMMITTER_DATE: "2000-01-01T00:00:00Z",
  }
  const git = (...args: string[]) => execFileSync("git", args, { cwd: dir, env, encoding: "utf8" })
  git("init", "-q", "--template=", "--initial-branch=main")
  git("remote", "add", "origin", url)
  git("add", ".gitignore", "lakefile.toml", ...files)
  git("commit", "-qm", "test: create fixture")
  return git("rev-parse", "HEAD").trim()
}

/** An offline consumer with two pinned imports. Pass env to Lean, including any server process. */
export async function lexiconFixture(t: TestContext, good = "0 < n") {
  const root = await realpath(await mkdtemp(join(tmpdir(), "prose-lexicon-")))
  t.after(() => rm(root, { recursive: true, force: true }))
  const packages = join(root, ".lake/packages")
  const env = {
    ...process.env,
    LEAN_NUM_THREADS: "2",
    LEAN_PATH: [join(packages, "alpha"), join(packages, "beta"), root].map(lib).join(delimiter),
    // A nonexistent LAKE path makes Lean's file worker skip `lake setup-file`.
    LAKE: join(root, "no-lake"),
  }

  async function compile(dir: string, pkg: string, name: string, source: string) {
    const stem = name.replaceAll(".", "/")
    const file = `${stem}.lean`
    const out = join(lib(dir), `${stem}.olean`)
    const setup = join(dir, ".lake/build", `${name}.setup.json`)
    await mkdir(dirname(join(dir, file)), { recursive: true })
    await mkdir(dirname(out), { recursive: true })
    await writeFile(join(dir, file), source)
    const header = {
      name,
      package: pkg,
      isModule: false,
      importArts: {},
      dynlibs: [],
      plugins: [],
      options: {},
    }
    await writeFile(setup, JSON.stringify(header))
    execFileSync("lean", ["--setup", setup, "-o", out, file], { cwd: dir, env })
    return file
  }

  async function dependency(library: string, source: string) {
    const name = library.toLowerCase()
    const dir = join(packages, name)
    const file = await compile(dir, name, `${library}.Basic`, source)
    await writeFile(join(dir, ".gitignore"), "/.lake/\n")
    const config = `name = "${name}"\n\n[[lean_lib]]\nname = "${library}"\n`
    await writeFile(join(dir, "lakefile.toml"), config)
    const url = `https://github.com/example/${name}`
    const rev = commitFixture(dir, [file], url)
    return { dir, name, rev, url }
  }

  const alpha = await dependency(
    "Alpha",
    `namespace Alpha
def Good (n : Nat) : Prop := ${good}
def Above (lo x : Nat) : Prop := lo < x
abbrev Twice (k : Nat) : Nat := k + k
def Defaulted (x : Nat) (lo : Nat := 0) : Prop := lo < x
def AtMost {α : Type} [inst : LE α] (a b : α) : Prop := a ≤ b
end Alpha
`,
  )
  const beta = await dependency("Beta", "def Beta.Good (n : Nat) : Prop := n = 0\n")
  const manifest = {
    version: "1.3.0",
    name: "consumer",
    lakeDir: ".lake",
    packagesDir: ".lake/packages",
    fixedToolchain: false,
    packages: [alpha, beta].map(({ name, rev, url }) => ({
      type: "git",
      name,
      url,
      rev,
      inputRev: "main",
      scope: "",
      subDir: null,
      inherited: false,
      manifestFile: "lake-manifest.json",
      configFile: "lakefile.toml",
    })),
  }
  await writeFile(join(root, "lake-manifest.json"), JSON.stringify(manifest))
  const requires = manifest.packages.map(
    ({ name, url, inputRev }) =>
      `[[require]]\nname = "${name}"\ngit = "${url}"\nrev = "${inputRev}"\n`,
  )
  const config = `name = "consumer"\n\n${requires.join("\n")}\n[[lean_lib]]\nname = "Bridge"\n`
  await writeFile(join(root, "lakefile.toml"), config)
  await compile(
    root,
    "consumer",
    "Bridge",
    `import Alpha.Basic
import Beta.Basic

namespace Bridge
export Alpha (Good)
end Bridge
`,
  )
  const path = join(root, "Example.lean")
  await writeFile(path, code)
  return { root, path, code, env, alpha, beta }
}

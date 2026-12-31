import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { readFile } from "node:fs/promises"
import { devNull } from "node:os"
import { join } from "node:path"
import test from "node:test"
import { lexiconFixture } from "./lexicon-fixture.ts"

test("Lean distinguishes pinned dependencies, a re-export and local shadows offline", async (t) => {
  const { root, path, code, env, alpha, beta } = await lexiconFixture(t)
  const lock = JSON.parse(await readFile(join(root, "lake-manifest.json"), "utf8"))
  for (const [i, dep] of [alpha, beta].entries()) {
    const { type, name, url, rev, inputRev } = lock.packages[i]
    const git = (...args: string[]) =>
      execFileSync("git", args, {
        cwd: dep.dir,
        env: { PATH: process.env.PATH, GIT_CONFIG_GLOBAL: devNull, GIT_CONFIG_NOSYSTEM: "1" },
        encoding: "utf8",
      }).trim()
    assert.equal(type, "git")
    assert.equal(name, dep.name)
    assert.equal(url, `https://github.com/example/${name}`)
    assert.equal(url, git("remote", "get-url", "origin"))
    assert.equal(rev, git("rev-parse", "HEAD"))
    assert.match(rev, /^[0-9a-f]{40}$/)
    assert.notEqual(rev, inputRev)
  }
  assert.notEqual(alpha.rev, beta.rev)

  // Check the actual consumer with no imports other than Bridge. Keep the three identical
  // short-name commands in source order: open Alpha, open Beta, then namespace Mix.
  const output = execFileSync("lean", ["-Dpp.fullNames=true", "--json", path], {
    cwd: root,
    env,
    encoding: "utf8",
  })
  const lines = code.split("\n")
  const checks = output
    .trim()
    .split(/\r?\n/)
    .map((line) => {
      const { pos, severity, data } = JSON.parse(line)
      assert.equal(severity, "information", data)
      return [lines[pos.line - 1], data]
    })
  assert.deepEqual(checks, [
    ["#check Alpha.Good 7", "Alpha.Good 7 : Prop"],
    ["#check Alpha.Good (n := 7)", "Alpha.Good 7 : Prop"],
    ["#check Beta.Good 7", "Beta.Good 7 : Prop"],
    ["#check Bridge.Good 7", "Alpha.Good 7 : Prop"],
    ["#check Good 7", "Alpha.Good 7 : Prop"],
    ["#check Good 7", "Beta.Good 7 : Prop"],
    ["#check Good 7", "Mix.Good 7 : Prop"],
    ["#check Alpha.Above 0 (6 + 1)", "Alpha.Above 0 (6 + 1) : Prop"],
    ["#check Alpha.Above (x := 6 + 1) (lo := 0)", "Alpha.Above 0 (6 + 1) : Prop"],
    ["#check Alpha.Above 0", "Alpha.Above 0 : Nat → Prop"],
    ["#check Alpha.Twice 21", "Alpha.Twice 21 : Nat"],
    ["#check Alpha.Defaulted 7", "Alpha.Defaulted 7 : Prop"],
    ["#check Alpha.Defaulted 7 9", "Alpha.Defaulted 7 9 : Prop"],
    ["#check Alpha.AtMost 1 2", "Alpha.AtMost 1 2 : Prop"],
    ["#check Alpha.AtMost (inst := reversed) 1 2", "Alpha.AtMost 1 2 : Prop"],
  ])

  // The pretty-printer hides the instance override. Check its meaning and the actual imported
  // module/package IDs separately, keeping the probe imports out of the reusable consumer.
  const input = `import Lean.Compiler.ModPkgExt
import Lean.Elab.Command
${code}
example : Alpha.Good 7 = (0 < 7) := rfl
example : Beta.Good 7 = (7 = 0) := rfl
example : Mix.Good 7 = (7 = 3) := rfl
example : (P : Nat → Prop) → P 7 → P 7 := shadow
example : answer = 42 := rfl
example : Alpha.Defaulted 7 = (0 < 7) := rfl
example : Alpha.Defaulted 7 9 = (9 < 7) := rfl
example : Alpha.AtMost 1 2 = (1 ≤ 2) := rfl
example : Alpha.AtMost (inst := reversed) 1 2 = (2 ≤ 1) := rfl

open Lean in
run_meta do
  let env ← getEnv
  let origin (n : Name) : Option (Name × String) := do
    let idx ← env.getModuleIdxFor? n
    let mod ← env.header.moduleNames[idx.toNat]?
    let pkg ← env.getModulePackageByIdx? idx
    return (mod, pkg)
  guard (origin \`\`Alpha.Good == some (\`Alpha.Basic, "alpha"))
  guard (origin \`\`Beta.Good == some (\`Beta.Basic, "beta"))
  guard (origin \`\`Alpha.Twice == some (\`Alpha.Basic, "alpha"))
  guard (\`\`Bridge.Good == \`\`Alpha.Good)
  guard (env.getModuleIdxFor? \`\`Mix.Good).isNone
`
  execFileSync("lean", ["--stdin"], { cwd: root, env, input, encoding: "utf8" })
})

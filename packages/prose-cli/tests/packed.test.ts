import assert from "node:assert/strict"
import { execFileSync, spawnSync } from "node:child_process"
import { constants, existsSync } from "node:fs"
import { access, copyFile, mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import test from "node:test"
import { fileToMarkdown } from "@narumitw/prose/markdown"
import { readLexicon } from "../../prose/src/lexicon-data.ts"
import pkg from "../package.json" with { type: "json" }

test("the packed command runs outside the checkout without the private workspace", async (t) => {
  const dir = await mkdtemp(join(tmpdir(), "prose-install-"))
  t.after(() => rm(dir, { recursive: true, force: true }))
  const npm = process.env.npm_execpath
  const pack = ["pack", "--pack-destination", dir]
  execFileSync(npm ? process.execPath : "npm", npm ? [npm, ...pack] : pack, {
    cwd: resolve(import.meta.dirname, ".."),
    stdio: "pipe",
    timeout: 60_000,
  })

  const modules = join(dir, "node_modules")
  const installed = join(modules, pkg.name)
  const tarball = join(dir, `${pkg.name}-${pkg.version}.tgz`)
  await mkdir(installed, { recursive: true })
  execFileSync("tar", ["-xzf", tarball, "--strip-components=1", "-C", installed])
  const manifest = JSON.parse(await readFile(join(installed, "package.json"), "utf8"))
  assert.equal(manifest.dependencies?.["@narumitw/prose"], undefined)
  assert.equal(existsSync(join(installed, "src")), false)
  for (const file of ["LICENSE.txt", "vscode-jsonrpc-LICENSE.txt", "vscode-jsonrpc-NOTICES.txt"])
    assert(existsSync(join(installed, "dist", file)))

  const asset = join(installed, "dist", "lexicon.json")
  const index = await readFile(asset, "utf8")
  assert.equal(index, JSON.stringify(readLexicon(resolve(import.meta.dirname, "../../../lexicon"))))
  assert.doesNotMatch(index, /Alpha\.Good|Beta\.Good|example\.com/)

  const entry = join(installed, manifest.bin.prose)
  function run(args: string[], env = process.env) {
    const result = spawnSync(process.execPath, [entry, ...args], {
      cwd: dir,
      env,
      encoding: "utf8",
      timeout: 30_000,
    })
    assert.ifError(result.error)
    return result
  }

  const file = join(dir, "Example.lean")
  await writeFile(file, "example : 1 = 1 := by rfl")
  const article = run(["Example.lean"])
  assert.equal(article.status, 0, article.stderr)
  assert.equal(article.stderr, "")
  assert.equal(article.stdout, await fileToMarkdown(file))
  assert.match(article.stdout, /The two sides agree by definition/)

  await t.test("packed readings", { skip: process.platform !== "linux" }, async () => {
    await access(join(installed, "dist", "reading-worker.sh"), constants.X_OK)
    await access(join(installed, "dist", "ReadingWorker.lean"), constants.R_OK)
    const fixture = join(dir, "Prose.lean")
    await copyFile(new URL("../../prose/tests/fixtures/Prose.lean", import.meta.url), fixture)
    const stdout = execFileSync(process.execPath, [entry, "Prose.lean"], {
      cwd: dir,
      timeout: 60_000,
    })
    assert.deepEqual(stdout, Buffer.from(await fileToMarkdown(fixture)))
    const markdown = stdout.toString()
    assert.doesNotMatch(markdown, /Prose:/)
    for (const reading of [
      "$k$ is a decimal digit if and only if $k$ lies in the closed interval $[0, 9]$",
      "Suppose that $k$ is a decimal digit.",
      "$k + 1$ lies in the closed interval $[0, 9]$",
      "$x$ lies in the closed interval $[0, 9]$",
    ]) {
      assert(markdown.includes(reading), `Missing reading: ${reading}\n${markdown}`)
    }
  })

  await writeFile(join(dir, "Broken.lean"), "example : 1 = 2 := by rfl")
  const errors = [
    [run([]), 2, /Usage: prose/],
    [run(["missing.lean"]), 1, /missing\.lean/],
    [run(["Broken.lean"]), 1, /Broken\.lean:1:/],
    [run([file], { ...process.env, PATH: dir }), 1, /Lean/],
    [run(["--lean", file]), 1, /source checkout/],
  ] as const
  for (const [result, code, reason] of errors) {
    assert.equal(result.status, code, result.stderr)
    assert.equal(result.stdout, "")
    assert.match(result.stderr, reason)
  }
})

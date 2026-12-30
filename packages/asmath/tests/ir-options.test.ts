import assert from "node:assert/strict"
import childProcess from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, readFileSync } from "node:fs"
import { syncBuiltinESMExports } from "node:module"
import { resolve } from "node:path"
import test from "node:test"
import { decodeSetup, fileOptions } from "../src/file-options.ts"
import { extractFile } from "../src/ir.ts"
import type { Manifest } from "../tools/corpus.ts"
import { inventory } from "../tools/inventory.ts"
import { replay } from "../tools/replay.ts"

const setup = { name: "Demo.File", options: {}, plugins: [], dynlibs: [] }

test("Lake setup forwards only the module and typed Lean options", () => {
  const options = {
    autoImplicit: false,
    maxSynthPendingDepth: 3,
    "weak.linter.style.header": true,
    "demo.label": 'a "quoted" value',
  }
  const json = JSON.stringify({ ...setup, options, importArts: { Init: {} }, isModule: false })
  assert.deepEqual(decodeSetup(json), {
    module: "Demo.File",
    args: ["--options", JSON.stringify(options)],
  })
  const draft = JSON.stringify({ ...setup, name: "_unknown", options })
  assert.deepEqual(decodeSetup(draft), { args: ["--options", JSON.stringify(options)] })
})

test("malformed or unsafe Lake setup never falls back to default options", () => {
  for (const json of ["{", "null", "[]", "{}", "false"]) {
    assert.throws(() => decodeSetup(json), json)
  }
  for (const change of [
    { name: undefined },
    { name: 42 },
    { name: " " },
    { options: undefined },
    { options: null },
    { options: [] },
    { options: "{}" },
    { options: { "": true } },
    { options: { "meta.restrict": true } },
    { options: { "meta.restrict": "true" } },
    { options: { "weak.meta.restrict": true } },
    { plugins: undefined },
    { plugins: ["plugin.so"] },
    { dynlibs: {} },
    { dynlibs: ["lib.so"] },
  ]) {
    const json = JSON.stringify({ ...setup, ...change })
    assert.throws(() => decodeSetup(json), json)
  }
  for (const value of [null, [], {}, -1, 0.5, Number.MAX_SAFE_INTEGER + 1]) {
    const json = JSON.stringify({ ...setup, options: { depth: value } })
    assert.throws(() => decodeSetup(json), json)
  }
})

test("only a configured project requests setup, and Lake failures propagate", (t) => {
  const exec = t.mock.method(childProcess, "execFileSync", () => {
    throw Error("setup failed")
  })
  syncBuiltinESMExports()
  t.after(() => {
    exec.mock.restore()
    syncBuiltinESMExports()
  })

  const root = resolve(import.meta.dirname, "../../asmath-lean")
  assert.deepEqual(fileOptions(resolve(root, "Main.lean")), { args: [] })
  assert.deepEqual(fileOptions("Minimizers.lean", resolve(import.meta.dirname, "fixtures")), {
    args: [],
  })
  assert.equal(exec.mock.callCount(), 0)
  assert.throws(() => fileOptions("Main.lean", root), /setup failed/)
  assert.equal(exec.mock.callCount(), 1)
  const [command, args, options] = exec.mock.calls[0].arguments
  assert.equal(command, "lake")
  assert.equal(options?.cwd, root)
  assert.deepEqual(args, [
    "--no-build",
    "--no-cache",
    "setup-file",
    resolve(root, "Main.lean"),
    '{"imports":[],"isModule":false}',
  ])
})

test("a refused setup stops replay before any Lean session starts", async (t) => {
  const exec = t.mock.method(childProcess, "execFileSync", () =>
    JSON.stringify({ ...setup, plugins: ["plugin.so"] }),
  )
  const spawn = t.mock.method(childProcess, "spawn", () => {
    throw Error("unexpected server")
  })
  syncBuiltinESMExports()
  t.after(() => {
    exec.mock.restore()
    spawn.mock.restore()
    syncBuiltinESMExports()
  })
  const root = resolve(import.meta.dirname, "../../asmath-lean")
  const path = "Main.lean"
  const input = readFileSync(resolve(root, path))
  const blob = createHash("sha1").update(`blob ${input.length}\0`).update(input).digest("hex")
  const result = await replay({ root, project: root } as Manifest, { path, blob })
  assert.match(result.errors.join("\n"), /does not load Lake plugins/)
  assert.deepEqual(result.rows, [])
  assert.equal(exec.mock.callCount(), 1)
  assert.equal(spawn.mock.callCount(), 0)
})

test("the cross-version inventory never ignores requested meta restrictions", () => {
  const options = { args: ["--options", JSON.stringify({ "meta.restrict": true })] }
  const report = inventory("theorem hidden : True := trivial", "Demo/File.lean", undefined, options)
  assert.deepEqual(report.commands, [])
  assert.match(report.errors.join("\n"), /cannot enforce meta\.restrict/)
})

const project = process.cwd()
const file = resolve(project, "Mathlib/Order/MinMax.lean")
const skip = !existsSync(file) && "Run from a trusted Mathlib checkout"
const header = "import Std.Data.HashMap.Basic"
const theorem = "theorem edited (x : α) (_ : Std.HashMap Nat Nat) : x = x := rfl"
const override = `set_option autoImplicit true in\n${theorem}`

test("both frontends reject a setup for a different module", { skip }, () => {
  const actual = fileOptions(file, project)
  assert.equal(actual.module, "Mathlib.Order.MinMax")
  const wrong = { ...actual, module: "Mathlib.Order.Wrong" }
  const input = "import Init\ntheorem edited : True := True.intro"
  assert.throws(() => inventory(input, file, project, wrong), /Wrong inventory module/)
  assert.throws(() => extractFile(input, file, project, undefined, wrong), /Wrong source module/)
})

test("both Lean frontends apply Mathlib's autoImplicit setting", { skip }, () => {
  const input = `${header}\n${theorem}`
  const error = /Unknown identifier `α`/
  assert.match(inventory(input, file, project).errors.join("\n"), error)
  assert.throws(() => extractFile(input, file, project), { status: 1, stderr: error })
})

test("scoped options and edited imports use stdin under the real Mathlib module", { skip }, () => {
  const input = `${header}\n${override}`
  const checked = inventory(input, file, project)
  assert.deepEqual(checked.errors, [])
  assert.equal(checked.module, "Mathlib.Order.MinMax")
  assert.ok(checked.imports.includes("Std.Data.HashMap.Basic"))
  const result = extractFile(input, file, project)
  assert.equal(result.module, checked.module)
  assert.equal(result.rows.length, 1)
  assert.equal(result.rows[0].conclusion.name, "edited")

  const edited = `import Init\n${override}`
  const error = /Unknown identifier `Std\.HashMap`/
  assert.match(inventory(edited, file, project).errors.join("\n"), error)
  assert.throws(() => extractFile(edited, file, project), { status: 1, stderr: error })
})

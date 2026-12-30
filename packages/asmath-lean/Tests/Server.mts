import assert from "node:assert/strict"
import { execFileSync, spawn } from "node:child_process"
import { hash } from "node:crypto"
import { once } from "node:events"
import { readFileSync, realpathSync } from "node:fs"
import { homedir } from "node:os"
import { dirname, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import { CancellationTokenSource, createMessageConnection } from "vscode-jsonrpc/node.js"
import {
  decodeConclusions,
  extractFile,
  renderConclusion,
  renderProof,
} from "../../asmath/src/ir.ts"
import { cases } from "./ServerCases.mts"

// This test is not part of npm test. It loads native code into a dedicated server and its workers.
assert.deepEqual(
  process.argv.slice(2),
  ["--trusted"],
  "Run explicitly in a trusted Mathlib checkout",
)
assert.equal(process.platform, "linux")
assert.equal(process.arch, "x64")
const root = resolve(import.meta.dirname, "..")
const project = process.cwd()
const compiler = (cwd: string) => {
  assert.equal(
    readFileSync(resolve(cwd, "lean-toolchain"), "utf8").trim(),
    "leanprover/lean4:v4.38.0-rc2",
  )
  return execFileSync("elan", ["which", "lean"], { cwd, encoding: "utf8" }).trim()
}
const lean = compiler(root)
assert.equal(compiler(project), lean)
const compilerHash = execFileSync(lean, ["--githash"], { encoding: "utf8" }).trim()
assert.equal(compilerHash, "f0762daa887268d43a6198ba4c4eed7f8e3ad59b")
const plugin = resolve(root, ".lake/build/lib/libasmath_x2dlean_AsMath.so")
assert.equal(realpathSync(plugin), plugin)
const pluginHash = hash("sha256", readFileSync(plugin))
const method = "$/asmath/proof"
function document(item: ReturnType<typeof cases>[number]) {
  const file = realpathSync(`${item.module.replaceAll(".", "/")}.lean`)
  const uri = pathToFileURL(file).href
  const textDocument = { uri, version: item.version, text: item.text, languageId: "lean4" }
  return { ...item, file, textDocument, sha256: hash("sha256", item.text) }
}
const inputs = cases().map(document)
const last = inputs[inputs.length - 1]
// Switch back to the minimum example once, then measure only proof edits in that file.
const repeat = Array.from({ length: 31 }, (_, i) =>
  document({ ...inputs[i % 2], module: last.module, version: last.version + 1 + i }),
)
type Input = (typeof inputs)[number]
type Reply = {
  schema: number
  uri: string
  version: number
  module: string
  selection: Input["selection"]
  conclusion: unknown
}
type Publication = { uri: string; version: number; diagnostics: { severity?: number }[] }

function expectedCall(op: "max" | "min", left: unknown, right: unknown) {
  return { op, order: 1, operands: [left, right] }
}

async function live() {
  const start = performance.now()
  const mounts = ["--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]
  const isolation = ["--unshare-net", "--unshare-pid", "--die-with-parent", "--chdir", project]
  const args = [lean, "--server", `--plugin=${plugin}=initialize_asmath_x2dlean_AsMath_Server`]
  const child = spawn("bwrap", [...mounts, ...isolation, "--", ...args], {
    stdio: ["pipe", "pipe", "inherit"],
    env: {
      HOME: homedir(),
      LANG: "C.UTF-8",
      PATH: `${dirname(lean)}:/usr/bin:/bin`,
      LEAN_NUM_THREADS: "2",
      LEAN_SRC_PATH: project,
    },
  })
  const rpc = createMessageConnection(child.stdout, child.stdin)
  const closed = new Promise((resolve) =>
    child.once("close", (code, signal) => resolve([code, signal])),
  )
  const deadline = setTimeout(() => child.kill("SIGKILL"), 90_000)
  let current: Input | undefined
  let diagnostics: Publication["diagnostics"] | undefined
  rpc.onNotification("textDocument/publishDiagnostics", (p: Publication) => {
    if (p.uri === current?.textDocument.uri && p.version === current.version)
      diagnostics = p.diagnostics
  })
  rpc.onClose(() => rpc.dispose())
  rpc.listen()

  let proofRequests = 0
  function request({ textDocument, name, selection }: Input, cancel?: CancellationTokenSource) {
    proofRequests++
    const params = { textDocument, name, selection }
    return cancel
      ? rpc.sendRequest<Reply>(method, params, cancel.token)
      : rpc.sendRequest<Reply>(method, params)
  }

  async function receive(doc: Input, pending: Promise<Reply>) {
    let reply: Reply
    try {
      reply = await pending
    } catch (error) {
      if (current !== doc) return
      throw error
    }
    if (current !== doc) return
    assert.equal(reply.schema, 1)
    assert.equal(reply.uri, doc.textDocument.uri)
    assert.equal(reply.version, doc.version)
    assert.equal(reply.module, doc.module)
    assert.deepEqual(reply.selection, doc.selection)
    const [conclusion] = decodeConclusions(JSON.stringify([reply.conclusion]))
    assert.equal(conclusion.name, doc.name)
    return { selection: reply.selection, conclusion }
  }

  const snapshots = []
  const warm = []
  const reference = new Map<string, object>()
  try {
    await once(child, "spawn")
    await rpc.sendRequest("initialize", {
      processId: null,
      rootUri: pathToFileURL(project).href,
      capabilities: {},
    })
    await rpc.sendNotification("initialized", {})
    const startupMs = performance.now() - start
    for (const doc of [...inputs, ...repeat]) {
      const previous = current
      const { textDocument, version, text, name, expect, module, sha256 } = doc
      const { uri } = textDocument
      const sameFile = previous?.textDocument.uri === uri
      // Hold a real success and a real rejection until the edit or same-version file switch.
      const late = []
      if (previous && (doc === inputs[1] || !sameFile)) {
        const [ok, bad] = await Promise.allSettled([
          request(previous),
          request({ ...previous, name: "Wrong" }),
        ])
        assert(ok.status === "fulfilled" && bad.status === "rejected")
        assert.equal(bad.reason.code, -32602)
        late.push(
          receive(previous, Promise.resolve(ok.value)),
          receive(previous, Promise.reject(bad.reason)),
        )
      }
      const before = performance.now()
      current = doc
      diagnostics = undefined
      if (sameFile) {
        await rpc.sendNotification("textDocument/didChange", {
          textDocument: { uri, version },
          contentChanges: [{ text }],
        })
      } else {
        if (previous)
          await rpc.sendNotification("textDocument/didClose", {
            textDocument: { uri: previous.textDocument.uri },
          })
        await rpc.sendNotification("textDocument/didOpen", {
          textDocument,
          dependencyBuildMode: "never",
        })
      }
      if (doc === inputs[0]) {
        // Exercise cancellation and a short request deadline while the first imports are pending.
        for (const ms of [0, 10]) {
          const token = new CancellationTokenSource()
          const pending = receive(doc, request(doc, token))
          let timer: NodeJS.Timeout | undefined
          try {
            if (ms) {
              const timeout = new Promise<never>((_, reject) => {
                timer = setTimeout(() => reject(new Error("Proof timeout")), ms)
              })
              await assert.rejects(Promise.race([pending, timeout]), { message: "Proof timeout" })
            }
            token.cancel()
            await assert.rejects(pending, { code: -32800 })
          } finally {
            clearTimeout(timer)
            token.dispose()
          }
        }
      }
      await rpc.sendRequest("textDocument/waitForDiagnostics", { uri, version })
      const checked = performance.now()
      assert(diagnostics, "Missing diagnostics for the requested version")
      assert.equal(
        (diagnostics as Publication["diagnostics"]).some((d) => d.severity === 1),
        expect === "invalid",
      )
      for (const pending of late) assert.equal(await pending, undefined)
      if (doc === inputs[1]) {
        for (const patch of [{ version: version - 1 }, { text: inputs[0].text }]) {
          await assert.rejects(request({ ...doc, textDocument: { ...textDocument, ...patch } }), {
            code: -32801,
          })
        }
        await assert.rejects(
          request({ ...doc, selection: { ...doc.selection, start: { line: 0, character: 0 } } }),
          { code: -32602 },
        )
        await assert.rejects(request({ ...doc, name: "Wrong" }), { code: -32602 })
      }
      if (name === "Choose.dualChoice" && expect === "checkedSplit") {
        await assert.rejects(request({ ...doc, name: `${name}._proof_1_1` }), {
          code: -32602,
          message: "Wrong theorem",
        })
      }
      const query = performance.now()
      const pending = receive(doc, request(doc))
      const info = { module, version, sha256, name, checkMs: checked - before, stale: late.length }
      if (expect === "invalid" || expect === "incomplete") {
        const message = expect === "invalid" ? "Document has errors" : "Incomplete theorem"
        await assert.rejects(pending, { code: -32602, message })
        snapshots.push({ ...info, rejected: message, proofMs: performance.now() - query })
        continue
      }
      const row = await pending
      assert(row)
      const c = row.conclusion
      assert.equal(("proof" in c && c.proof?.rule) || c.kind, expect)
      const statement = renderConclusion(c) ?? null
      const proof = renderProof(c) ?? null
      if (name.startsWith("Tolerance.")) {
        assert.equal(c.kind, "errorBound")
        assert.equal(c.binders.length, name === "Tolerance.divide" ? 8 : 11)
        assert(statement)
        assert.equal(proof !== null, expect !== c.kind)
      }
      if (doc.expectedOp) {
        if (typeof doc.expectedOp === "object") {
          assert.equal(c.kind, "extremumComparison")
          assert.deepEqual(c.args, [expectedCall("min", 2, 3), expectedCall("max", 2, 3)])
          assert.equal(c.proof?.via ?? null, doc.expectedOp.comparisonVia)
        } else if (doc.expectedMap) {
          assert.equal(c.kind, "extremumMap")
          const onSet = doc.expectedMap === "monotoneOn"
          const opposite = doc.expectedOp === "max" ? "min" : "max"
          assert.equal(c.binders.length, onSet ? 11 : 8)
          assert.equal(c.binders[onSet ? 8 : 7]?.kind, onSet ? "monotone" : doc.expectedMap)
          assert.equal(c.args[0].arg.op, doc.expectedOp)
          assert.equal(c.args[1].op, doc.expectedMap === "antitone" ? opposite : doc.expectedOp)
        } else if (c.kind === "extremumCases") {
          assert.deepEqual(c.args[0], expectedCall(doc.expectedOp, 2, 3))
        } else if (c.kind === "extremumRearrangement") {
          const op = doc.expectedOp
          assert.deepEqual(c.args, [
            expectedCall(op, expectedCall(op, 2, 3), 4),
            expectedCall(op, expectedCall(op, 2, 4), 3),
          ])
        } else if (c.kind === "extremumDistribution") {
          const outer = doc.expectedOp
          const inner = outer === "max" ? "min" : "max"
          assert.deepEqual(c.args, [
            expectedCall(outer, 2, expectedCall(inner, 3, 4)),
            expectedCall(inner, expectedCall(outer, 2, 3), expectedCall(outer, 2, 4)),
          ])
        } else if (c.kind === "orderIdempotence") assert.equal(c.args[0].op, doc.expectedOp)
        else if (c.kind === "orderBound") assert.equal(c.binders[5].op, doc.expectedOp)
        else if (c.kind === "extremumMonotonicity") {
          for (const term of c.args) assert.equal(term.op, doc.expectedOp)
        } else {
          assert.equal(c.kind, "extremumBound")
          const term = c.args.find((arg) => typeof arg === "object")
          assert.equal(term?.op, doc.expectedOp)
        }
        assert(statement)
        assert.equal(proof !== null, expect !== c.kind)
      }
      const done = performance.now()
      const proofMs = done - query
      const result = { row, statement, proof }
      if (snapshots.length < inputs.length) {
        snapshots.push({ ...info, ...result, proofMs })
        if (doc === inputs[0] || doc === inputs[1]) reference.set(sha256, result)
      } else {
        assert.deepEqual(result, reference.get(sha256))
        if (doc !== repeat[0])
          warm.push({
            version,
            sha256,
            rule: expect,
            checkMs: info.checkMs,
            proofMs,
            totalMs: done - before,
          })
      }
    }
    await rpc.sendRequest("shutdown")
    await rpc.sendNotification("exit")
    assert.deepEqual(await closed, [0, null])
    assert.equal(warm.length, 30)
    return { startupMs, proofRequests, snapshots, warm }
  } finally {
    clearTimeout(deadline)
    rpc.dispose()
    if (child.exitCode === null) child.kill("SIGKILL")
    await closed
  }
}

const report = await live()
// Never start an offline frontend from the edit loop. Each comparison uses exactly the same input.
for (const [i, doc] of inputs.entries()) {
  const result = report.snapshots[i]
  const extract = () => extractFile(doc.text, doc.file, project, doc.module)
  if (doc.expect === "invalid") {
    assert.throws(extract, { status: 1 })
    continue
  }
  const offline = extract()
  assert.equal(offline.request, doc.sha256)
  const matches = offline.rows.filter((row) => row.conclusion.name === doc.name)
  assert.equal(matches.length, 1)
  const [match] = matches
  if (doc.name === "Choose.dualChoice" && doc.expect === "checkedSplit") {
    const helper = offline.rows.find((r) => r.conclusion.name === `${doc.name}._proof_1_1`)
    assert.deepEqual(helper?.selection, doc.selection)
  }
  assert.deepEqual(match.selection, doc.selection)
  assert.equal(match.incomplete, doc.expect === "incomplete")
  if (doc.expect === "incomplete") {
    assert.equal(renderProof(match.conclusion), undefined)
    continue
  }
  assert("row" in result)
  assert.deepEqual({ ...result.row, incomplete: false }, match)
  assert.equal(result.statement, renderConclusion(match.conclusion) ?? null)
  assert.equal(result.proof, renderProof(match.conclusion) ?? null)
}
console.log(JSON.stringify({ compilerHash, pluginHash, ...report }))

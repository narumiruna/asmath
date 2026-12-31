import assert from "node:assert/strict"
import { mkdir, mkdtemp, rm, symlink, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join } from "node:path"
import test, { type TestContext } from "node:test"
import type { ExtensionAPI, ExtensionCommandContext } from "@earendil-works/pi-coding-agent"
import { LeanClient } from "../../prose/src/lean.ts"
import {
  assertPrimeReadings,
  hasLexiconProject,
  primeExample,
} from "../../prose/tests/lexicon-external.ts"
import extension from "../src/index.ts"

async function setup(t: TestContext, input = "") {
  const cwd = await mkdtemp(join(tmpdir(), "prose-preview-"))
  t.after(() => rm(cwd, { recursive: true, force: true }))
  const file = join(cwd, "Test.lean")
  if (input) await writeFile(file, input)
  return { cwd, file, ...(await openPreview(t, cwd, input ? "Test.lean" : "")) }
}

// No model, tools, authentication or network access beyond the loopback server.
async function openPreview(t: TestContext, cwd: string, selection = "") {
  const handlers = new Map()
  let command: (args: string, ctx: ExtensionCommandContext) => Promise<void>
  let url = ""
  let status: string | undefined
  extension({
    on(name, handler) {
      handlers.set(name, handler)
    },
    registerCommand(name, options) {
      assert.equal(name, "prose")
      assert.match(options.description ?? "", /Preview Lean locally/)
      command = options.handler
    },
  } as ExtensionAPI)
  t.after(() => handlers.get("session_shutdown")())
  const ctx = {
    cwd,
    ui: {
      notify(message: string) {
        assert.doesNotMatch(message, /\p{Script=Han}/u)
        url = message.split("\n").at(-1)!
      },
      setStatus(key: string, value?: string) {
        assert.equal(key, "prose")
        status = value
      },
    },
    sessionManager: { getBranch: () => [] },
  } as unknown as ExtensionCommandContext
  await command!(selection, ctx)
  assert.match(url, /^http:\/\/127\.0\.0\.1:\d+\/[a-f0-9]+\/$/)
  const events = await fetch(url + "events", { signal: AbortSignal.timeout(30_000) })
  const reader = events.body!.pipeThrough(new TextDecoderStream()).getReader()
  let buffer = ""
  async function waitFor(status: string) {
    while (true) {
      while (!buffer.includes("\n\n")) {
        const { done, value } = await reader.read()
        assert.ok(!done)
        buffer += value
      }
      const boundary = buffer.indexOf("\n\n")
      const data = JSON.parse(buffer.slice(6, boundary))
      buffer = buffer.slice(boundary + 2)
      if (data.status === "unavailable" && status !== data.status) throw Error(data.error)
      if (data.status === status) return data
    }
  }
  const emit = (text: string) =>
    handlers.get("message_update")({
      message: {
        role: "assistant",
        content: [
          { type: "text", text },
          { type: "thinking", thinking: "```lean\nprivate" },
        ],
      },
    })
  const select = (path?: string) =>
    fetch(url + (path === undefined ? "follow" : "open/" + encodeURIComponent(path)), {
      method: "POST",
      headers: { Origin: new URL(url).origin },
    })
  const edit = (path: string) =>
    handlers.get("tool_result")({ toolName: "edit", input: { path } }, ctx)
  return {
    url,
    waitFor,
    emit,
    edit,
    select,
    status: () => status,
    run: (arg: string) => command(arg, ctx),
  }
}

test("chat stays display-only and stale URLs cannot return later code", async (t) => {
  const { url, waitFor, emit, run } = await setup(t)
  const html = await (await fetch(url)).text()
  assert.match(html, /katex.min.js/)
  assert.match(html, /<html lang="en">/)
  assert.match(html, /property="og:title" content="Prose"/)
  assert.doesNotMatch(html, /\p{Script=Han}/u)
  assert.deepEqual(
    [...html.matchAll(/data-mode="(\w+)"/g)].map((m) => m[1]),
    ["paper", "proof"],
  )
  assert.match(html, /data-mode="paper" aria-pressed="true"/)
  assert.match(html, /data-follow-label/)
  assert.match(html, /<section id="cards" aria-label="Paper">/)
  assert.match(html, /<select id="declaration"[^>]* hidden>/)
  assert.equal((await fetch(url + "cards.js")).status, 200)
  assert.equal((await fetch(url + "files.js")).status, 200)
  assert.equal((await fetch(new URL("/events", url))).status, 404)
  assert.equal((await fetch(url + "index.ts")).status, 404)
  assert.equal((await fetch(url, { method: "POST" })).status, 404)
  emit("```lean\nexample : 1 = 1 := by")
  const partial = await waitFor("preview")
  assert.equal(partial.followLabel, "Follow Pi")
  assert.match(partial.checkHint, /\/prose check in Pi/)
  const first = await (await fetch(`${url}entry/${partial.version}/0`)).json()
  assert.equal(first.display, "1 = 1")
  assert.equal(first.steps.length, 0)
  emit("```lean\nexample : 1 = 1 := by rfl\n```")
  const complete = await waitFor("preview")
  assert.equal((await fetch(`${url}entry/${partial.version}/0`)).status, 409)
  assert.equal((await fetch(`${url}entry/${complete.version}/0/0`)).status, 409)
  assert.equal((await fetch(`${url}entry/${complete.version}/0/paper`)).status, 409)
  await run("check")
  const checked = await waitFor("checked")
  const goals = await (await fetch(`${url}entry/${checked.version}/0/0`)).json()
  assert.equal(goals.before[0].display, "1 = 1")
  assert.deepEqual(goals.after, [])
  const article = await (await fetch(`${url}entry/${checked.version}/0/paper`)).json()
  assert.match(JSON.stringify(article.blocks), /agree by definition/)
  assert.doesNotMatch(JSON.stringify(article), /rfl/)
  await run("stop")
  await assert.rejects(fetch(url))
})

test("Lexicon: Pi only reads an imported predicate after /prose check", {
  skip: !hasLexiconProject,
}, async (t) => {
  const check = t.mock.method(LeanClient.prototype, "check")
  const { url, waitFor, emit, run } = await openPreview(t, process.cwd())
  async function snippet(value: number) {
    const source = primeExample.replaceAll("7", String(value))
    emit(`\`\`\`lean\n${source}\n\`\`\``)
    const preview = await waitFor("preview")
    assert.equal(preview.watching, false)
    const base = `${url}entry/${preview.version}`
    const item = await (await fetch(`${base}/1`)).json()
    assert.equal(item.code, `#check Nat.Prime ${value}`)
    assert.doesNotMatch(JSON.stringify(item), /is prime/)
    assert.equal((await fetch(`${base}/3/paper`)).status, 409)
  }

  await snippet(7)
  assert.equal(check.mock.callCount(), 0)
  await run("check")
  const checked = await waitFor("checked")
  assert.deepEqual(
    checked.diagnostics.filter((d: { severity: number }) => d.severity === 1),
    [],
  )
  assert.equal(check.mock.callCount(), 1)
  assert.deepEqual(check.mock.calls[0].arguments.slice(0, 2), [
    join(process.cwd(), "Prose.lean"),
    primeExample,
  ])
  const base = `${url}entry/${checked.version}`
  const entries = await Promise.all(
    checked.labels.map(async (_: string, i: number) => {
      const response = await fetch(`${base}/${i}`)
      assert.ok(response.ok)
      return response.json()
    }),
  )
  assertPrimeReadings(entries)

  await snippet(11)
  assert.equal(check.mock.callCount(), 1)
  assert.equal((await fetch(`${base}/1`)).status, 409)
  assert.equal((await fetch(`${base}/3/paper`)).status, 409)
})

test("Files lists only project Lean sources and rejects invalid selections without changing the preview", async (t) => {
  const { cwd, file, url, waitFor, select, status } = await setup(t)
  const idle = await waitFor("idle")
  assert.equal(idle.watching, false)
  assert.deepEqual(await (await fetch(url + "files")).json(), [])
  const code = "example : True := by trivial"
  await writeFile(file, code)
  await writeFile(join(cwd, "README.md"), code)
  for (const dir of ["A #1", ".lake", ".git", "node_modules", "Empty"]) {
    await mkdir(join(cwd, dir))
    if (dir !== "Empty") await writeFile(join(cwd, dir, "Test.lean"), code)
  }
  await symlink(file, join(cwd, "Alias.lean"))
  await symlink(join(cwd, "A #1"), join(cwd, "Link"), "dir")
  const outside = await mkdtemp(join(tmpdir(), "prose-outside-"))
  t.after(() => rm(outside, { recursive: true, force: true }))
  await writeFile(join(outside, "Secret.lean"), code)
  await symlink(outside, join(cwd, "Outside"), "dir")
  assert.deepEqual(await (await fetch(url + "files")).json(), [
    { name: "A #1", children: [{ name: "Test.lean" }] },
    { name: "Test.lean" },
  ])
  assert.equal((await fetch(url + "open/Test.lean")).status, 404)
  assert.equal((await fetch(url + "open/Test.lean", { method: "POST" })).status, 403)
  assert.equal(
    (await fetch(url + "follow", { method: "POST", headers: { Origin: "https://example.org" } }))
      .status,
    403,
  )
  assert.equal((await select("A #1/Test.lean")).status, 204)
  const selected = await waitFor("checking")
  assert.ok(selected.watching)
  assert.equal(selected.name, "A #1/Test.lean")
  for (const path of [
    file,
    "../Test.lean",
    "README.md",
    ".lake/Test.lean",
    "node_modules/Test.lean",
    "Alias.lean",
    "Link/Test.lean",
    "Outside/Secret.lean",
    "Missing.lean",
  ]) {
    assert.equal((await select(path)).status, 400, path)
  }
  assert.equal(status(), "π · A #1/Test.lean")
  assert.equal((await fetch(`${url}entry/${selected.version}/0`)).status, 200)
  assert.equal((await select()).status, 204)
  assert.equal((await waitFor("idle")).watching, false)
})

test("browser and slash command share one watcher and Follow Pi resumes the latest unchecked source", async (t) => {
  const { cwd, file, url, waitFor, select, emit, edit, status, run } = await setup(t)
  const other = join(cwd, "Nested", "Test.lean")
  await mkdir(join(cwd, "Nested"))
  await writeFile(file, "theorem first : True := by trivial")
  await writeFile(other, "theorem second : 2 = 2 := by rfl")
  await run("@Test.lean")
  const first = await waitFor("checked")
  assert.ok(first.watching)
  assert.deepEqual(first.labels, ["first"])
  assert.equal((await select("Nested/Test.lean")).status, 204)
  const second = await waitFor("checked")
  assert.ok(second.watching)
  assert.deepEqual(second.labels, ["second"])
  assert.equal(status(), "π · Nested/Test.lean")
  assert.equal((await fetch(`${url}entry/${first.version}/0`)).status, 409)
  emit("```lean\ntheorem chat : True := by trivial\n```")
  await writeFile(file, "theorem stale : True := by trivial")
  await writeFile(other, "theorem saved : 3 = 3 := by rfl")
  assert.deepEqual((await waitFor("checked")).labels, ["saved"])
  await select()
  const chat = await waitFor("preview")
  assert.equal(chat.watching, false)
  assert.deepEqual(chat.labels, ["chat"])
  assert.equal(status(), "π · Follow Pi")
  assert.equal((await fetch(`${url}entry/${chat.version}/0/paper`)).status, 409)

  edit("Nested/Test.lean")
  const edited = await waitFor("preview")
  assert.equal(edited.name, "Nested/Test.lean")
  assert.equal(edited.watching, false)
  await select(edited.name)
  assert.ok((await waitFor("checked")).watching)
  await run("")
  const resumed = await waitFor("preview")
  assert.equal(resumed.watching, false)
  assert.deepEqual(resumed.labels, ["saved"])
  await writeFile(other, "theorem ignored : True := by trivial")
  emit("```lean4\ntheorem streaming : 4 = 4 := by rfl")
  const streaming = await waitFor("preview")
  assert.deepEqual(streaming.labels, ["streaming"])
  await run("check")
  const checked = await waitFor("checked")
  assert.equal(checked.watching, false)
  assert.deepEqual(checked.labels, ["streaming"])
  await run("stop")
  assert.equal(status(), undefined)
})

test("a watched file can be removed and restored without following a replacement symlink", async (t) => {
  const { cwd, file, select, waitFor } = await setup(t)
  await writeFile(file, "theorem original : True := by trivial")
  await select("Test.lean")
  await waitFor("checked")
  const replacement = join(cwd, "Replacement.lean")
  await writeFile(replacement, "theorem replacement : True := by trivial")
  await rm(file)
  await symlink(replacement, file)
  const unavailable = await waitFor("unavailable")
  assert.deepEqual(unavailable.labels, [])
  assert.match(unavailable.error, /Could not read/)
  await rm(file)
  await writeFile(file, "theorem restored : True := by trivial")
  assert.deepEqual((await waitFor("checked")).labels, ["restored"])
})

test("one file supplies every card and keeps incomplete proofs and goals local to their declaration", async (t) => {
  const { url, waitFor } = await setup(
    t,
    `def twice (n : Nat) := n + n
theorem identity (P : Prop) : P → P := by
  intro h
  exact h
example : True := by sorry
example : 3 = 3 := by rfl`,
  )
  const { version, labels } = await waitFor("checked")
  assert.deepEqual(labels, ["twice", "identity", "example · L5", "example · L6"])
  const entry = async (index: number, suffix = "") => {
    const response = await fetch(`${url}entry/${version}/${index}${suffix}`)
    assert.ok(response.ok)
    return response.json()
  }
  const items = await Promise.all(labels.map((_: string, index: number) => entry(index)))
  assert.deepEqual(
    items.map((d) => d.kind),
    ["def", "theorem", "example", "example"],
  )
  assert.deepEqual(
    items.map((d) => d.position.line),
    [0, 1, 4, 5],
  )
  const [last, incomplete, first, goals] = await Promise.all([
    entry(3, "/paper"),
    entry(2, "/paper"),
    entry(1, "/paper"),
    entry(1, "/1"),
  ])
  assert.match(JSON.stringify(last.blocks), /agree by definition/)
  assert.deepEqual(incomplete.blocks, [])
  assert.match(incomplete.reason, /incomplete/)
  assert.ok(first.blocks.length)
  assert.equal(goals.before[0].target, "P")
  assert.deepEqual(goals.after, [])
})

test("file changes refresh Lean diagnostics, elaborated binders and per-step goals", async (t) => {
  const { url, file, waitFor } = await setup(
    t,
    `theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  constructor
  · exact h.2
  · exact h.1`,
  )
  const first = await waitFor("checked")
  assert.deepEqual(first.diagnostics, [])
  const route = `${url}entry/${first.version}/0`
  const declaration = await (await fetch(route)).json()
  assert.match(declaration.hover, /swap.*Q ∧ P/)
  const goals = await (await fetch(route + "/0")).json()
  assert.equal(goals.before.length, 1)
  assert.deepEqual(
    goals.after.map((g: { target: string }) => g.target),
    ["Q", "P"],
  )
  const article = await (await fetch(route + "/paper")).json()
  assert.match(JSON.stringify(article.blocks), /two claims separately.*we obtain.*we obtain/)
  assert.doesNotMatch(JSON.stringify(article), /missing|constructor|exact/)

  async function change(source: string) {
    await writeFile(file, source)
    const state = await waitFor("checked")
    const article = await (await fetch(`${url}entry/${state.version}/0/paper`)).json()
    return { ...article, diagnostics: state.diagnostics }
  }
  const broken = await change("example (n : Nat) : n = 0 := by rfl")
  assert.equal(broken.diagnostics[0].severity, 1)
  assert.deepEqual(broken.blocks, [])
  assert.match(broken.reason, /Lean errors/)
  assert.equal((await fetch(route)).status, 409)
  assert.equal((await fetch(route + "/paper")).status, 409)
  const unfinished = await change("example : True := by sorry")
  assert.deepEqual(unfinished.blocks, [])
  assert.match(unfinished.reason, /incomplete/)
  const fixed = await change("example : True := by trivial")
  assert.deepEqual(fixed.diagnostics, [])
  assert.match(JSON.stringify(fixed.blocks), /follows immediately/)
})

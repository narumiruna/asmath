import assert from "node:assert/strict"
import { EventEmitter, once } from "node:events"
import { mkdir, mkdtemp, readFile, rm, symlink, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import test, { type TestContext } from "node:test"
import type * as vscode from "vscode"
import {
  assertPrimeReadings,
  hasLexiconProject,
  primeExample,
} from "../../prose/tests/lexicon-external.ts"
import { createPreviewPanel } from "../src/previewPanel.ts"
import type { Message, Snapshot } from "../src/protocol.ts"
import { preview as createView } from "./queueDom.ts"

function uri(path: string) {
  return {
    path,
    fsPath: path,
    scheme: "file",
    with: (v: { path: string }) => uri(v.path),
    toString: () => path,
  }
}

class TextTab {
  uri: ReturnType<typeof uri>
  constructor(resource: ReturnType<typeof uri>) {
    this.uri = resource
  }
}

async function setup(t: TestContext) {
  const root = await mkdtemp(join(tmpdir(), "prose-panel-"))
  t.after(() => rm(root, { recursive: true, force: true }))
  const events = new EventEmitter()
  const listen = (name: string) => (callback: () => void) => {
    events.on(name, callback)
    return { dispose: () => events.off(name, callback) }
  }
  async function editor(file: string, text: string) {
    const path = join(root, file)
    await mkdir(dirname(path), { recursive: true })
    await writeFile(path, "-- saved version")
    const document = { uri: uri(path), version: 1, getText: () => text }
    return { document, viewColumn: 1, selection: { active: { line: 0 } } }
  }
  const first = await editor("A.lean", "def E (x : Nat) := (x - 3) ^ 2")
  const messages: Message[] = []
  const jumps: unknown[] = []
  const webview = {
    html: "",
    asWebviewUri: (value: unknown) => value,
    cspSource: "vscode-webview:",
    onDidReceiveMessage: listen("receive"),
    postMessage(message: Message) {
      messages.push(message)
      events.emit(message.type, message)
    },
  }
  let panels = 0
  const layout = { column: 2, reveals: [] as [number, boolean][] }
  const window = {
    activeTextEditor: first,
    tabGroups: {
      all: [{ tabs: [{ input: new TextTab(first.document.uri) }] }],
      onDidChangeTabs: listen("tabs"),
    },
    visibleTextEditors: [],
    onDidChangeActiveTextEditor: listen("active"),
    onDidChangeTextEditorSelection: listen("cursor"),
    showInformationMessage() {},
    showTextDocument(doc: unknown, options: unknown) {
      jumps.push({ doc, options })
    },
    createWebviewPanel(
      _id: string,
      _title: string,
      display: unknown,
      options: { localResourceRoots: { path: string }[] },
    ) {
      panels++
      assert.deepEqual(display, { viewColumn: -2, preserveFocus: true })
      assert.deepEqual(
        options.localResourceRoots.map((r) => r.path),
        [join(root, "dist/webview")],
      )
      return {
        webview,
        onDidDispose: listen("dispose"),
        get viewColumn() {
          return layout.column
        },
        reveal(column: number, preserveFocus: boolean) {
          layout.reveals.push([column, preserveFocus])
        },
        dispose() {
          events.emit("dispose")
        },
      }
    },
  }
  const workspace = {
    isTrusted: true,
    getWorkspaceFolder: ({ fsPath }: { fsPath: string }) =>
      fsPath.startsWith(root) ? { uri: uri(dirname(fsPath)) } : undefined,
    onDidChangeTextDocument: listen("edit"),
    onDidCloseTextDocument: listen("close"),
    onDidChangeWorkspaceFolders: listen("folders"),
  }
  const api = {
    window,
    workspace,
    ViewColumn: { Beside: -2 },
    TabInputText: TextTab,
    TabInputTextDiff: class {},
    Uri: {
      joinPath: (base: { path: string }, ...parts: string[]) => uri(join(base.path, ...parts)),
    },
    Position: class {
      constructor(line: number, character: number) {
        Object.assign(this, { line, character })
      }
    },
    Range: class {
      constructor(start: unknown, end: unknown) {
        Object.assign(this, { start, end })
      }
    },
  } as unknown as typeof vscode
  const preview = createPreviewPanel(api, uri(root) as unknown as vscode.Uri)
  t.after(preview.dispose)
  async function state(status: Snapshot["status"]) {
    const signal = AbortSignal.timeout(15_000)
    while (true) {
      const [message] = await once(events, "state", { signal })
      if (message.status === status) return message as Snapshot
    }
  }
  return {
    root,
    first,
    editor,
    events,
    messages,
    jumps,
    workspace,
    webview,
    layout,
    tabs: window.tabGroups.all[0].tabs,
    state,
    preview,
    panels: () => panels,
  }
}

test("one panel follows the latest unsaved text and ignores late replies and jumps", async (t) => {
  const { first, editor, events, messages, jumps, webview, state, preview, panels } = await setup(t)
  const second = await editor("B.lean", "theorem b : 1 = 1 := by rfl")
  const third = await editor("other/B.lean", "theorem c : True := by trivial")
  preview.open()
  preview.open()
  assert.equal(panels(), 1)
  assert.match(webview.html, /default-src 'none'; script-src 'nonce-/)
  assert.doesNotMatch(webview.html, /localhost|https?:|EventSource/)
  const a = await state("checking")
  assert.deepEqual(a.labels, ["E"])
  const query = { revision: a.revision, index: 0 }
  events.emit("receive", { ...query, type: "entry" })
  const [reply] = await once(events, "entry")
  assert.match(reply.entry.display, /x - 3/)
  events.emit("receive", { ...query, type: "entry" })
  for (const n of [4, 5]) {
    first.document.getText = () => `def result${n} := ${n}`
    events.emit("edit", { document: first.document, contentChanges: [{}] })
  }
  const edit = await state("checking")
  assert.deepEqual(edit.labels, ["result5"])
  assert.deepEqual(edit.numbers, [1])
  assert.equal(edit.changedIndex, 0)
  assert.equal(messages.filter((m) => m.type === "entry").length, 1)
  events.emit("active", second)
  const b = await state("checking")
  assert.deepEqual(b.labels, ["b"])
  assert.equal(first.document.version, second.document.version)
  events.emit("active", third)
  const c = await state("checked")
  assert.deepEqual(c.labels, ["c"])
  assert.deepEqual(c.diagnostics, [])
  assert.ok(c.revision > b.revision)
  events.emit("active", undefined)
  events.emit("active", await editor("Note.md", "# note"))
  events.emit("receive", { type: "ready" })
  assert.deepEqual(messages.at(-1), c)
  const reveal = { type: "reveal", revision: c.revision, index: 0 }
  const size = messages.length
  for (const message of [
    null,
    {},
    { ...reveal, revision: b.revision },
    { ...reveal, path: "A.lean" },
    { ...reveal, index: -1 },
    { ...reveal, step: 1 },
    { ...reveal, type: "entry", index: 0.5 },
    { ...reveal, type: "command" },
    { ...reveal, type: "goals", step: -1 },
  ])
    events.emit("receive", message)
  assert.equal(jumps.length, 0)
  assert.equal(messages.length, size)
  events.emit("receive", { ...reveal, step: 0 })
  assert.equal(jumps.length, 1)
  assert.match(JSON.stringify(jumps), /"line":0,"character":23/)
  events.emit("receive", { ...reveal, type: "paper" })
  const [paper] = await once(events, "paper")
  assert.match(JSON.stringify(paper.paper), /follows immediately/)
  events.emit("receive", { ...reveal, type: "goals", step: 0 })
  const [step] = await once(events, "goals")
  assert.deepEqual(step.goals.after, [])
  events.emit("close", third.document)
  assert.equal(messages.at(-1)?.type, "state")
  assert.deepEqual((messages.at(-1) as Snapshot).labels, [])
  events.emit("active", first)
  preview.dispose()
  assert.deepEqual(events.eventNames(), [])
  preview.open()
  assert.equal(panels(), 2)
  assert.deepEqual((await state("checking")).labels, ["result5"])
})

test("reopening the preview restores a split after joining editor groups", async (t) => {
  const { first, layout, panels, preview } = await setup(t)
  preview.open()
  preview.open()
  layout.column = first.viewColumn
  preview.open()
  assert.equal(panels(), 1)
  assert.deepEqual(layout.reveals, [
    [2, true],
    [-2, true],
  ])
})

test("edits and switches invalidate proofs before the first filesystem await", async (t) => {
  const { editor, first, events, preview, state, messages } = await setup(t)
  const second = await editor("other/B.lean", "example : True := by trivial")
  first.document.getText = () => "example : 1 = 1 := by rfl"
  preview.open()
  const checked = await state("checked")
  events.emit("edit", { document: first.document, contentChanges: [{}] })
  const edit = messages.at(-1)
  assert.equal(edit?.type, "invalidate")
  assert.ok(edit.revision > checked.revision)
  events.emit("active", second)
  const change = messages.at(-1)
  assert.equal(change?.type, "invalidate")
  assert.ok(change.revision > edit.revision)
  assert.equal((await state("checking")).name, "B.lean")
})

test("only closing the final tab for a retained source clears the preview", async (t) => {
  const { tabs, events, messages, preview, state } = await setup(t)
  preview.open()
  const current = await state("checking")
  const closed = [tabs[0]]
  events.emit("active", undefined)
  events.emit("tabs", { closed })
  assert.deepEqual(messages.at(-1), current)
  tabs.pop()
  events.emit("tabs", { closed })
  const last = messages.at(-1)
  assert.equal(last?.type, "state")
  assert.equal(last.status, "idle")
  assert.deepEqual(last.labels, [])
  assert.ok(last.revision > current.revision)
})

test("untrusted, virtual, outside and symlinked sources cannot start a check", async (t) => {
  const { root, first, workspace, preview, panels, messages, state, events } = await setup(t)
  workspace.isTrusted = false
  preview.open()
  workspace.isTrusted = true
  first.document.uri.scheme = "untitled"
  preview.open()
  first.document.uri = uri(join(dirname(root), "Outside.lean"))
  preview.open()
  assert.equal(panels(), 0)
  const alias = join(root, "nested", "Alias.lean")
  await mkdir(dirname(alias))
  await symlink(join(root, "A.lean"), alias)
  first.document.uri = uri(alias)
  preview.open()
  const rejected = await state("unavailable")
  assert.deepEqual(rejected.labels, [])
  assert.deepEqual(
    messages.map((message) => message.type),
    ["invalidate", "state"],
  )
  events.emit("receive", { type: "ready" })
  assert.deepEqual(messages.at(-1), rejected)
})

const readings = { skip: process.platform === "win32" }

test("webview updates unsaved local and Lexicon readings", readings, async (t) => {
  const { first, events, workspace, preview, panels, state, messages } = await setup(t)
  const fixture = new URL("../../prose/tests/fixtures/Prose.lean", import.meta.url)
  const original = await readFile(fixture, "utf8")
  const before = "is a decimal digit"
  const after = "is a base ten digit"
  first.document.getText = () => original
  workspace.isTrusted = false
  preview.open()
  assert.equal(panels(), 0)
  assert.deepEqual(messages, [])

  const view = await createView("webview")
  async function entry(snapshot: Snapshot, index: number) {
    const request = view.requests.find(
      (q) => q.revision === snapshot.revision && q.type === "entry" && q.index === index,
    )
    assert.ok(request, `missing request for ${snapshot.labels[index]}`)
    const pending = once(events, "entry", { signal: AbortSignal.timeout(15_000) })
    events.emit("receive", request)
    const [reply] = (await pending) as [Message]
    assert.equal(reply.type, "entry")
    assert.equal(reply.revision, snapshot.revision)
    assert.equal(reply.index, index)
    assert.ok(reply.entry)
    return { ...reply, entry: reply.entry }
  }
  async function render(snapshot: Snapshot, phrase: string, stale: Message[] = []) {
    assert.deepEqual(
      snapshot.diagnostics.filter((d) => d.severity === 1),
      [],
    )
    view.send(snapshot)
    // Deliver old entries while the new requests for the same indices are pending.
    for (const reply of stale) view.send(reply)
    assert.doesNotMatch(view.cards.textContent, /is a decimal digit/)
    const replies: Message[] = []
    for (const name of ["IsDigit", "digit_bound"]) {
      const index = snapshot.labels.indexOf(name)
      const reply = await entry(snapshot, index)
      assert.ok(reply.entry?.paragraphs)
      const sentences = reply.entry.paragraphs.map((block) => {
        assert.ok("paragraph" in block)
        return block.paragraph.map((run) => (typeof run === "string" ? run : run.math)).join("")
      })
      const expected =
        name === "IsDigit"
          ? `We say that k ${phrase} if and only if k lies in the closed interval`
          : `Suppose that k ${phrase}.`
      assert.ok(
        sentences.some((sentence) => sentence.startsWith(expected)),
        sentences.join(" "),
      )
      view.send(reply)
      replies.push(reply)
      const card = view.cards.children[index]
      assert.equal(card.querySelector(".sources"), undefined)
      assert.ok(card.querySelector(".paper").textContent.startsWith(sentences.join("")))
    }
    assert.doesNotMatch(view.cards.textContent, /Prose:/)
    return replies
  }

  workspace.isTrusted = true
  preview.open()
  const initial = await state("checked")
  const old = await render(initial, before)
  first.document.getText = () => original.replace(before, after)
  first.document.version++
  events.emit("edit", { document: first.document, contentChanges: [{}] })
  const updated = await state("checked")
  assert.ok(updated.revision > initial.revision)
  assert.equal(updated.changedIndex, updated.labels.indexOf("IsDigit"))
  await render(updated, after, old)
  const current = view.cards.textContent
  assert.doesNotMatch(current, /is a decimal digit/)
  for (const reply of old) view.send(reply)
  assert.equal(view.cards.textContent, current)

  const lexicon = { skip: !hasLexiconProject }
  await t.test("Lexicon: imported Nat.Prime follows unsaved edits", lexicon, async () => {
    // The panel requires a real file URI. Only replace the editor buffer, never the file.
    const path = join(process.cwd(), "Optimlib.lean")
    const saved = await readFile(path, "utf8")
    const document = { uri: uri(path), version: 1, getText: () => primeExample }
    const editor = { ...first, document }
    workspace.getWorkspaceFolder = ({ fsPath }) =>
      fsPath === path ? { uri: uri(process.cwd()) } : undefined
    workspace.isTrusted = false
    const count = messages.length
    events.emit("active", editor)
    assert.equal(messages.length, count)
    workspace.isTrusted = true
    events.emit("active", editor)

    async function primeCards(value: number, stale: Message[] = []) {
      const snapshot = await state("checked")
      assert.equal(snapshot.name, "Optimlib.lean")
      assert.deepEqual(
        snapshot.diagnostics.filter((d) => d.severity === 1),
        [],
      )
      view.send(snapshot)
      for (const reply of stale) view.send(reply)
      assert.doesNotMatch(view.cards.textContent, /is prime/)
      const replies = []
      for (const index of snapshot.labels.keys()) {
        const reply = await entry(snapshot, index)
        view.send(reply)
        replies.push(reply)
      }
      assertPrimeReadings(
        replies.map((r) => r.entry),
        value,
      )
      assert.equal(view.cards.textContent.match(/is prime\./g)?.length, 5)
      for (const index of [1, 2])
        assert.equal(
          view.cards.children[index].querySelector(".paper").textContent,
          `${value} is prime.`,
        )
      return replies
    }

    const initial = await primeCards(7)
    document.getText = () => primeExample.replaceAll("7", "11")
    document.version++
    events.emit("edit", { document, contentChanges: [{}] })
    const updated = await primeCards(11, initial)
    assert.ok(updated[0].revision > initial[0].revision)
    for (const reply of initial) view.send(reply)
    assert.doesNotMatch(view.cards.textContent, /7 is prime/)
    assert.equal(await readFile(path, "utf8"), saved)
  })
})

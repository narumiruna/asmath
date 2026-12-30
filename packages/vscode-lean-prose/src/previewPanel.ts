import { randomBytes } from "node:crypto"
import { createDocument, projectFile } from "@narumitw/prose/document"
import type * as vscode from "vscode"
import type { Message, Request } from "./protocol.ts"

function validRequest(input: unknown): input is Request {
  if (!input || typeof input !== "object") return false
  const value = input as Record<string, unknown>
  const keys = Object.keys(value)
  if (value.type === "ready") return keys.length === 1
  if (!Number.isSafeInteger(value.revision) || !Number.isSafeInteger(value.index)) return false
  if (value.type === "entry" || value.type === "paper") return keys.length === 3
  if (value.type !== "goals" && value.type !== "reveal") return false
  if (value.type === "reveal" && keys.length === 3) return true
  return keys.length === 4 && Number.isSafeInteger(value.step)
}

function html(view: vscode.Webview, root: vscode.Uri) {
  const nonce = randomBytes(16).toString("hex")
  const asset = (file: string) => view.asWebviewUri(root.with({ path: `${root.path}/${file}` }))
  return `<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'nonce-${nonce}'; font-src ${view.cspSource}; style-src ${view.cspSource} 'unsafe-inline'; base-uri 'none'">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="stylesheet" href="${asset("katex.min.css")}">
<link rel="stylesheet" href="${asset("style.css")}">
<script nonce="${nonce}" defer src="${asset("katex.min.js")}"></script>
<script nonce="${nonce}" defer src="${asset("main.js")}"></script>
</head><body class="minimalist"><div id="root"></div></body></html>`
}

export function createPreviewPanel(api: typeof vscode, extension: vscode.Uri) {
  const { window, workspace } = api
  const root = api.Uri.joinPath(extension, "dist", "webview")
  const listeners: vscode.Disposable[] = []
  let panel: vscode.WebviewPanel | undefined
  let source: vscode.TextDocument | undefined
  let column: vscode.ViewColumn | undefined
  let session: ReturnType<typeof createDocument> | undefined
  let cwd: string | undefined
  let line = -1
  let revision = 0
  let resolving = false
  let selectionError = ""

  function folder(doc?: vscode.TextDocument) {
    if (!workspace.isTrusted || doc?.uri.scheme !== "file" || !doc.uri.fsPath.endsWith(".lean"))
      return
    const uri = workspace.getWorkspaceFolder(doc.uri)?.uri
    if (uri?.scheme === "file") return uri.fsPath
  }

  function post(message: Message) {
    if (message.revision === revision && (!resolving || message.type === "invalidate"))
      void panel?.webview.postMessage(message)
  }

  function snapshot() {
    const state = session?.state
    post({
      type: "state",
      revision,
      cursor: session?.declarationAt(line) ?? -1,
      name: state?.name ?? "",
      labels: state?.labels ?? [],
      numbers: state?.numbers,
      changedIndex: state?.changedIndex,
      diagnostics: state?.diagnostics ?? [],
      status: state?.status ?? (selectionError ? "unavailable" : "idle"),
      error: state?.error ?? selectionError,
    })
  }

  function clear(error = "") {
    selectionError = error
    ++revision
    resolving = false
    source = undefined
    session?.close()
    session = undefined
    cwd = undefined
  }

  async function refresh(doc: vscode.TextDocument) {
    const dir = folder(doc)
    if (!dir) {
      clear()
      snapshot()
      return
    }
    if (dir !== cwd) clear()
    source = doc
    // TextDocument.version is not unique across files, reopened editors or workspaces.
    const id = ++revision
    resolving = true
    post({ type: "invalidate", revision: id })
    const file = await projectFile(dir, doc.uri.fsPath).catch(() => undefined)
    if (id !== revision) return
    if (!file || doc.isClosed || folder(doc) !== dir) {
      clear("Choose a Lean file inside a trusted workspace.")
      snapshot()
      return
    }
    resolving = false
    cwd = dir
    session ??= createDocument(dir, () => {
      if (resolving) return
      ++revision
      snapshot()
    })
    session.show({ ...file, code: doc.getText() }, true)
  }

  function follow(editor?: vscode.TextEditor) {
    if (!editor || !folder(editor.document)) return
    column = editor.viewColumn
    line = editor.selection.active.line
    if (editor.document !== source) void refresh(editor.document)
    else if (session) post({ type: "cursor", revision, cursor: session.declarationAt(line) })
  }

  function closeSource(doc: vscode.TextDocument) {
    if (doc !== source) return
    clear()
    const other = window.visibleTextEditors.find(
      (e) => e.document !== doc && !e.document.isClosed && folder(e.document),
    )
    if (other) follow(other)
    else snapshot()
  }

  // VS Code can retain a document after its last editor tab has closed.
  function tabsChanged({ closed }: vscode.TabChangeEvent) {
    if (!source || !closed.length) return
    const uri = source.uri.toString()
    const showsSource = ({ input }: vscode.Tab) => {
      if (input instanceof api.TabInputText) return input.uri.toString() === uri
      return (
        input instanceof api.TabInputTextDiff &&
        (input.original.toString() === uri || input.modified.toString() === uri)
      )
    }
    if (
      closed.some(showsSource) &&
      !window.tabGroups.all.some((group) => group.tabs.some(showsSource))
    )
      closeSource(source)
  }

  async function receive(input: unknown) {
    if (!validRequest(input) || !panel || !workspace.isTrusted) return
    if (input.type === "ready") return snapshot()
    const { type, revision: id, index } = input
    const doc = source
    if (id !== revision || resolving || !session || !doc || doc.isClosed || folder(doc) !== cwd)
      return
    const step = type === "goals" || type === "reveal" ? input.step : undefined
    const pos = session.position(index, step)
    if (!pos) return
    const { version, status } = session.state
    if (type === "reveal") {
      const point = new api.Position(pos.line, pos.character)
      await window.showTextDocument(doc, {
        viewColumn: column,
        selection: new api.Range(point, point),
      })
      return
    }
    const query = { revision: id, index }
    if (type === "entry") {
      const entry = await session.entry(version, index).catch(() => null)
      post({ ...query, type, entry: entry ?? null })
    } else if (status === "checked" && type === "paper") {
      const paper = await session.paper(version, index).catch(() => null)
      post({ ...query, type, paper: paper ?? null })
    } else if (status === "checked" && type === "goals") {
      const goals = await session.goals(version, index, input.step).catch(() => null)
      post({ ...query, type, step: input.step, goals: goals ?? null })
    }
  }

  function open() {
    const editor = window.activeTextEditor
    if (!editor || !folder(editor.document)) {
      void window.showInformationMessage("Open a .lean file in a trusted workspace to preview it.")
      return
    }
    if (panel) {
      const target = panel.viewColumn
      panel.reveal(target && target !== editor.viewColumn ? target : api.ViewColumn.Beside, true)
      follow(editor)
      return
    }
    panel = window.createWebviewPanel(
      "leanProse.preview",
      "Prose",
      { viewColumn: api.ViewColumn.Beside, preserveFocus: true },
      { enableScripts: true, localResourceRoots: [root] },
    )
    listeners.push(
      panel.onDidDispose(() => {
        panel = undefined
        clear()
        for (const listener of listeners.splice(0)) listener.dispose()
      }),
      panel.webview.onDidReceiveMessage((message) => {
        void receive(message).catch(() => undefined)
      }),
      window.onDidChangeActiveTextEditor(follow),
      window.onDidChangeTextEditorSelection(({ textEditor }) => {
        if (textEditor.document === source) follow(textEditor)
      }),
      workspace.onDidChangeTextDocument(({ document, contentChanges }) => {
        if (document === source && contentChanges.length) void refresh(document)
      }),
      workspace.onDidChangeWorkspaceFolders(() => {
        if (source) void refresh(source)
      }),
      workspace.onDidCloseTextDocument(closeSource),
      window.tabGroups.onDidChangeTabs(tabsChanged),
    )
    panel.webview.html = html(panel.webview, root)
    follow(editor)
  }

  return { open, dispose: () => panel?.dispose() }
}

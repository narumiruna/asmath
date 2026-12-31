import { spawn } from "node:child_process"
import { once } from "node:events"
import { accessSync, constants } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"
import { createMessageConnection } from "vscode-jsonrpc/node.js"
import type { ReadingFacts } from "./reading-uses.ts"

/** Zero-based line and UTF-16 character offset. */
export type Position = { line: number; character: number }
export type Diagnostic = { line: number; severity: number; message: string }

type Publication = {
  uri: string
  version: number
  diagnostics: { range: { start: Position }; severity?: number; message: string }[]
}
type Snapshot = {
  uri: string
  version: number
  diagnostics: Diagnostic[]
  checked: boolean
  queryFailed?: boolean
  readings?: ReadingFacts
  requests: Map<string, Promise<unknown>>
}

// Never replace a project's worker override or look for a worker in the project.
export function readingWorker() {
  if (process.platform === "win32" || process.env.LEAN_WORKER_PATH !== undefined) return
  const launcher = join(import.meta.dirname, "reading-worker.sh")
  try {
    accessSync(launcher, constants.X_OK)
    accessSync(join(import.meta.dirname, "ReadingWorker.lean"), constants.R_OK)
    return launcher
  } catch {
    return
  }
}

/** One Lean server and at most one open document. */
export class LeanClient {
  private readonly child
  private readonly stopped: Promise<void>
  private readonly rpc
  private readonly ready: Promise<void>
  private closed = false
  private openUri?: string
  private current?: Snapshot

  readonly observeReadings: boolean

  constructor(cwd: string, observeReadings = false, env = process.env) {
    this.observeReadings = observeReadings
    const launcher = observeReadings && readingWorker()
    const child = spawn("lean", ["--server"], {
      cwd,
      env: launcher ? { ...env, LEAN_WORKER_PATH: launcher } : env,
      stdio: ["pipe", "pipe", "ignore"],
    })
    this.stopped = new Promise((resolve) => child.once("close", () => resolve()))
    const rpc = createMessageConnection(child.stdout, child.stdin)
    this.child = child
    this.rpc = rpc
    child.on("error", () => this.close())
    rpc.onError(() => this.close())
    rpc.onClose(() => {
      rpc.dispose()
      this.close()
    })
    rpc.onNotification("textDocument/publishDiagnostics", (p: Publication) => {
      const doc = this.current
      if (!doc || p.uri !== doc.uri || p.version !== doc.version) return
      // Without incrementalDiagnosticSupport, every publication replaces the last.
      doc.diagnostics = p.diagnostics.map(({ range, severity, message }) => ({
        line: range.start.line,
        severity: severity ?? 1,
        message,
      }))
    })
    if (launcher) {
      rpc.onNotification(
        "$/prose/readings",
        (p: { facts: ReadingFacts; uri: string; version: number }) => {
          const doc = this.current
          if (doc && !doc.checked && p.uri === doc.uri && p.version === doc.version)
            doc.readings = p.facts
        },
      )
    }
    rpc.listen()
    this.ready = this.timed(
      once(child, "spawn").then(async () => {
        await rpc.sendRequest("initialize", {
          processId: process.pid,
          rootUri: pathToFileURL(cwd).href,
          capabilities: {},
        })
        await rpc.sendNotification("initialized", {})
      }),
    )
    // Startup can fail before the first check attaches a rejection handler.
    this.ready.catch(() => this.close())
  }

  private async timed<T>(operation: Promise<T>): Promise<T> {
    let timer: NodeJS.Timeout | undefined
    const timeout = new Promise<never>((_, reject) => {
      timer = setTimeout(() => {
        reject(new Error("Lean server timed out"))
        this.close()
      }, 60_000)
    })
    try {
      return await Promise.race([operation, timeout])
    } finally {
      clearTimeout(timer)
    }
  }

  /** Increase version on each edit. A newer check supersedes any pending check. */
  async check(
    absoluteFilePath: string,
    text: string,
    version: number,
    proseTargets: string[] = [],
    proseCoverage?: string[],
  ): Promise<Diagnostic[]> {
    const uri = pathToFileURL(absoluteFilePath).href
    if (this.current?.uri === uri && version <= this.current.version) {
      throw new Error("Stale Lean document version")
    }
    const doc: Snapshot = { uri, version, diagnostics: [], checked: false, requests: new Map() }
    this.current = doc
    await this.ready
    if (this.closed) throw new Error("Lean client closed")
    if (doc !== this.current) throw new Error("Lean check superseded")
    await this.timed(this.update(uri, text, version, proseTargets, proseCoverage))
    if (doc !== this.current) throw new Error("Lean check superseded")
    doc.checked = true
    return doc.diagnostics
  }

  readings(version: number) {
    const doc = this.current
    return doc?.checked && doc.version === version ? doc.readings : undefined
  }

  private async update(
    uri: string,
    text: string,
    version: number,
    proseTargets: string[],
    proseCoverage?: string[],
  ) {
    const textDocument = { uri, version }
    const { rpc, openUri } = this
    // Queue all document notifications before yielding to another check. The
    // JSON-RPC writer sends them in order, even if diagnostics are still pending.
    this.openUri = uri
    if (openUri === uri) {
      await rpc.sendNotification("textDocument/didChange", {
        textDocument,
        contentChanges: [{ text }],
      })
    } else {
      await Promise.all([
        openUri &&
          rpc.sendNotification("textDocument/didClose", { textDocument: { uri: openUri } }),
        rpc.sendNotification("textDocument/didOpen", {
          textDocument: { ...textDocument, languageId: "lean4", text },
          dependencyBuildMode: "never",
        }),
      ])
    }
    await rpc.sendRequest("textDocument/waitForDiagnostics", {
      ...textDocument,
      ...(proseTargets.length && { proseTargets }),
      proseCoverage,
    })
  }

  // A timeout closes the client and clears the snapshot before the query rejects.
  get hadQueryFailure() {
    return this.closed || this.current?.queryFailed === true
  }

  private async query<T>(method: string, position: Position, version: number): Promise<T | null> {
    const doc = this.current
    if (!doc?.checked || doc.version !== version) return null
    // Steps and proof rendering often request the same cursor. Never share a
    // result across snapshots, even for a file reopened at the same position.
    const key = `${method}:${position.line}:${position.character}`
    const { requests } = doc
    let pending = requests.get(key)
    if (!pending) {
      pending = this.timed(
        this.rpc.sendRequest<T | null>(method, {
          textDocument: { uri: doc.uri },
          position,
        }),
      )
      if (requests.size >= 128) {
        const oldest = requests.keys().next().value
        if (oldest) requests.delete(oldest)
      }
      requests.set(key, pending)
    }
    try {
      const result = await pending
      return doc === this.current ? (result as T | null) : null
    } catch (error) {
      if (requests.get(key) === pending) requests.delete(key)
      if (doc !== this.current) return null
      doc.queryFailed = true
      throw error
    }
  }

  async goals(position: Position, version: number): Promise<string[] | null> {
    const result = await this.query<{ goals: string[] }>("$/lean/plainGoal", position, version)
    return result?.goals ?? null
  }

  // Lean looks up the term in its InfoTree and instantiates its expected or inferred type.
  async termGoal(position: Position, version: number) {
    const result = await this.query<{ goal: string; range: { start: Position; end: Position } }>(
      "$/lean/plainTermGoal",
      position,
      version,
    )
    const start = result?.range.start
    if (!result || start?.line !== position.line || start.character !== position.character)
      return null
    return result
  }

  // The same cursor may describe an identifier, its receiver, or the whole
  // application. Proof evidence needs Lean's range as well as the markdown.
  hoverInfo(position: Position, version: number) {
    return this.query<{
      contents: { value: string }
      range?: { start: Position; end: Position }
    }>("textDocument/hover", position, version)
  }

  async hover(position: Position, version: number): Promise<string | null> {
    const result = await this.hoverInfo(position, version)
    return result?.contents.value ?? null
  }

  close() {
    if (!this.closed) {
      this.closed = true
      this.current = undefined
      void this.shutdown()
    }
    return this.stopped
  }

  private async shutdown() {
    // Let Lean reap its own workers (they run in separate process groups).
    const { child, rpc } = this
    const kill = setTimeout(() => child.kill("SIGKILL"), 2_000)
    kill.unref()
    child.once("close", () => clearTimeout(kill))
    try {
      await this.ready
      await rpc.sendRequest("shutdown")
      await rpc.sendNotification("exit")
    } catch {
      // The server may already have exited or failed to initialize.
    } finally {
      rpc.dispose()
      child.stdin.end()
    }
  }
}

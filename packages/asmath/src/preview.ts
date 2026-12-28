import { randomBytes } from "node:crypto"
import { once } from "node:events"
import { readFile } from "node:fs/promises"
import { createServer, type ServerResponse } from "node:http"
import { createRequire } from "node:module"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import { type Diagnostic, LeanClient } from "./lean.ts"
import { formula, typeset } from "./math.ts"
import { type Block, compose } from "./paper.ts"
import { projectTree } from "./project.ts"
import { type Declaration, parseSource } from "./source.ts"
import { traceProof } from "./trace.ts"

const assets = fileURLToPath(new URL("../web/", import.meta.url))
const katex = dirname(createRequire(import.meta.url).resolve("katex/dist/katex.min.js"))
const mime = new Map(
  Object.entries({
    html: "text/html",
    css: "text/css",
    js: "text/javascript",
    woff2: "font/woff2",
  }),
)

function targets(goals: string[] | null) {
  return (
    goals?.map((raw) => {
      const turnstile = raw.indexOf("⊢")
      const target = raw.slice(turnstile + 1).trim()
      return { raw, target, display: formula(target) }
    }) ?? null
  )
}

export type PreviewSource = { name: string; code: string; path?: string }
type DisplaySource = PreviewSource & { watching?: boolean; error?: string }

export async function startServer(
  cwd: string,
  select: (path?: string) => Promise<unknown>,
  { followLabel, checkHint }: { followLabel?: string; checkHint?: string },
) {
  const prefix = `/${randomBytes(16).toString("hex")}/`
  const clients = new Set<ServerResponse>()
  const manuscripts = new WeakMap<Declaration, Promise<Block[]>>()
  let origin = ""
  let lean: LeanClient | undefined
  let timer: NodeJS.Timeout | undefined
  let current: DisplaySource = { name: "", code: "" }
  let entries: Declaration[] = []
  let state = {
    version: 0,
    name: "",
    watching: false,
    status: "idle",
    error: "",
    diagnostics: [] as Diagnostic[],
    labels: [] as string[],
  }
  function snapshot() {
    return `data: ${JSON.stringify({ ...state, followLabel, checkHint })}\n\n`
  }
  function publish() {
    const data = snapshot()
    for (const client of clients) client.write(data)
  }

  async function analyze(version: number) {
    try {
      lean ??= new LeanClient(cwd)
      const diagnostics = await lean.check(
        current.path ?? join(cwd, "AsMath.lean"),
        current.code,
        version,
      )
      if (version !== state.version) return
      state.diagnostics = diagnostics
      state.status = "checked"
    } catch (error) {
      if (version !== state.version) return
      lean?.close()
      lean = undefined
      state.status = "unavailable"
      state.error = String(error)
    }
    publish()
  }

  function show(source: DisplaySource, check = source.watching && !source.error) {
    const { name, code, path, watching = false, error = "" } = source
    if (
      !check &&
      current.code === code &&
      current.path === path &&
      state.name === name &&
      state.watching === watching &&
      state.error === error
    )
      return
    clearTimeout(timer)
    current = source
    entries = parseSource(code)
    const version = state.version + 1
    state = {
      version,
      name,
      watching,
      status: error ? "unavailable" : check ? "checking" : code ? "preview" : "idle",
      error,
      diagnostics: [],
      labels: entries.map((d) => d.name || `${d.kind} · L${d.position.line + 1}`),
    }
    publish()
    if (check) timer = setTimeout(() => void analyze(version), 250)
  }

  const server = createServer(async (req, res) => {
    const fail = (code: number) => res.writeHead(code).end()
    if (`http://${req.headers.host}` !== origin || !req.url?.startsWith(prefix)) return fail(404)
    if (req.headers.origin && req.headers.origin !== origin) return fail(403)
    res.setHeader("Cache-Control", "no-store")
    res.setHeader("Referrer-Policy", "no-referrer")
    res.setHeader("X-Content-Type-Options", "nosniff")
    res.setHeader(
      "Content-Security-Policy",
      "default-src 'none'; script-src 'self'; connect-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; frame-ancestors 'none'; base-uri 'none'",
    )
    const route = req.url.slice(prefix.length) || "index.html"
    try {
      if (req.method === "POST" && (route === "follow" || route.startsWith("open/"))) {
        if (req.headers.origin !== origin) return fail(403)
        try {
          await select(route === "follow" ? undefined : decodeURIComponent(route.slice(5)))
        } catch {
          return fail(400)
        }
        res.writeHead(204).end()
        return
      }
      if (req.method !== "GET") return fail(404)
      if (route === "files") {
        const tree = await projectTree(cwd)
        res.writeHead(200, { "Content-Type": "application/json" })
        res.end(JSON.stringify(tree))
        return
      }
      if (route === "events") {
        res.writeHead(200, { "Content-Type": "text/event-stream" })
        clients.add(res)
        res.once("close", () => clients.delete(res))
        res.write(snapshot())
        return
      }
      const item = route.match(/^entry\/(\d+)\/(\d+)(?:\/(\d+|paper))?$/)
      if (item) {
        const version = Number(item[1])
        const d = entries[Number(item[2])]
        if (version !== state.version || !d) return fail(409)
        const checked = state.status === "checked" && lean
        let result: unknown
        if (item[3] === undefined) {
          const hover =
            checked && d.name ? await checked.hover(d.position, version).catch(() => null) : null
          result = {
            ...d,
            ...typeset(d, hover),
            hover: hover
              ?.split("```")[1]
              ?.replace(/^lean\s*/, "")
              .trim(),
          }
        } else if (item[3] === "paper") {
          if (!checked || !["theorem", "lemma", "example"].includes(d.kind)) return fail(409)
          const end = (d.bodyStart ?? d.position).line + d.body.split("\n").length
          const incomplete =
            /\b(?:sorry|admit)\b/.test(d.body) ||
            state.diagnostics.some(
              (diag) =>
                diag.line >= d.position.line &&
                diag.line < end &&
                /\b(?:sorry|admit)\b/.test(diag.message),
            )
          if (state.diagnostics.some((d) => d.severity === 1)) {
            result = { blocks: [], reason: "Fix the Lean errors in this file to see the proof." }
          } else if (incomplete) {
            result = {
              blocks: [],
              reason: "This proof is incomplete. Finish it in Lean to see the full proof here.",
            }
          } else {
            let pending = manuscripts.get(d)
            if (!pending) {
              pending = traceProof(d, checked, version).then(compose)
              manuscripts.set(d, pending)
              pending.catch(() => manuscripts.delete(d))
            }
            result = { blocks: await pending }
          }
        } else {
          const step = d.steps[Number(item[3])]
          if (!checked || !step) return fail(409)
          const [before, after] = await Promise.all([
            checked.goals(step.start, version),
            checked.goals(step.end, version),
          ])
          result = { before: targets(before), after: targets(after) }
        }
        if (version !== state.version) return fail(409)
        res.writeHead(200, { "Content-Type": "application/json" })
        res.end(JSON.stringify(result))
        return
      }
      const local = /^(index\.html|app\.js|cards\.js|files\.js|style\.css)$/.test(route)
      if (!local && !/^(katex\.min\.(js|css)|fonts\/KaTeX_[\w-]+\.woff2)$/.test(route))
        return fail(404)
      const data = await readFile(join(local ? assets : katex, route))
      res.writeHead(200, { "Content-Type": mime.get(route.split(".").at(-1)!)! })
      res.end(data)
    } catch {
      fail(500)
    }
  })
  server.listen(0, "127.0.0.1")
  await once(server, "listening")
  const address = server.address()
  if (!address || typeof address === "string") throw Error("No preview port")
  origin = `http://127.0.0.1:${address.port}`
  return {
    url: origin + prefix,
    show,
    check() {
      if (!current.code.trim()) return false
      show(current, true)
      return true
    },
    close() {
      clearTimeout(timer)
      state.version++
      lean?.close()
      for (const client of clients) client.end("event: stop\ndata: {}\n\n")
      server.close()
      server.closeAllConnections()
    },
  }
}

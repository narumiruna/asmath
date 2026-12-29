import { randomBytes } from "node:crypto"
import { once } from "node:events"
import { readFile } from "node:fs/promises"
import { createServer, type ServerResponse } from "node:http"
import { createRequire } from "node:module"
import { dirname, join } from "node:path"
import { fileURLToPath } from "node:url"
import { createDocument } from "./document.ts"
import { projectTree } from "./project.ts"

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

export async function startServer(
  cwd: string,
  select: (path?: string) => Promise<unknown>,
  { followLabel, checkHint }: { followLabel?: string; checkHint?: string },
) {
  const prefix = `/${randomBytes(16).toString("hex")}/`
  const clients = new Set<ServerResponse>()
  let origin = ""
  const document = createDocument(cwd, () => {
    const data = snapshot()
    for (const client of clients) client.write(data)
  })
  function snapshot() {
    return `data: ${JSON.stringify({ ...document.state, followLabel, checkHint })}\n\n`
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
        const index = Number(item[2])
        const result =
          item[3] === undefined
            ? await document.entry(version, index)
            : item[3] === "paper"
              ? await document.paper(version, index)
              : await document.goals(version, index, Number(item[3]))
        if (!result || version !== document.state.version) return fail(409)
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
    show: document.show,
    check: document.check,
    close() {
      document.close()
      for (const client of clients) client.end("event: stop\ndata: {}\n\n")
      server.close()
      server.closeAllConnections()
    },
  }
}

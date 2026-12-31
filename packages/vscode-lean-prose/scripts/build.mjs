import { chmod, copyFile, cp, mkdir, readFile, rm, writeFile } from "node:fs/promises"
import { createRequire } from "node:module"
import { dirname, join } from "node:path"
import { build } from "esbuild"
import { readLexicon } from "../../prose/src/lexicon-data.ts"

const require = createRequire(import.meta.url)
const web = "dist/webview"
await rm("dist", { recursive: true, force: true })
await mkdir(web, { recursive: true })
await build({
  entryPoints: ["src/extension.ts"],
  outfile: "dist/extension.cjs",
  platform: "node",
  target: "node22",
  bundle: true,
  external: ["vscode"],
  define: { "import.meta.dirname": "__dirname" },
  sourcemap: true,
})
await build({
  entryPoints: ["src/webview/main.ts"],
  outfile: `${web}/main.js`,
  platform: "browser",
  target: "chrome138",
  bundle: true,
})

const katex = dirname(require.resolve("katex/dist/katex.min.js"))
for (const name of ["katex.min.js", "katex.min.css", "fonts"]) {
  await cp(join(katex, name), join(web, name), { recursive: true })
}
const base = await readFile(require.resolve("@narumitw/prose/style.css"), "utf8")
const style = await readFile("src/webview/style.css", "utf8")
await writeFile(`${web}/style.css`, `${base}\n${style}`)

const document = require.resolve("@narumitw/prose/document")
for (const name of ["reading-worker.sh", "ReadingWorker.lean"]) {
  await copyFile(join(dirname(document), name), join("dist", name))
}
await chmod("dist/reading-worker.sh", 0o755)
await writeFile("dist/lexicon.json", JSON.stringify(readLexicon("../../lexicon")))

await copyFile("../../LICENSE", "dist/LICENSE.txt")
const core = createRequire(document)
const rpc = dirname(core.resolve("vscode-jsonrpc/node.js"))
await copyFile(join(katex, "../LICENSE"), "dist/KaTeX-LICENSE.txt")
await copyFile(join(rpc, "License.txt"), "dist/vscode-jsonrpc-LICENSE.txt")
await copyFile(join(rpc, "thirdpartynotices.txt"), "dist/vscode-jsonrpc-NOTICES.txt")

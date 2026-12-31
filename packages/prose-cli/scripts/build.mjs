import { chmod, copyFile, writeFile } from "node:fs/promises"
import { createRequire } from "node:module"
import { dirname, join } from "node:path"
import { build } from "esbuild"
import { readLexicon } from "../../prose/src/lexicon-data.ts"

await build({
  entryPoints: ["src/cli.ts"],
  outfile: "dist/cli.js",
  bundle: true,
  platform: "node",
  format: "esm",
  target: "node22",
  // The bundled JSON-RPC client uses require for Node built-ins.
  banner: {
    js: 'import { createRequire } from "node:module"; const require = createRequire(import.meta.url);',
  },
})

const require = createRequire(import.meta.url)
const document = require.resolve("@narumitw/prose/document")
for (const name of ["reading-worker.sh", "ReadingWorker.lean"]) {
  await copyFile(join(dirname(document), name), join("dist", name))
}
await chmod("dist/reading-worker.sh", 0o755)
await writeFile("dist/lexicon.json", JSON.stringify(readLexicon("../../lexicon")))

const core = createRequire(document)
const rpc = dirname(core.resolve("vscode-jsonrpc/node.js"))
await copyFile("../../LICENSE", "dist/LICENSE.txt")
await copyFile(join(rpc, "License.txt"), "dist/vscode-jsonrpc-LICENSE.txt")
await copyFile(join(rpc, "thirdpartynotices.txt"), "dist/vscode-jsonrpc-NOTICES.txt")

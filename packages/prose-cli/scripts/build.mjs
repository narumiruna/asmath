import { copyFile } from "node:fs/promises"
import { createRequire } from "node:module"
import { dirname, join } from "node:path"
import { build } from "esbuild"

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
const core = createRequire(require.resolve("@narumitw/prose/markdown"))
const rpc = dirname(core.resolve("vscode-jsonrpc/node.js"))
await copyFile("../../LICENSE", "dist/LICENSE.txt")
await copyFile(join(rpc, "License.txt"), "dist/vscode-jsonrpc-LICENSE.txt")
await copyFile(join(rpc, "thirdpartynotices.txt"), "dist/vscode-jsonrpc-NOTICES.txt")

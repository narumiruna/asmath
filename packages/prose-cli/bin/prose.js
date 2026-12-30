#!/usr/bin/env node
import { existsSync } from "node:fs"

// A checkout runs the current sources. The tarball contains only the portable bundle.
const source = new URL("../src/index.ts", import.meta.url)
if (existsSync(source)) await import(source.href)
else {
  const { run } = await import("../dist/cli.js")
  await run()
}

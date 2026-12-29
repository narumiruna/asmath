#!/usr/bin/env node
import { fileToMarkdown, leanFileToMarkdown } from "asmath/markdown"

const args = process.argv.slice(2)
const lean = args[0] === "--lean"
if (lean) args.shift()
const [file] = args
if (args.length !== 1 || !file || (file.startsWith("--") && !file.endsWith(".lean"))) {
  console.error("Usage: asmath <file.lean>\n       asmath --lean <file.lean>")
  process.exitCode = 2
} else {
  try {
    const render = lean ? leanFileToMarkdown : fileToMarkdown
    process.stdout.write(await render(file))
  } catch (error) {
    console.error("asmath:", error instanceof Error ? error.message : error)
    process.exitCode = 1
  }
}

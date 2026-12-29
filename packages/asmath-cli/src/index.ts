#!/usr/bin/env node
import { fileToMarkdown } from "asmath/markdown"

if (process.argv.length !== 3) {
  console.error("Usage: asmath <file.lean>")
  process.exitCode = 2
} else {
  try {
    process.stdout.write(await fileToMarkdown(process.argv[2]))
  } catch (error) {
    console.error("asmath:", error instanceof Error ? error.message : error)
    process.exitCode = 1
  }
}

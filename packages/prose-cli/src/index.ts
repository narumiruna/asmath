import { leanFileToMarkdown } from "@narumitw/prose/markdown"
import { run } from "./cli.ts"

await run(leanFileToMarkdown)

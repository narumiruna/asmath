import { fileToMarkdown } from "@narumitw/prose/markdown"

export async function run(native?: typeof fileToMarkdown) {
  const args = process.argv.slice(2)
  const lean = args[0] === "--lean"
  if (lean) args.shift()
  const [file] = args
  if (args.length !== 1 || !file || (file.startsWith("--") && !file.endsWith(".lean"))) {
    console.error("Usage: prose <file.lean>" + (native ? "\n       prose --lean <file.lean>" : ""))
    process.exitCode = 2
    return
  }
  try {
    const render = lean ? native : fileToMarkdown
    if (!render)
      throw Error("--lean requires the Prose source checkout and a built Lean extractor.")
    process.stdout.write(await render(file))
  } catch (error) {
    console.error("prose:", error instanceof Error ? error.message : error)
    process.exitCode = 1
  }
}

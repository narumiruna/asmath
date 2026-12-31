import { coverage, coverageText } from "@narumitw/prose/coverage"
import { fileToMarkdown } from "@narumitw/prose/markdown"

export async function run(native?: typeof fileToMarkdown) {
  const args = process.argv.slice(2)
  const lean = args[0] === "--lean"
  const scan = args[0] === "coverage"
  if (lean || scan) args.shift()
  const json = scan && args[0] === "--json"
  if (json) args.shift()
  const [file] = args
  if (
    args.length !== 1 ||
    !file ||
    (lean && file === "coverage") ||
    (scan ? file.startsWith("-") : file.startsWith("--") && !file.endsWith(".lean"))
  ) {
    console.error(
      "Usage: prose <file.lean>" +
        (native ? "\n       prose --lean <file.lean>" : "") +
        "\n       prose coverage [--json] <project-root|file.lean>",
    )
    process.exitCode = 2
    return
  }
  try {
    if (scan) {
      const report = await coverage(file)
      process.stdout.write(json ? `${JSON.stringify(report, null, 2)}\n` : coverageText(report))
      if (!report.complete) process.exitCode = 1
      return
    }
    const render = lean ? native : fileToMarkdown
    if (!render)
      throw Error("--lean requires the Prose source checkout and a built Lean extractor.")
    process.stdout.write(await render(file))
  } catch (error) {
    console.error("prose:", error instanceof Error ? error.message : error)
    process.exitCode = 1
  }
}

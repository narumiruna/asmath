import { readFile } from "node:fs/promises"
import { resolve } from "node:path"
import { createDocument, type DocumentState } from "./document.ts"
import type { Block } from "./paper.ts"
import { projectFile, projectRoot } from "./project.ts"

const titles: Record<string, string> = {
  def: "Definition",
  abbrev: "Abbreviation",
  expr: "Expression",
  def_wanted: "Definition needed",
  proof_wanted: "Proof needed",
}

function codeSpan(name: string) {
  let width = 1
  for (const [ticks] of name.matchAll(/`+/g)) width = Math.max(width, ticks.length + 1)
  const fence = "`".repeat(width)
  return `${fence}${name}${fence}`
}

function markdown(block: Block) {
  if ("display" in block) return `$$\n${block.display}\n$$`
  if ("missing" in block) return `*Translation gap at line ${block.missing}.*`
  return block.paragraph.map((run) => (typeof run === "string" ? run : `$${run.math}$`)).join("")
}

/** Check one trusted Lean file and render its Paper article without starting a preview server. */
export async function fileToMarkdown(input: string): Promise<string> {
  const path = resolve(input)
  const cwd = projectRoot(path)
  const file = await projectFile(cwd, path)
  const code = await readFile(file.path, "utf8")
  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(cwd, (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  try {
    doc.show({ ...file, code }, true)
    const state = await ready.promise
    if (state.status !== "checked")
      throw Error(`Could not check ${input} with Lean: ${state.error}`)
    const errors = state.diagnostics.filter((d) => d.severity === 1)
    if (errors.length) {
      throw Error(errors.map((d) => `${input}:${d.line + 1}: ${d.message}`).join("\n"))
    }

    const parts: string[] = []
    for (const index of state.labels.keys()) {
      const entry = await doc.entry(state.version, index)
      if (!entry) throw Error(`Could not read ${state.labels[index]}.`)
      const { kind, name, paragraphs, assumptions, display } = entry
      const title = titles[kind] ?? kind[0].toUpperCase() + kind.slice(1)
      parts.push(name ? `## ${title} ${codeSpan(name)}` : `## ${title}`)
      if (paragraphs) {
        if (paragraphs.length) parts.push(...paragraphs.map(markdown))
        else parts.push("*Declaration unavailable.*")
      } else {
        if (entry.doc) parts.push(entry.doc)
        if (assumptions.length) parts.push(`Let ${assumptions.map((a) => `$${a}$`).join(", ")}.`)
        if (display?.includes("K_{") && entry.signature.includes("secondOrderCone")) {
          parts.push(
            String.raw`Define the second-order cone by $K_{E} = \{(t,u)\in\mathbb R\times E\mid \lVert u\rVert\le t\}$ for a real inner product space $E$.`,
          )
        }
        if (display?.includes("\\Pi_{")) {
          parts.push(String.raw`Let $\Pi_{K}$ denote the metric projection onto $K$.`)
        }
        parts.push(display ? markdown({ display }) : "*Declaration unavailable.*")
      }

      const proof = await doc.paper(state.version, index)
      if (!proof) continue
      parts.push("**Proof.**", ...proof.blocks.map(markdown))
      if (proof.reason) parts.push(`*${proof.reason}*`)
    }
    return parts.length ? `${parts.join("\n\n")}\n` : ""
  } finally {
    doc.close()
  }
}

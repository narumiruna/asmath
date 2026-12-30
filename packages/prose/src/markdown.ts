import { readFile } from "node:fs/promises"
import { resolve } from "node:path"
import { createDocument, type DocumentState } from "./document.ts"
import { extractTheorems, renderConclusion, renderProof } from "./ir.ts"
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

async function readSource(input: string) {
  const path = resolve(input)
  const cwd = projectRoot(path)
  const file = await projectFile(cwd, path)
  return { cwd, file, code: await readFile(file.path, "utf8") }
}

// Quoted Lean identifiers can contain Markdown syntax, even in a proof step.
function plainText(text: string) {
  return text.replace(/[\r\n]+/g, " ").replace(/[\\`*_[\]~$|]|[<&](?=\S)/g, "\\$&")
}

/** Check one trusted file with the native Lean extractor, without starting the language server. */
export async function leanFileToMarkdown(input: string): Promise<string> {
  const { cwd, file, code } = await readSource(input)
  const rows = extractTheorems(code, file.path, cwd)
  if (!rows.length) return "*No theorems with source locations to translate.*\n"

  const parts = ["*Theorems only. Definitions and examples are not included.*"]
  const gaps: string[] = []
  const unfinished = "*Incomplete theorem or local dependency.*"
  for (const { conclusion, incomplete } of rows) {
    const name = codeSpan(conclusion.name.replace(/[\r\n]+/g, " "))
    const statement = renderConclusion(conclusion)
    if (!statement) {
      gaps.push(`- ${name}${incomplete ? ` — ${unfinished}` : ""}`)
      continue
    }
    parts.push(`## Theorem ${name}`)
    const prefix = "binders" in conclusion ? "" : "**Conclusion only** (hypotheses not shown): "
    parts.push(prefix + plainText(statement))
    if (incomplete) parts.push(unfinished)
    else {
      const proof = renderProof(conclusion)
      parts.push(proof ? `**Proof.** ${plainText(proof)}` : "*Proof not translated.*")
    }
  }
  if (gaps.length) parts.push("## Untranslated theorems", gaps.join("\n"))
  return `${parts.join("\n\n")}\n`
}

/** Check one trusted Lean file and render its Paper article without starting a preview server. */
export async function fileToMarkdown(input: string): Promise<string> {
  const { cwd, file, code } = await readSource(input)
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
        if (entry.doc) parts.push(plainText(entry.doc))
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

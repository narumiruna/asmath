import assert from "node:assert/strict"
import { writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { parseArgs } from "node:util"
import { renderCard, renderManuscript } from "@narumitw/prose/cards"
import { createDocument, type DocumentState } from "@narumitw/prose/document"
import {
  type Manifest,
  merge,
  modifiedModules,
  openRun,
  pin,
  readShard,
  type SourceFile,
  source,
  verify,
  writeShard,
} from "./corpus.ts"
import { Element, installHeadlessDOM } from "./headless.ts"
import { align, type Inventory, inventory } from "./inventory.ts"

type Document = ReturnType<typeof createDocument>
type Article = NonNullable<Awaited<ReturnType<Document["entry"]>>>
type Proof = Awaited<ReturnType<Document["paper"]>>

function render(entry: Article, proof: Proof, number: number) {
  const card = new Element("article")
  const section = renderCard(card, entry, number, "", () => {})
  if (section && proof)
    renderManuscript(section, entry, { blocks: proof.blocks, reason: proof.reason }, () => {})
  const body = card.querySelector(".paper")
  assert(body, "Card did not contain the article")
  const issues: string[] = []
  if (!entry.paragraphs?.length) issues.push("statement: no paragraphs")
  if (entry.hasProof && (!section || !proof?.blocks.length || proof.reason))
    issues.push(`proof: ${proof?.reason || "no explanation"}`)
  for (const [stage, blocks] of [
    ["statement", entry.paragraphs],
    ["proof", proof?.blocks],
  ] as const) {
    for (const block of blocks ?? [])
      if ("missing" in block) issues.push(`${stage}: gap at ${block.missing}:${block.character}`)
  }
  if (body.querySelector("code, pre")) issues.push("render: source or KaTeX fallback")
  if (body.querySelector(".gap")) issues.push("render: gap")
  const completeMark = !!body.querySelector(".qed")
  if (completeMark && (issues.length || !entry.hasProof))
    issues.push("render: unexpected completion mark")
  return { text: body.textContent, completeMark, issues }
}

export async function articles(doc: Document, state: DocumentState, errors: string[]) {
  const rows = []
  for (const i of state.labels.keys()) {
    const entry = await doc.entry(state.version, i)
    assert(entry, `Missing entry ${i}`)
    const proof = entry.hasProof ? await doc.paper(state.version, i) : undefined
    if (proof?.queryFailed) errors.push(`proof: ${state.labels[i]}: ${proof.reason}`)
    const { kind, name, namespace, position, end, paragraphs, hasProof, steps } = entry
    rows.push({
      kind,
      name,
      namespace,
      position,
      end,
      paragraphs,
      hasProof,
      steps,
      proof,
      ...render(entry, proof, state.numbers?.[i] ?? 0),
    })
  }
  // Optional hovers can fall back to source text in the preview. Do not cache
  // that fallback as a successful collection when the underlying RPC failed.
  if (doc.hadQueryFailure && !errors.length) errors.push("Lean query failed during collection")
  return rows
}

export async function replay(m: Manifest, file: SourceFile) {
  const start = performance.now()
  const errors: string[] = []
  const path = join(m.root, file.path)
  const code = source(m, file)
  let independent: Inventory
  try {
    independent = inventory(code, path, m.project)
    errors.push(...independent.errors)
  } catch (e) {
    // Failed setup must not start a second Lean session with different settings.
    return {
      errors: [`inventory: ${String(e)}`],
      issues: [],
      commands: [],
      imports: [],
      pairs: [],
      rows: [],
      ms: performance.now() - start,
    }
  }
  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(m.project, (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  let rows: Awaited<ReturnType<typeof articles>> = []
  let timer: NodeJS.Timeout | undefined
  try {
    doc.show({ name: file.path, code, path }, true)
    const checked = await ready.promise
    if (checked.status !== "checked") errors.push(`check: ${checked.status} ${checked.error}`)
    for (const d of checked.diagnostics)
      if (d.severity === 1) errors.push(`check: L${d.line + 1} ${d.message}`)
    rows = await Promise.race([
      articles(doc, checked, errors),
      new Promise<never>((_, reject) => {
        timer = setTimeout(() => reject(new Error("File replay timed out")), 300_000)
      }),
    ])
  } catch (e) {
    errors.push(`article: ${String(e)}`)
  } finally {
    clearTimeout(timer)
    doc.close()
  }
  const { pairs, issues } = align(independent.commands, rows)
  for (const [index, items] of pairs.entries())
    for (const item of items) {
      if (item.row === null) continue
      const row = rows[item.row]
      if (item.proof && !row.hasProof) row.issues.push("proof: not recognized")
      if (item.proof === false && row.hasProof) row.issues.push("proof: unexpected obligation")
      if (independent.commands[index].sorry && row.completeMark)
        row.issues.push("proof: source is incomplete")
    }
  return {
    errors,
    issues,
    commands: independent.commands,
    imports: m.diagnostic ? (independent.imports ?? []) : [],
    pairs,
    rows,
    ms: performance.now() - start,
  }
}

type Result = Awaited<ReturnType<typeof replay>>

function report(dir: string, m: Manifest) {
  const counts = {
    files: 0,
    failed: 0,
    commands: 0,
    alignmentIssues: 0,
    rows: 0,
    rowsWithIssues: 0,
    unreviewed: 0,
  }
  for (const { result: r } of merge<Result>(dir, m)) {
    counts.files++
    if (r.errors.length) counts.failed++
    counts.commands += r.commands.length
    counts.alignmentIssues += r.issues.length
    counts.rows += r.rows.length
    counts.rowsWithIssues += r.rows.filter((row) => row.issues.length).length
    counts.unreviewed += r.rows.length
  }
  return { id: m.id, head: m.head, diagnostic: m.diagnostic, ...counts }
}

async function run() {
  const {
    values,
    positionals: [repo, output, ...subset],
  } = parseArgs({
    allowPositionals: true,
    options: { project: { type: "string" }, shard: { type: "string" }, merge: { type: "boolean" } },
  })
  assert(repo && output, "Expected REPO OUTPUT [FILE ...]")
  assert(!(values.shard && values.merge), "Merge is a separate operation")
  const dir = resolve(output)
  const m = pin(repo, subset, values.project)
  const spec = /^([1-9]\d*)\/([1-9]\d*)$/.exec(values.shard ?? "1/1")
  assert(
    spec && +spec[1] <= +spec[2] && +spec[2] <= m.files.length,
    "Expected --shard N/COUNT, starting at 1",
  )
  openRun(dir, m)
  installHeadlessDOM()
  const before = modifiedModules(m)
  const imports = new Set<string>()
  function validate(atStart: string[] = []) {
    try {
      verify(m, imports, [...before, ...atStart])
    } catch (e) {
      writeFileSync(join(dir, "INVALID"), "Inputs changed; do not reuse this run.\n", {
        flag: "wx",
      })
      throw e
    }
  }
  for (const [i, file] of m.files.entries()) {
    if (i % +spec[2] !== +spec[1] - 1) continue
    const old = readShard<Result>(dir, m, file)
    if (values.merge || (old && !old.errors.length)) {
      for (const name of old?.imports ?? []) imports.add(name)
      continue
    }
    const atStart = modifiedModules(m)
    const result = await replay(m, file)
    for (const name of result.imports) imports.add(name)
    // No partial or interrupted run may publish a mixed-version result.
    validate(atStart)
    writeShard(dir, m, file, result)
    console.error(
      `${file.path}: ${result.rows.length} rows, ${result.errors.length} errors, ${Math.round(result.ms)} ms`,
    )
    if (result.errors.length) process.exitCode = 1
  }
  validate()
  if (!values.shard) {
    const summary = report(dir, m)
    console.log(JSON.stringify(summary))
    if (summary.failed || summary.alignmentIssues || summary.rowsWithIssues) process.exitCode = 1
  }
}

if (import.meta.main) await run()

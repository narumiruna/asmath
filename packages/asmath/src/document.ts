import { join } from "node:path"
import { type Diagnostic, LeanClient } from "./lean.ts"
import { formula, typeset } from "./math.ts"
import { type Block, compose } from "./paper.ts"
import { type Declaration, parseSource } from "./source.ts"
import { statementBlocks } from "./statements.ts"
import { traceProof } from "./trace.ts"

export { projectFile } from "./project.ts"

function targets(goals: string[] | null) {
  return (
    goals?.map((raw) => {
      const turnstile = raw.indexOf("⊢")
      const target = raw.slice(turnstile + 1).trim()
      return { raw, target, display: formula(target) }
    }) ?? null
  )
}

export type PreviewSource = { name: string; code: string; path?: string }
type DisplaySource = PreviewSource & { watching?: boolean; error?: string }

export type DocumentState = {
  version: number
  name: string
  watching: boolean
  status: "idle" | "preview" | "checking" | "checked" | "unavailable"
  error: string
  diagnostics: Diagnostic[]
  labels: string[]
}

/** One source at a time. A stale or unavailable query returns undefined. */
export function createDocument(cwd: string, publish: (state: DocumentState) => void) {
  type Manuscript = { blocks: Block[]; reason?: string }
  const manuscripts = new WeakMap<Declaration, Promise<Manuscript>>()
  let closed = false
  let lean: LeanClient | undefined
  let timer: NodeJS.Timeout | undefined
  let current: DisplaySource = { name: "", code: "" }
  let entries: Declaration[] = []
  let state: DocumentState = {
    version: 0,
    name: "",
    watching: false,
    status: "idle",
    error: "",
    diagnostics: [],
    labels: [],
  }

  async function analyze(version: number) {
    try {
      lean ??= new LeanClient(cwd)
      const diagnostics = await lean.check(
        current.path ?? join(cwd, "AsMath.lean"),
        current.code,
        version,
      )
      if (version !== state.version) return
      state = { ...state, diagnostics, status: "checked" }
    } catch (error) {
      if (version !== state.version) return
      lean?.close()
      lean = undefined
      state = { ...state, status: "unavailable", error: String(error) }
    }
    publish(state)
  }

  function show(source: DisplaySource, check = source.watching && !source.error) {
    if (closed) return
    const { name, code, path, watching = false, error = "" } = source
    if (
      !check &&
      current.code === code &&
      current.path === path &&
      state.name === name &&
      state.watching === watching &&
      state.error === error
    )
      return
    clearTimeout(timer)
    current = { name, code, path, watching, error }
    entries = parseSource(code)
    const version = state.version + 1
    state = {
      version,
      name,
      watching,
      status: error ? "unavailable" : check ? "checking" : code ? "preview" : "idle",
      error,
      diagnostics: [],
      labels: entries.map((d) => d.name || `${d.kind} · L${d.position.line + 1}`),
    }
    if (check) timer = setTimeout(() => void analyze(version), 250)
    publish(state)
  }

  async function entry(version: number, index: number) {
    const d = entries[index]
    if (!d || version !== state.version) return
    const hover =
      state.status === "checked" && d.name
        ? await lean?.hover(d.position, version).catch(() => null)
        : null
    if (version !== state.version) return
    const paragraphs = statementBlocks(d, hover)
    return {
      ...d,
      ...typeset(d, hover),
      ...(paragraphs && { paragraphs }),
      hover: hover
        ?.split("```")[1]
        ?.replace(/^lean\s*/, "")
        .trim(),
    }
  }

  async function paper(version: number, index: number): Promise<Manuscript | undefined> {
    const d = entries[index]
    if (
      !d ||
      version !== state.version ||
      !lean ||
      state.status !== "checked" ||
      !["theorem", "lemma", "example"].includes(d.kind)
    )
      return
    const end = (d.bodyStart ?? d.position).line + d.body.split("\n").length
    const incomplete =
      /\b(?:sorry|admit)\b/.test(d.body) ||
      state.diagnostics.some(
        (diag) =>
          diag.line >= d.position.line &&
          diag.line < end &&
          /\b(?:sorry|admit)\b/.test(diag.message),
      )
    if (state.diagnostics.some((diag) => diag.severity === 1))
      return { blocks: [], reason: "Fix the Lean errors in this file to see the proof." }
    if (incomplete)
      return {
        blocks: [],
        reason: "This proof is incomplete. Finish it in Lean to see the full proof here.",
      }
    let pending = manuscripts.get(d)
    if (!pending) {
      let at = d.bodyStart ?? d.position
      pending = traceProof(d, lean, version, (position) => {
        at = position
      }).then((trace) => {
        const blocks = compose(trace, d)
        if (blocks.length) return { blocks }
        return {
          blocks,
          reason: `Lean could not supply a proof trace at line ${at.line + 1}. See Proof Steps or the Lean source.`,
        }
      })
      manuscripts.set(d, pending)
      pending.catch(() => manuscripts.delete(d))
    }
    try {
      const result = await pending
      if (version === state.version) return result
    } catch {
      if (version === state.version)
        return { blocks: [], reason: "The Lean proof query failed. Check the source again." }
    }
  }

  async function goals(version: number, index: number, n: number) {
    const step = entries[index]?.steps[n]
    if (!step || version !== state.version || !lean || state.status !== "checked") return
    const [before, after] = await Promise.all([
      lean.goals(step.start, version),
      lean.goals(step.end, version),
    ])
    if (version === state.version) return { before: targets(before), after: targets(after) }
  }

  return {
    get state() {
      return state
    },
    show,
    entry,
    paper,
    goals,
    declarationAt(line: number) {
      return entries.findLastIndex((d) => d.position.line <= line)
    },
    position(index: number, step?: number) {
      const d = entries[index]
      return step === undefined ? d?.position : d?.steps[step]?.start
    },
    check() {
      if (closed || !current.code.trim()) return false
      show(current, true)
      return true
    },
    close() {
      closed = true
      clearTimeout(timer)
      state = { ...state, version: state.version + 1 }
      entries = []
      lean?.close()
    },
  }
}

import { join } from "node:path"
import { type Diagnostic, LeanClient } from "./lean.ts"
import { lexiconFor, resolveImports } from "./lexicon.ts"
import { formula, typeset } from "./math.ts"
import { expectedProof, hasProof, idempotence, idempotenceProof } from "./obligation.ts"
import { type Block, compose } from "./paper.ts"
import { projectRoot } from "./project.ts"
import { bindReadings, type Readings } from "./reading-uses.ts"
import { asClaim, type Declaration, parseSource } from "./source.ts"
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
  numbers?: number[]
  changedIndex?: number
}

/** One source at a time. A stale or unavailable query returns undefined. */
export function createDocument(cwd: string, publish: (state: DocumentState) => void) {
  type Manuscript = { blocks: Block[]; reason?: string; queryFailed?: true }
  const manuscripts = new WeakMap<Declaration, Promise<Manuscript>>()
  const inspections = new WeakMap<Declaration, ReturnType<typeof checked>>()
  let closed = false
  let lean: LeanClient | undefined
  let timer: NodeJS.Timeout | undefined
  let current: DisplaySource = { name: "", code: "" }
  let entries: Declaration[] = []
  let readings = new Map<Declaration, Readings>()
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
      const annotated = entries.some(
        (d) => (d.kind === "def" || d.kind === "abbrev") && d.docstring?.raw.includes("Prose:"),
      )
      const path = current.path ?? join(cwd, "Prose.lean")
      const root = projectRoot(path, cwd)
      const lexicon = root ? lexiconFor(root, current.code, entries) : []
      const observe = annotated || lexicon.length > 0
      if (!lean || lean.observeReadings !== observe) {
        lean?.close()
        lean = new LeanClient(cwd, observe)
      }
      const names = new Set(lexicon.flatMap((pkg) => pkg.declarations.map((d) => d.name)))
      const diagnostics = await lean.check(path, current.code, version, [...names])
      if (version !== state.version) return
      if (observe && !diagnostics.some((d) => d.severity === 1)) {
        const facts = lean.readings(version)
        if (facts)
          readings = bindReadings(
            current.code,
            entries,
            facts,
            root ? resolveImports(root, lexicon, facts) : undefined,
          )
      }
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
    const previous = current.path === path && current.name === name ? entries : undefined
    current = { name, code, path, watching, error }
    entries = parseSource(code)
    readings.clear()
    const counts = new Map<string, number>()
    const numbers = entries.map(({ kind }) => {
      const number = (counts.get(kind) ?? 0) + 1
      counts.set(kind, number)
      return number
    })
    const changedIndex = previous
      ? entries.findIndex(
          (d, i) =>
            d.code !== previous[i]?.code || d.docstring?.raw !== previous[i]?.docstring?.raw,
        )
      : -1
    const version = state.version + 1
    state = {
      version,
      name,
      watching,
      status: error ? "unavailable" : check ? "checking" : code ? "preview" : "idle",
      error,
      diagnostics: [],
      labels: entries.map((d) => d.name || `${d.kind} · L${d.position.line + 1}`),
      numbers,
      ...(changedIndex >= 0 && { changedIndex }),
    }
    if (check) timer = setTimeout(() => void analyze(version), 250)
    publish(state)
  }

  function inspect(d: Declaration, version: number) {
    if (state.status !== "checked" || !lean)
      return { hover: null, proof: expectedProof(d), law: undefined }
    let pending = inspections.get(d)
    if (!pending) {
      pending = checked(d, version, lean)
      inspections.set(d, pending)
    }
    return pending
  }

  async function checked(d: Declaration, version: number, lean: LeanClient) {
    const [hover, proof] = await Promise.all([
      d.name ? lean.hover(d.position, version).catch(() => null) : null,
      hasProof(d, lean, version).catch(() => expectedProof(d)),
    ])
    const law = proof
      ? await idempotence(d, hover, lean, version).catch(() => undefined)
      : undefined
    return { hover, proof, law }
  }

  async function entry(version: number, index: number) {
    const d = entries[index]
    if (!d || version !== state.version) return
    const { hover, proof, law } = await inspect(d, version)
    if (version !== state.version) return
    const claim = proof && !expectedProof(d) ? asClaim(d) : d
    const original = law?.paragraphs ?? statementBlocks(claim, hover)
    const gap = original?.some((block) => "missing" in block)
    const reading = law || gap ? undefined : readings.get(d)
    const paragraphs = (reading && statementBlocks(claim, hover, reading)) ?? original
    return {
      ...d,
      hasProof: proof,
      statementReady: !!original?.length && !gap,
      ...typeset(claim, hover),
      ...(paragraphs && { paragraphs }),
      hover: hover
        ?.split("```")[1]
        ?.replace(/^lean\s*/, "")
        .trim(),
    }
  }

  async function paper(version: number, index: number): Promise<Manuscript | undefined> {
    const d = entries[index]
    if (!d || version !== state.version || !lean || state.status !== "checked") return
    const { proof, law } =
      d.kind === "theorem" || d.kind === "lemma"
        ? { proof: true, law: undefined }
        : await inspect(d, version)
    if (version !== state.version || !proof) return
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
    if (d.kind === "instance" && !law && !/^by\b/.test(d.body))
      return { blocks: [], reason: "The proof of this instance is not yet supported." }
    let pending = manuscripts.get(d)
    if (!pending) {
      let at = d.bodyStart ?? d.position
      pending = traceProof(d, lean, version, (position) => {
        at = position
      }).then((trace) => {
        const blocks = law ? idempotenceProof(law, trace) : compose(trace, d)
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
        return {
          blocks: [],
          queryFailed: true,
          reason: "The Lean proof query failed. Check the source again.",
        }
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
    get hadQueryFailure() {
      return !closed && state.status === "checked" && !!lean?.hadQueryFailure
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
      readings.clear()
      lean?.close()
    },
  }
}

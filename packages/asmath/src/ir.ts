import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync } from "node:fs"
import { resolve } from "node:path"
import { extractorPath } from "./extractor.ts"
import { type FileOptions, fileOptions } from "./file-options.ts"
import { type Arithmetic, decodeArithmetic, renderArithmetic } from "./ir-arithmetic.ts"
import {
  boundProof,
  boundStatement,
  decodeBound,
  decodeExtremumBound,
  type ExtremumBound,
  extremumProof,
  extremumStatement,
  type OrderBound,
} from "./ir-bound.ts"
import { casesProof, casesStatement, decodeCases, type ExtremumCases } from "./ir-cases.ts"
import {
  comparisonProof,
  comparisonStatement,
  decodeComparison,
  type ExtremumComparison,
} from "./ir-comparison.ts"
import {
  decodeDistribution,
  distributionProof,
  distributionStatement,
  type ExtremumDistribution,
} from "./ir-distribution.ts"
import {
  decodeErrorBound,
  type ErrorBound,
  errorBoundProof,
  errorBoundStatement,
} from "./ir-error-bound.ts"
import {
  decodeIdempotence,
  idempotenceProof,
  idempotenceStatement,
  type OrderIdempotence,
} from "./ir-idempotence.ts"
import { decodeMap, type ExtremumMap, mapProof, mapStatement } from "./ir-map.ts"
import {
  decodeMinimum,
  type MinimumEquality,
  minimumProof,
  minimumStatement,
} from "./ir-minimum.ts"
import {
  decodeMonotonicity,
  type ExtremumMonotonicity,
  monotonicityProof,
  monotonicityStatement,
} from "./ir-monotonicity.ts"
import {
  decodeRearrangement,
  type ExtremumRearrangement,
  rearrangementProof,
  rearrangementStatement,
} from "./ir-rearrangement.ts"
import {
  expression,
  type Hypothesis,
  inequality,
  type Operand,
  type Pair,
  pair,
} from "./ir-terms.ts"
import type { Position } from "./lean.ts"

const kinds = ["leastUpperBound", "greatestLowerBound", "meetEqBot", "disjoint"] as const

type Premise = Hypothesis | { args: Pair; proof: Step }
type Step =
  | { rule: "transitivity" | "addBoth"; premises: [Premise, Premise] }
  | { rule: "addLeft" | "addRight"; premises: [Premise] }
  | { rule: "reference"; theorem: string; premises: [Premise] }
  | Arithmetic<Premise>
type Proof = Step | { rule: "assumption"; premises: [Hypothesis] }

type Conclusion = { name: string } & (
  | MinimumEquality
  | OrderIdempotence
  | OrderBound
  | ExtremumBound
  | ExtremumMonotonicity
  | ExtremumComparison
  | ExtremumDistribution
  | ExtremumCases
  | ExtremumRearrangement
  | ExtremumMap
  | ErrorBound
  | { kind: (typeof kinds)[number]; args: [string, string] }
  | { kind: "le"; args: Pair; proof?: Proof }
  | { kind: "unsupported"; args: [] }
)

function summands(value: Operand) {
  assert(typeof value === "object" && "add" in value)
  return value.add
}

function decodePremise(value: unknown, spend: () => void): Premise {
  assert(value && typeof value === "object" && "args" in value)
  const args = pair(value.args)
  if ("proof" in value) {
    assert(!("name" in value))
    const proof = decodeProof(value.proof, args, spend)
    assert(proof.rule !== "assumption")
    return { args, proof }
  }
  assert("name" in value && typeof value.name === "string")
  return { name: value.name, args }
}

function decodeProof(value: unknown, goal: Pair, spend: () => void): Proof {
  assert(value && typeof value === "object" && "rule" in value)
  const { rule } = value
  const premise = (v: unknown) => decodePremise(v, spend)
  if (rule !== "assumption") spend()
  if (rule === "sumContradiction") {
    assert("certificate" in value && !("premises" in value))
    return decodeArithmetic(value.certificate, goal, premise, spend)
  }
  assert("premises" in value && Array.isArray(value.premises))
  const { premises } = value
  if (rule === "assumption") {
    assert.equal(premises.length, 1)
    const fact = premise(premises[0])
    assert("name" in fact)
    assert.deepEqual(fact.args, goal)
    return { rule, premises: [fact] }
  }
  if (rule === "reference") {
    assert("theorem" in value && typeof value.theorem === "string" && value.theorem.length > 0)
    assert.equal(premises.length, 1)
    const body = premise(premises[0])
    assert.deepEqual(body.args, goal)
    return { rule, theorem: value.theorem, premises: [body] }
  }
  if (rule === "addLeft" || rule === "addRight") {
    assert.equal(premises.length, 1)
    const fact = premise(premises[0])
    const [left, right] = goal.map(summands)
    const fixed = rule === "addLeft" ? 0 : 1
    assert.deepEqual(left[fixed], right[fixed])
    assert.deepEqual([left[1 - fixed], right[1 - fixed]], fact.args)
    return { rule, premises: [fact] }
  }
  assert(rule === "transitivity" || rule === "addBoth")
  assert.equal(premises.length, 2)
  const [first, second] = premises.map(premise)
  if (rule === "addBoth") {
    assert.deepEqual(goal.map(summands), [
      [first.args[0], second.args[0]],
      [first.args[1], second.args[1]],
    ])
  } else {
    assert.deepEqual(first.args[1], second.args[0])
    assert.deepEqual([first.args[0], second.args[1]], goal)
  }
  return { rule, premises: [first, second] }
}

function conclusions(rows: unknown): Conclusion[] {
  assert(Array.isArray(rows))
  return rows.map((row) => {
    const { name, kind, args, proof } = row
    if (kind === "minimumEquality") return decodeMinimum(row)
    if (kind === "orderIdempotence") return decodeIdempotence(row)
    if (kind === "orderBound") return decodeBound(row)
    if (kind === "extremumBound") return decodeExtremumBound(row)
    if (kind === "extremumMonotonicity") return decodeMonotonicity(row)
    if (kind === "extremumComparison") return decodeComparison(row)
    if (kind === "extremumDistribution") return decodeDistribution(row)
    if (kind === "extremumCases") return decodeCases(row)
    if (kind === "extremumRearrangement") return decodeRearrangement(row)
    if (kind === "extremumMap") return decodeMap(row)
    if (kind === "errorBound") return decodeErrorBound(row)
    assert(typeof name === "string" && Array.isArray(args))
    if (proof !== undefined) {
      assert.equal(kind, "le")
      const goal = pair(args)
      let remaining = 64
      const spend = () => assert(remaining-- > 0)
      return { name, kind, args: goal, proof: decodeProof(proof, goal, spend) }
    }
    if (kind === "unsupported") {
      assert.equal(args.length, 0)
      return { name, kind, args: [] }
    }
    if (kind === "le") return { name, kind, args: pair(args) }
    assert(kinds.includes(kind) && args.length === 2 && args.every((v) => typeof v === "string"))
    return { name, kind, args: [args[0], args[1]] }
  })
}

export function decodeConclusions(json: string): Conclusion[] {
  return conclusions(JSON.parse(json))
}

// Both the Lake project and the source must be trusted.
function builtExtractor() {
  const exe = extractorPath(resolve(import.meta.dirname, "../../asmath-lean"))
  if (!existsSync(exe)) {
    throw Error("Build the Lean extractor first: (cd packages/asmath-lean && lake build)")
  }
  return exe
}

function run(exe: string, input: string, project: string, ...args: string[]) {
  return execFileSync("lake", ["env", exe, ...args], {
    cwd: project,
    input,
    encoding: "utf8",
    timeout: 120_000,
    maxBuffer: 64 << 20,
    stdio: "pipe",
  })
}

export function extractConclusions(input: string, project: string) {
  return decodeConclusions(run(builtExtractor(), input, project))
}

function position(p: Position) {
  assert(Number.isSafeInteger(p.line) && p.line >= 0)
  assert(Number.isSafeInteger(p.character) && p.character >= 0)
  return { line: p.line, character: p.character }
}

export function decodeFile(json: string, file: string, request: string, expectedModule?: string) {
  const data = JSON.parse(json)
  assert.equal(data.schema, 2, "Unsupported IR version")
  assert.equal(data.file, file, "Wrong source file")
  assert.equal(data.request, request, "Stale IR response")
  assert(typeof data.module === "string" && data.module.length > 0)
  if (expectedModule !== undefined) assert.equal(data.module, expectedModule, "Wrong source module")
  const raw: unknown = data.rows
  assert(Array.isArray(raw))
  const results = conclusions(raw.map((row) => row.conclusion))
  const rows = results.map((conclusion, i) => {
    const { selection, incomplete } = raw[i]
    assert(typeof incomplete === "boolean", "Missing proof status")
    if (incomplete) assert(!("proof" in raw[i].conclusion), "Proof for incomplete declaration")
    const start = position(selection.start)
    const end = position(selection.end)
    assert(start.line < end.line || (start.line === end.line && start.character < end.character))
    return { selection: { start, end }, conclusion, incomplete }
  })
  const { frontendMs, analysisMs } = data
  for (const ms of [frontendMs, analysisMs]) assert(Number.isSafeInteger(ms) && ms >= 0)
  return {
    module: data.module as string,
    rows,
    frontendMs: Number(frontendMs),
    analysisMs: Number(analysisMs),
  }
}

function runFile(
  input: string,
  file: string,
  project: string,
  {
    expectedModule,
    setup,
    theoremsOnly,
  }: {
    expectedModule?: string
    setup?: FileOptions
    theoremsOnly?: boolean
  },
) {
  const path = resolve(project, file)
  const request = createHash("sha256").update(input).digest("hex")
  const start = performance.now()
  const exe = builtExtractor()
  const options = setup ?? fileOptions(path, project)
  if (options.module && expectedModule)
    assert.equal(options.module, expectedModule, "Wrong source module")
  const args = theoremsOnly ? ["--theorems"] : []
  const json = run(exe, input, project, ...options.args, ...args, path, request)
  const received = performance.now()
  const result = decodeFile(json, path, request, expectedModule ?? options.module)
  return { ...result, request, elapsedMs: received - start, decodeMs: performance.now() - received }
}

export function extractFile(
  input: string,
  file: string,
  project: string,
  expectedModule?: string,
  setup?: FileOptions,
) {
  return runFile(input, file, project, { expectedModule, setup })
}

export function extractTheorems(input: string, file: string, project: string) {
  try {
    return runFile(input, file, project, { theoremsOnly: true }).rows
  } catch (error) {
    if (error instanceof Error && "code" in error && error.code === "ENOENT") {
      throw Error("Could not start Lake. Check that lake is on your PATH.", { cause: error })
    }
    if (error instanceof Error && "stderr" in error && typeof error.stderr === "string") {
      const message = error.stderr.trim().replace(/^uncaught exception: /, "")
      if (message) throw Error(message, { cause: error })
    }
    throw error
  }
}

export function renderConclusion(row: Conclusion) {
  if (row.kind === "minimumEquality") return minimumStatement(row)
  if (row.kind === "orderIdempotence") return idempotenceStatement(row)
  if (row.kind === "orderBound") return boundStatement(row)
  if (row.kind === "extremumBound") return extremumStatement(row)
  if (row.kind === "extremumMonotonicity") return monotonicityStatement(row)
  if (row.kind === "extremumComparison") return comparisonStatement(row)
  if (row.kind === "extremumDistribution") return distributionStatement(row)
  if (row.kind === "extremumCases") return casesStatement(row)
  if (row.kind === "extremumRearrangement") return rearrangementStatement(row)
  if (row.kind === "extremumMap") return mapStatement(row)
  if (row.kind === "errorBound") return errorBoundStatement(row)
  if (row.kind === "unsupported") return undefined
  if (row.kind === "le") return inequality(row.args)
  const [left, right] = row.args
  switch (row.kind) {
    case "leastUpperBound":
      return `${right} is a least upper bound of ${left}.`
    case "greatestLowerBound":
      return `${right} is a greatest lower bound of ${left}.`
    case "meetEqBot":
      return `${left} ⊓ ${right} = ⊥`
    case "disjoint":
      return `Disjoint(${left}, ${right})`
  }
}

export function renderProof(row: Conclusion) {
  if (row.kind === "minimumEquality") return minimumProof(row)
  if (row.kind === "orderIdempotence") return idempotenceProof(row)
  if (row.kind === "orderBound") return boundProof(row)
  if (row.kind === "extremumBound") return extremumProof(row)
  if (row.kind === "extremumMonotonicity") return monotonicityProof(row)
  if (row.kind === "extremumComparison") return comparisonProof(row)
  if (row.kind === "extremumDistribution") return distributionProof(row)
  if (row.kind === "extremumCases") return casesProof(row)
  if (row.kind === "extremumRearrangement") return rearrangementProof(row)
  if (row.kind === "extremumMap") return mapProof(row)
  if (row.kind === "errorBound") return errorBoundProof(row)
  if (row.kind !== "le" || !row.proof) return undefined
  if (row.proof.rule === "assumption")
    return `The inequality ${renderConclusion(row)} is a hypothesis.`
  const root = row.proof
  const steps: string[] = []
  function explain(proof: Step, args: Pair) {
    if (proof.rule === "reference") {
      const [body] = proof.premises
      steps.push(`Expanding ${proof.theorem}:`)
      if ("proof" in body) explain(body.proof, args)
      else steps.push(`The inequality ${inequality(args)} is a hypothesis.`)
      return
    }
    for (const premise of proof.premises) {
      if ("proof" in premise) explain(premise.proof, premise.args)
    }
    const goal = inequality(args)
    if (proof.rule === "sumContradiction") {
      steps.push(renderArithmetic(proof, args))
      if (proof !== root) steps.push(`Thus ${goal}.`)
      return
    }
    const [first, second] = proof.premises.map((h) => inequality(h.args))
    const derived = proof.premises.some((h) => "proof" in h)
    if (proof.rule === "addLeft" || proof.rule === "addRight") {
      const k = summands(args[0])[proof.rule === "addLeft" ? 0 : 1]
      steps.push(
        `Adding ${expression(k)} to both sides${derived ? "" : ` of ${first}`} gives ${goal}.`,
      )
      return
    }
    if (proof.rule === "addBoth") {
      steps.push(`Adding ${first} and ${second} gives ${goal}.`)
      return
    }
    steps.push(
      derived
        ? `Combining ${first} with ${second}, we obtain ${goal}.`
        : `Since ${first} and ${second}, transitivity gives ${goal}.`,
    )
  }
  explain(row.proof, row.args)
  return steps.join(" ")
}

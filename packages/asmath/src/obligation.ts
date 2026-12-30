import type { LeanClient, Position } from "./lean.ts"
import { render } from "./math.ts"
import type { Block } from "./paper.ts"
import type { Declaration } from "./source.ts"
import type { Trace } from "./trace.ts"

function offset(start: Position, text: string, index: number) {
  const lines = text.slice(0, index).split("\n")
  return {
    line: start.line + lines.length - 1,
    character: lines[lines.length - 1].length + (lines.length === 1 ? start.character : 0),
  }
}

function same(a: Position, b: Position) {
  return a.line === b.line && a.character === b.character
}

export function expectedProof(d: Declaration) {
  return ["theorem", "lemma", "example"].includes(d.kind)
}

// A definition of a predicate has type Prop; it is not a proof. We want the
// type *of the declared result* to be Prop, not the type of its first token.
export async function hasProof(d: Declaration, client: LeanClient, version: number) {
  const start = d.conclusionStart
  const text = d.conclusion
  if (
    !start ||
    !text ||
    !d.body ||
    !["def", "abbrev", "instance", "opaque", "example"].includes(d.kind)
  )
    return expectedProof(d)
  const end = offset(start, text, text.length)
  const result = await client.termGoal(start, version)
  if (!result) return expectedProof(d)
  let unresolved = false
  if (same(result.range.start, start) && same(result.range.end, end)) {
    const type = result.goal.split("⊢ ").at(-1)?.trim()
    if (type === "Prop") return true
    if (type === "Type" || type?.startsWith("Type ")) return false
    unresolved = /^Sort \?u\.\d+$/.test(type ?? "")
  }
  // Lean can leave a whole ∀ at Sort ?u. Its exclusive end is outside the term.
  // For a prefix, the end can still identify the enclosing expression.
  const hover = await client.hoverInfo(unresolved ? start : result.range.end, version)
  if (hover?.range && same(hover.range.start, start) && same(hover.range.end, end)) {
    const value = hover.contents.value
    if (/^```lean\s+Prop\s+```/.test(value)) return true
    if (unresolved && /^```lean\s+Type(?: [^\n]+)?\s+```/.test(value)) return false
  }
  // A partial hover (for example, the first parenthesis) cannot classify the result.
  return expectedProof(d)
}

type Idempotence = { op: "min" | "max"; type: string; paragraphs: Block[] }

export async function idempotence(
  d: Declaration,
  hover: string | null,
  client: LeanClient,
  version: number,
): Promise<Idempotence | undefined> {
  if (d.kind !== "instance" || !d.conclusionStart || !d.bodyStart || !d.name) return
  const sig = d.conclusion?.match(
    /^Std\.IdempotentOp\s+\(α\s*:=\s*([\p{L}_][\p{L}\d_']*)\)\s+(min|max)$/u,
  )
  const field = d.body.match(/^idempotent\s*:=\s*(?=by\b)/)
  if (!sig || !field) return
  const type = sig[1]
  const op = sig[2] === "max" ? "max" : "min"
  const header = hover?.split("```")[1]?.trim().replace(/\s+/g, " ")
  if (!header?.endsWith(`[LinearOrder ${type}] : Std.IdempotentOp ${op}`)) return
  const pos = offset(d.conclusionStart, sig[0], sig[0].length - op.length)
  const name = await client.hover(pos, version)
  if (!name?.startsWith(`\`\`\`lean\n${op === "max" ? "Max.max" : "Min.min"}.{`)) return
  if (d.steps.length !== 1 || d.steps[0].text !== "simp") return
  const x = type === "x" ? "y" : "x"
  return {
    op,
    type,
    paragraphs: [
      {
        paragraph: [
          "In the linearly ordered set ",
          { math: render([type]) },
          ", taking the ",
          op === "max" ? "maximum" : "minimum",
          " of an element with itself returns that element.",
        ],
      },
      { display: `\\${op}\\{${x}, ${x}\\} = ${x} \\quad (${x} \\in ${render([type])}).` },
    ],
  }
}

export function idempotenceProof(law: Idempotence, trace: Trace[]): Block[] {
  const [step] = trace
  if (trace.length !== 1 || step.after.length || step.provenance?.target !== "goal") return []
  const { op, type } = law
  const variable = step.before.target.match(/^∀ \((\S+) : /)?.[1]
  if (
    !variable ||
    step.before.target !==
      `∀ (${variable} : ${type}), ${op} ${variable} ${variable} = ${variable}` ||
    ![...step.before.facts.values()].includes(`LinearOrder ${type}`)
  )
    return []
  const x = render([variable])
  return [
    {
      paragraph: [
        "By reflexivity, ",
        { math: `${x} \\le ${x}` },
        ". Therefore the ",
        op === "max" ? "maximum" : "minimum",
        " of the two equal arguments is ",
        { math: x },
        ".",
      ],
    },
  ]
}

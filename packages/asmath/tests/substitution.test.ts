import assert from "node:assert/strict"
import test from "node:test"
import katex from "katex"
import { typeset } from "../src/math.ts"
import { compose } from "../src/paper.ts"
import { parseSource } from "../src/source.ts"
import { statementBlocks } from "../src/statements.ts"
import { type Trace, traceProof } from "../src/trace.ts"

const formula = "f (U a) = f (V a)"

async function rewrite(direction = "", mode = "ok") {
  const [d] = parseSource(
    `lemma claim (a : Nat) (f : Nat → Nat) : ${formula} := by\n  rw [${direction}eq_sets a]`,
  )
  const [step] = d.steps
  const offset = step.text.indexOf("eq_sets")
  const pos = (i: number) => ({
    line: step.start.line,
    character: step.start.character + offset + i,
  })
  const context = "a : ℕ\nf : ℕ → ℕ\n⊢ "
  const trace = await traceProof(
    d,
    {
      async goals(p, version) {
        assert.equal(version, 3)
        return p === step.start
          ? [context + formula]
          : p === step.end
            ? []
            : [context + "f (V a) = f (V a)"]
      },
      async termGoal(p, version) {
        assert.deepEqual(p, pos(0))
        assert.equal(version, 3)
        const goal = direction ? "V a = U a" : "U a = V a"
        return {
          goal: context + goal,
          range: { start: pos(0), end: pos(mode === "short" ? 7 : 9) },
        }
      },
      async hoverInfo(p, version) {
        assert.equal(version, 3)
        if (p.character !== pos(0).character || mode === "missing") return null
        return {
          contents: {
            kind: "markdown",
            value: "```lean\nExample.eq_sets (a : ℕ) : U a = V a\n```",
          },
          range: { start: pos(0), end: pos(7) },
        }
      },
    },
    3,
  )
  return { d, trace }
}

test("substitution shows the supplied equality and the common operation in either direction", async () => {
  for (const direction of ["", "← "]) {
    const { d, trace } = await rewrite(direction)
    const blocks = compose(trace, d)
    assert.match(JSON.stringify(blocks), /Applying .*equal arguments/)
    assert.deepEqual(blocks[1], { display: "U a = V a." })
  }
})

test("a reflexive result cannot replace missing, truncated, swapped or stale evidence", async () => {
  for (const mode of [
    "short",
    "missing",
    "wrong domain",
    "different function",
    "stale source",
    "stale proof",
    "wrong range",
    "unclosed",
  ]) {
    const { d, trace } = await rewrite("", mode)
    const [t] = trace
    if (mode === "wrong domain") t.provenance!.application!.type = "U b = V b"
    if (mode === "different function") t.before.target = d.conclusion = "f (U a) = g (V a)"
    if (mode === "stale source") d.conclusion = "f (U b) = f (V b)"
    if (mode === "stale proof") t.step = { ...t.step, text: "rw [other a]" }
    if (mode === "wrong range") t.provenance!.application!.end = { ...t.step.end }
    if (mode === "unclosed") t.after = [t.before]
    assert.ok(
      compose(trace, d).some((b) => "missing" in b),
      mode,
    )
  }
})

async function localRewrite(binders: string[], eq: string, op: string, prefix = "", shadow = "") {
  const parameters = binders[0] === "f : ℕ → ℝ" ? "(f : ℕ → ℝ) (s : Set ℕ)" : "(f s : Nat)"
  const [a, b] = eq.split(" = ")
  const target = `${op} ${a} = ${op} ${b}`
  const context = [...binders, `h : ${eq}`]
  const d = parseSource(`${prefix}example (${context.join(") (")}) : ${target} := by rw [h]`).at(
    -1,
  )!
  const [step] = d.steps
  const goal = (s: string) => `${context.join("\n")}\n⊢ ${s}`
  const name = `Optimlib.${shadow}`
  const trace = await traceProof(
    d,
    {
      async goals(p) {
        if (p === step.end) return []
        return [goal(p === step.start ? target : `${op} ${b} = ${op} ${b}`)]
      },
      async termGoal(start) {
        const end = { ...start, character: start.character + 1 }
        return { goal: goal(eq), range: { start, end } }
      },
      async hoverInfo(start) {
        if (!shadow) return null
        const end = { ...start, character: start.character + name.length }
        return {
          contents: { value: `\`\`\`lean\n${name} ${parameters} : Nat\n\`\`\`` },
          range: { start, end },
        }
      },
    },
    1,
  )
  if (shadow)
    assert.deepEqual(
      trace[0].provenance?.symbols?.map((r) => r.name),
      [name, name],
    )
  return compose(trace, d)
}

test("taking images applies directly to an equality of sets", async () => {
  const blocks = await localRewrite(["S T : Set ℕ", "f : ℕ → ℕ"], "S = T", "f ''")
  assert.deepEqual(blocks[1], { display: "S = T." })
  assert.match(JSON.stringify(blocks), /Taking the image under .*"f"/)
})

for (const f of ["f", "f'"]) {
  test(`rewriting after a space character argument to ${f} is not a set image`, async () => {
    const binders = [`${f} : Char → Set Char → ℕ`, "s t : Set Char"]
    const blocks = await localRewrite(binders, "s = t", `${f} ' '`)
    assert.deepEqual(blocks.at(-1), {
      paragraph: [
        "Applying ",
        { math: `${f} \\text{' '}` },
        " to equal arguments gives equal results.",
      ],
    })
    assert.doesNotMatch(JSON.stringify(blocks), /\bimages?\b|same set of values|\\left\[/i)
  })
}

test("a supplied equality with a space argument does not display set images", async () => {
  const blocks = await localRewrite(
    ["f : Char → Set Char → ℕ", "s t : Set Char", "g : ℕ → ℕ"],
    "(f ' ' s) = (f ' ' t)",
    "g",
  )
  assert.match(JSON.stringify(blocks), /text\{' '\}.*text\{' '\}/)
  assert.doesNotMatch(JSON.stringify(blocks), /\\left\[/)
})

test("rewriting a genuine set image preserves the prime on the function", async () => {
  for (const type of ["Char → Char", "Char → Set Char → ℕ"]) {
    const blocks = await localRewrite([`f' : ${type}`, "s t : Set Char"], "s = t", "f' ''")
    assert.match(JSON.stringify(blocks), /Taking the image under .*"f'"/)
  }
})

test("two apostrophes alone do not establish a set image", async () => {
  const notation = `def stage (x y : Nat) := x + y
local infixl:80 " '' " => stage
`
  const [, d] = parseSource(
    `${notation}example (f a b : Nat) (h : a = b) : f '' a = f '' b := by rw [h]`,
  )
  for (const prefix of ["", notation]) {
    const blocks = await localRewrite(["f a b : ℕ"], "a = b", "f ''", prefix)
    assert.ok(blocks.some((b) => "missing" in b))
  }
  assert.equal(statementBlocks(d), undefined)
  assert.equal(typeset(d).display, null)
})

test("a local ↓∩ for addition cannot justify a restriction statement or proof", () => {
  const [d] = parseSource(`local infixl:80 " ↓∩ " => Nat.add
example (a b : Nat) : a ↓∩ b = a + b := by rfl`)
  assert.equal(d.conclusion, "a ↓∩ b = a + b")
  const facts = new Map(["a", "b"].map((name) => [name, "ℕ"]))
  const t: Trace = {
    step: d.steps[0],
    before: { branch: "", facts, target: d.conclusion },
    after: [],
    rewrites: [],
    terms: [],
  }
  assert.equal(statementBlocks(d), undefined)
  assert.equal(typeset(d).display, null)
  assert.ok(compose([t], d).some((b) => "missing" in b))
})

const stage = `def stage (f : ℕ → ℕ) (s : Set ℕ) := s
`
const scoped = `namespace Demo
${stage}scoped infixl:80 (priority := high) " '' " => stage
end Demo
`
for (const [context, command] of [
  [stage, `local infixl:80 " '' " => stage`],
  [scoped, "open scoped Demo"],
  [scoped, "open Demo"],
  [scoped, "namespace Demo"],
]) {
  test(`matching function and set types do not establish an image after ${command}`, async () => {
    const prefix = `${context}${command}\n`
    const [, d] = parseSource(
      `${prefix}example (S T : Set ℕ) (f : ℕ → ℕ) (h : S = T) : f '' S = f '' T := by rw [h]`,
    )
    assert.equal(statementBlocks(d), undefined)
    assert.equal(typeset(d).display, null)
    const blocks = await localRewrite(["S T : Set ℕ", "f : ℕ → ℕ"], "S = T", "f ''", prefix)
    assert.ok(blocks.some((b) => "missing" in b))
  })
}

test("image substitution works again after a local infix expires", async () => {
  const prefix = `${stage}section
local infixl:80 " '' " => stage
end
`
  const blocks = await localRewrite(["S T : Set ℕ", "f : ℕ → ℕ"], "S = T", "f ''", prefix)
  assert.match(JSON.stringify(blocks), /Taking the image under .*"f"/)
})

test("rewriting an index inside an image must preserve the set family or leave a gap", async () => {
  const blocks = await localRewrite(["a b : ℕ", "S : ℕ → Set ℕ", "f : ℕ → ℕ"], "a = b", "f '' S")
  if (!blocks.some((b) => "missing" in b)) {
    const output = JSON.stringify(blocks)
    assert.match(output, /\bS\b/)
    assert.match(output, /\bf\b/)
  }
})

test("qualified hovers for same-buffer definitions do not justify optimization claims", async () => {
  for (const name of ["optimalValue", "minimizers"]) {
    for (const definition of [
      `${name} (f s : Nat) : Nat := f + s`,
      `${name} (f : ℕ → ℝ) (s : Set ℕ) : Nat := 0`,
      `«${name}» (f : ℕ → ℝ) (s : Set ℕ) : Nat := 0`,
    ]) {
      const binders = definition.includes("Set") ? ["f : ℕ → ℝ", "a b : Set ℕ"] : ["f a b : Nat"]
      const prefix = `namespace Optimlib\ndef ${definition}\nend Optimlib\n`
      const blocks = await localRewrite(binders, "a = b", `Optimlib.${name} f`, prefix, name)
      const output = JSON.stringify(blocks)
      assert.doesNotMatch(output, /infim|feasib|attained|points minimize/i)
      assert.match(output, /Applying .*equal arguments/)
    }
  }
})

function expansion(first = "a") {
  const eq = `c * b + ${first} * d = z - ${first} * c`
  const target = `(${first} + b) * (c + d) = z + b * d`
  const [d] = parseSource(
    `example (${first} b c d z : ℝ) (h : ${eq}) : ${target} := by linarith only [h]`,
  )
  const facts = new Map([first, "b", "c", "d", "z"].map((x) => [x, "ℝ"]))
  facts.set("h", eq)
  const [step] = d.steps
  const end = { ...step.end, character: step.end.character - 1 }
  const start = { ...end, character: end.character - 1 }
  const t: Trace = {
    step,
    before: { branch: "", facts, target },
    after: [],
    provenance: {
      kind: "tactic",
      target: "goal",
      application: { start, end, text: "h", type: eq },
    },
    rewrites: [],
    terms: [],
  }
  return { t, d }
}

test("expand a product using the actual cross terms and cancel the original product", () => {
  for (const name of ["a", "u₁"]) {
    const { t, d } = expansion(name)
    const blocks = compose([t], d)
    assert.match(JSON.stringify(blocks), /cross terms.*Substitution cancels/s)
    for (const block of blocks) {
      if ("display" in block)
        katex.renderToString(block.display, { throwOnError: true, trust: false })
    }
    const app = t.provenance!.application!
    app.type = app.type.replace("c * b", "c * d")
    t.before.facts.set("h", app.type)
    assert.ok(compose([t], d).some((b) => "missing" in b))
  }
  const { t, d } = expansion()
  t.provenance!.application!.start = t.step.start
  assert.ok(compose([t], d).some((b) => "missing" in b))
  t.provenance!.application!.start = expansion().t.provenance!.application!.start
  t.before.facts.set("c", "α")
  assert.ok(compose([t], d).some((b) => "missing" in b))
})

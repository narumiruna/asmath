import assert from "node:assert/strict"
import { join } from "node:path"
import test from "node:test"
import { setImmediate } from "node:timers/promises"
import { LeanClient, type Position } from "../src/lean.ts"
import { parseSource } from "../src/source.ts"
import { traceProof } from "../src/trace.ts"

test("long calculations, parenthesized terms and rewrites keep source order in bounded batches", async () => {
  const values = Array.from({ length: 67 }, (_, i) => `p${i}`)
  const [calc, exact, rw] = parseSource(`example : P := by
  calc
    ${values.map((v) => `_ = ${v} := ${v}`).join("\n    ")}
example : P := by
  exact f ${values.map((v) => `(${v})`).join(" ")}
example : P := by
  rw [${values.map((v) => `h (${v}, a)`).join(", ")}]`)
  let pending = 0
  let peak = 0
  let missing = false
  for (const d of [calc, exact, rw]) {
    const [step] = d.steps
    const positions = [...step.text.matchAll(/\(p\d+|:= (p\d+)|\)(?=[,\]])/g)]
      .filter((m) => d !== rw || m[0] === ")")
      .map((m) => m.index + (d === calc ? 3 : d === rw ? 1 : 0))
    const answer = async (p: Position) => {
      const lines = step.text.split("\n")
      const n = p.line - step.start.line
      const offset = n
        ? lines.slice(0, n).join("\n").length + 1 + p.character
        : p.character - step.start.character
      const i = positions.indexOf(offset)
      assert.notEqual(i, -1)
      peak = Math.max(++pending, peak)
      if (i % 2 === 0) await setImmediate()
      pending--
      return missing && i === 36 ? null : `⊢ ${values[i]}`
    }
    const client = {
      goals: async (p: Position) => {
        if (p === step.start) return ["⊢ P"]
        if (p === step.end) return []
        const raw = await answer(p)
        return raw ? [raw] : null
      },
      termGoal: async (p: Position) => {
        const goal = await answer(p)
        return goal ? { goal, range: { start: p, end: p } } : null
      },
    }
    const key = d === rw ? "rewrites" : "terms"
    missing = false
    assert.deepEqual((await traceProof(d, client, 1))[0][key], values)
    missing = true
    assert.deepEqual((await traceProof(d, client, 1))[0][key], [])
  }
  assert.ok(peak > 1 && peak <= 8)
})

test("a partial using term needs a typed hover spanning the entire expression", async () => {
  const [d] = parseSource("example : P := by simpa using (h).field x")
  const [step] = d.steps
  const at = (token: string) => ({
    line: 0,
    character: step.start.character + step.text.indexOf(token),
  })
  const start = at("(h)")
  const end = step.end
  const typed = "```lean\nP\n```"
  const cases = [
    { start, end, value: typed, expected: ["P"] },
    { start, end: at(".field"), value: typed },
    { start: at(".field"), end, value: typed },
    { start, end, value: `Documentation\n${typed}` },
    { start, end, value: "```lean\n?m.5\n```" },
  ]
  for (const { start: from, end: to, value, expected } of cases) {
    const client = {
      goals: async (p: Position) => (p === step.start ? ["⊢ P"] : []),
      termGoal: async () => ({ goal: "⊢ Q", range: { start, end: at(".field") } }),
      hoverInfo: async (p: Position) =>
        p.character === at(" x").character
          ? { range: { start: from, end: to }, contents: { value } }
          : null,
    }
    const [trace] = await traceProof(d, client, 1)
    assert.deepEqual(trace.terms, expected ?? [])
    assert.equal(trace.provenance?.usingHover, expected ? true : undefined)
  }
})

test("Lean resolves dotted applications, branch states and exact references in the checked buffer", async (t) => {
  const client = new LeanClient(process.cwd())
  t.after(() => client.close())
  const path = join(process.cwd(), "Trace.lean")
  const source = `example (a b : Nat) (h : a = b) : b = a := by simpa using h.symm
example (a b c : Nat) (h : a = b) (k : b = c) : a = c := by
  simpa using (h).trans
    k
example (a b : Nat) : a ≤ b ∨ b ≤ a := by
  rcases Nat.le_total a b with h | h <;> simp [h]
example (a b : Nat) : a + b = b + a ∧ b + a = a + b :=
  ⟨Nat.add_comm a b, Nat.add_comm b a⟩
example (P : Prop) (add_comm : Nat → P) : P := by exact add_comm 0
example (a b : Nat) (h : a = b) : a = b := by
  rw [${"h, ← h, ".repeat(17)}h]`
  const check = async (text: string, version: number) => {
    const diagnostics = await client.check(path, text, version)
    assert.deepEqual(
      diagnostics.filter((d) => d.severity === 1),
      [],
    )
    return parseSource(text)
  }
  const [symm, trans, split, pair, local, long] = await check(source, 1)
  assert.deepEqual((await traceProof(symm, client, 1))[0].terms, ["b = a"])
  const [application] = await traceProof(trans, client, 1)
  assert.deepEqual(application.terms, ["a = c"])
  assert.equal(application.provenance?.usingHover, true)
  assert.deepEqual(
    application.provenance?.references?.map((r) => r.name),
    ["Eq.trans"],
  )
  const [trace] = await traceProof(split, client, 1)
  assert.deepEqual(
    trace.provenance?.branches?.map((g) => g.facts.get("h")),
    ["a ≤ b", "b ≤ a"],
  )
  assert.deepEqual(
    trace.provenance?.references?.map((r) => r.name),
    ["Nat.le_total"],
  )
  const [direct] = await traceProof(pair, client, 1)
  const refs = direct.provenance?.references
  assert.deepEqual(
    refs?.map((r) => r.name),
    ["Nat.add_comm", "Nat.add_comm"],
  )
  for (const r of refs ?? []) {
    assert.equal(source.split("\n")[r.start.line].slice(r.start.character, r.end.character), r.text)
  }
  assert.deepEqual((await traceProof(local, client, 1))[0].provenance?.references, [])
  assert.deepEqual(
    (await traceProof(long, client, 1))[0].rewrites,
    Array.from({ length: 35 }, (_, i) => (i % 2 ? "a = a" : "b = b")),
  )
  const old = client.hoverInfo(split.steps[0].start, 1)
  const edited = check(source.replaceAll(/\ba\b/g, "x"), 2)
  assert.equal(await old, null)
  const [updated] = await edited
  assert.deepEqual((await traceProof(updated, client, 2))[0].terms, ["b = x"])
  assert.deepEqual(await traceProof(symm, client, 1), [])
})

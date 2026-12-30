import assert from "node:assert/strict"
import { registerHooks } from "node:module"
import test from "node:test"
import type { DocumentState } from "@narumitw/prose/document"
import { goal } from "../src/evidence.ts"
import type { Position } from "../src/lean.ts"
import { powerArgument, powerCases, powerEquations } from "../src/powers.ts"
import { parseSource } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

const variables = `variable {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] {x y : R} {p : ℕ}`
const lower = "(x + y) ^ (i + 1)"
const upper = "2 ^ i * (x ^ (i + 1) + y ^ (i + 1))"
const mixed = "x ^ (i + 1) * y + y ^ (i + 1) * x"
const paired = "x ^ (i + 1) * x + y ^ (i + 1) * y"
const expanded = `2 ^ i * (x ^ (i + 2) + y ^ (i + 2) + (${mixed}))`
const doubled = expanded.replace(mixed, paired)
const last = "2 ^ (i + 2 - 1) * (x ^ (i + 2) + y ^ (i + 2))"
const claim = "(x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p)"
const first = "((x + y) ^ 2) ^ p"
const square = "(2 * (x ^ 2 + y ^ 2)) ^ p"
const raised = "2 ^ p * (x ^ 2 + y ^ 2) ^ p"
const inside = "2 ^ (p - 1) * ((x ^ 2) ^ p + (y ^ 2) ^ p)"
const result = `2 ^ p * (${inside})`
const rhs = "2 ^ (2 * p - 1) * (x ^ (2 * p) + y ^ (2 * p))"
const source = `${variables}
lemma squares : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have cross : x * y + y * x ≤ x * x + y * y := by
    obtain h | h := le_total x y
    · exact mul_add_mul_le_mul_add_mul h h
    · exact mul_add_mul_le_mul_add_mul' h h
  rw [sq, add_mul, mul_add, mul_add, add_comm (y * x), add_add_add_comm, sq, sq, two_mul]
  exact add_le_add_right cross _
lemma estimate (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ p, ${claim}
  | 0 => by simp
  | 1 => by simp
  | i + 2 => by
    rw [pow_succ]
    calc
      _ ≤ ${upper} * (x + y) := mul_le_mul_of_nonneg_right (estimate hx hy (i + 1)) <| add_nonneg hx hy
      _ = ${expanded} := by rw [mul_assoc, mul_add, add_mul, add_mul, ← pow_succ, ← pow_succ, add_comm _ (y ^ _), add_add_add_comm, add_comm (_ * x)]
      _ ≤ ${doubled} := by
        gcongr _ * (_ + _ + ?_)
        · exact pow_nonneg zero_le_two _
        obtain f | g := le_total x y
        · exact mul_add_mul_le_mul_add_mul (by gcongr) f
        · exact mul_add_mul_le_mul_add_mul' (by gcongr) g
      _ = _ := by simp only [← pow_succ, ← two_mul, ← mul_assoc]; rfl
lemma double (hp : Even p) : ${claim} := by
  obtain ⟨p, rfl⟩ := hp
  rw [← two_mul, pow_mul]
  calc
    _ ≤ ${square} := pow_le_pow_left₀ (sq_nonneg _) squares _
    _ = ${raised} := by rw [Commute.mul_pow]; simp [Commute, SemiconjBy, two_mul, mul_two]
    _ ≤ ${result} := mul_le_mul_of_nonneg_left (estimate (sq_nonneg _) (sq_nonneg _) _) <| pow_nonneg (zero_le_two (α := R)) _
    _ = _ := by
      simp only [← mul_assoc, ← pow_add, ← pow_mul]
      cases p
      · rfl
      · simp [Nat.two_mul]`

const facts = `R : Type u
s : Semiring R
l : LinearOrder R
t : IsStrictOrderedRing R
e : ExistsAddOfLE R
x y : R\n`
const signs = "hx : 0 ≤ x\nhy : 0 ≤ y\n"
const index = `${signs}i : ℕ\n`
const half = "p : ℕ\n"
const raw = (s: string, context = half, branch = "") =>
  `${branch ? `case ${branch}\n` : ""}${facts}${context}⊢ ${s}`

// Replay checked positions by the expression at the cursor, not by line number.
function fixture(name = "estimate") {
  const text = source.replaceAll("estimate", name)
  const [, rec, even] = parseSource(text)
  const lines = text.split("\n")
  const at = (p: Position) => lines[p.line].slice(p.character)
  const terms = new Map<string, string>()
  const goals = new Map<string, string>()
  function add(prefix: string, s: string, c = half) {
    terms.set(prefix, raw(s, c))
  }
  for (const k of ["0", "1"]) goals.set(`| ${k} => by simp`, raw(claim.replaceAll("p", k), signs))
  goals.set("| i + 2 => by", raw(`(x + y) ^ (i + 2) ≤ ${last}`, index))
  goals.set("calc", raw(`${lower} * (x + y) ≤ ${last}`, index))
  add(
    `mul_le_mul_of_nonneg_right (${name} hx hy (i + 1)) <| add_nonneg hx hy`,
    `${lower} * (x + y) ≤ ${upper} * (x + y)`,
    index,
  )
  add(`${name} hx hy (i + 1)`, `${lower} ≤ ${upper}`, index)
  add("add_nonneg hx hy", "0 ≤ x + y", index)
  goals.set(`_ = ${expanded}`, raw(`${upper} * (x + y) = ${expanded}`, index))
  goals.set(`_ ≤ ${doubled}`, raw(`${expanded} ≤ ${doubled}`, index))
  goals.set("_ = _ := by simp", raw(`${doubled} = ${last}`, index))
  add("pow_nonneg zero_le_two _", "0 ≤ 2 ^ i", index)
  add("le_total x y", "x ≤ y ∨ y ≤ x", index)
  for (const [h, x, y, suffix, branch] of [
    ["f", "x", "y", "", "inl"],
    ["g", "y", "x", "'", "inr"],
  ]) {
    const context = `${index}${h} : ${x} ≤ ${y}\n`
    const term = `mul_add_mul_le_mul_add_mul${suffix} (by gcongr) ${h}`
    add(term, `${mixed} ≤ ${paired}`, context)
    goals.set(`exact ${term}`, raw(`${mixed} ≤ ${paired}`, context, `h₂.${branch}`))
    goals.set(`by gcongr) ${h}`, raw(`${x} ^ (i + 1) ≤ ${y} ^ (i + 1)`, context))
  }
  const links = [
    `${first} ≤ ${square}`,
    `${square} = ${raised}`,
    `${raised} ≤ ${result}`,
    `${result} = ${rhs}`,
  ]
  add("pow_le_pow_left₀ (sq_nonneg _) squares _", links[0])
  add("squares", "(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)")
  const application = `${name} (sq_nonneg _) (sq_nonneg _) _`
  add(`mul_le_mul_of_nonneg_left (${application}) <| pow_nonneg (zero_le_two (α := R)) _`, links[2])
  add(application, `(x ^ 2 + y ^ 2) ^ p ≤ ${inside}`)
  add("pow_nonneg (zero_le_two (α := R)) _", "0 ≤ 2 ^ p")
  goals.set("simp [Commute", raw("Commute 2 (x ^ 2 + y ^ 2)", half, "h"))
  const combined = `2 ^ (p + (p - 1)) * (x ^ (2 * p) + y ^ (2 * p)) = ${rhs}`
  goals.set("cases p", raw(combined))
  goals.set("· rfl", raw(combined.replaceAll("p", "0"), "", "zero"))
  goals.set(
    "· simp",
    raw(
      combined.replaceAll("p", "n✝ + 1").replaceAll("2 * n✝ + 1", "2 * (n✝ + 1)"),
      "n✝ : ℕ\n",
      "succ",
    ),
  )
  const before = [
    goal(raw(claim, "p : ℕ\nhp : Even p\n")),
    goal(raw("(x + y) ^ (p + p) ≤ 2 ^ (p + p - 1) * (x ^ (p + p) + y ^ (p + p))")),
    goal(raw(`${first} ≤ ${rhs}`)),
  ]
  const trace: Trace[] = even.steps.map((step, i) => ({
    step,
    before: before[i],
    after: before.slice(i + 1, i + 2),
    terms: i === 2 ? links : [],
    rewrites: i === 1 ? [`(x + y) ^ (2 * p) ≤ ${rhs}`, before[2].target] : [],
    provenance: { kind: "tactic", target: "goal" },
  }))
  const range = (start: Position, s: string) => ({
    start,
    end: { ...start, character: start.character + s.length },
  })
  const client = {
    async goals(p: Position) {
      if (!at(p)) return []
      const line = lines[p.line].trim()
      for (const [s, g] of goals)
        if (at(p).startsWith(s) || (!at(p).startsWith("by gcongr") && line.startsWith(s)))
          return [g]
      return null
    },
    async termGoal(p: Position) {
      const s = at(p)
      if (s.startsWith("sq_nonneg _"))
        return {
          goal: raw(
            `0 ≤ ${s.includes("squares") ? "(x + y)" : s.includes("sq_nonneg _)", 12) ? "x" : "y"} ^ 2`,
          ),
          range: range(p, "sq_nonneg _"),
        }
      for (const [term, g] of terms)
        if (s.startsWith(term)) return { goal: g, range: range(p, term) }
      return null
    },
    async hoverInfo(p: Position) {
      const s = at(p).split(" ")[0]
      const sig = at(p).startsWith(`${name} hx`)
        ? `${s} : 0 ≤ x → 0 ≤ y → ∀ (p : ℕ), ${claim}`
        : `${s}.{u} {R : Type u}`
      return { range: range(p, s), contents: { value: `\`\`\`lean\n${sig}\n\`\`\`` } }
    },
  }
  return { rec, even, trace, client, goals, terms }
}

test("a rejected goal query lets the document retry the same checked power proof", async (t) => {
  // The real constructor starts Lean. Substitute it only for this document import.
  const document = new URL("../src/document.ts?powers", import.meta.url).href
  const stub = "data:text/javascript,export class LeanClient {}"
  const hooks = registerHooks({
    resolve(id, context, next) {
      if (context.parentURL === document && id === "./lean.ts")
        return { url: stub, shortCircuit: true }
      return next(id, context)
    },
  })
  const { createDocument }: typeof import("@narumitw/prose/document") = await import(
    document
  ).finally(() => hooks.deregister())
  const { LeanClient } = await import(stub)
  const { client } = fixture()
  const goals = t.mock.fn(client.goals)
  goals.mock.mockImplementationOnce(async () => {
    throw Error("Transient goal failure")
  })
  Object.assign(LeanClient.prototype, client, { goals, check: async () => [], close() {} })

  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(process.cwd(), (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  doc.show({ name: "Powers.lean", code: source }, true)
  const { version, status, labels, error } = await ready.promise
  assert.equal(status, "checked", error)
  const index = labels.indexOf("estimate")
  const failed = await doc.paper(version, index)
  const retried = await doc.paper(version, index)
  assert.notEqual(retried, failed)
  assert.equal(failed?.queryFailed, true, failed?.reason)
  assert.match(JSON.stringify(retried?.blocks), /induction on the exponent/)
  assert.equal(await doc.paper(version, index), retried)
})

test("induction keeps the right factor and compares both orders of nonnegative bases", async () => {
  for (const name of ["estimate", "otherPower"]) {
    const { rec, client } = fixture(name)
    const trace = await powerEquations(rec, client, 4)
    assert.ok(trace)
    const blocks = powerArgument(trace, rec)
    assert.ok(blocks)
    assert.match(JSON.stringify(blocks), /multiplying on the right/)
    assert.match(JSON.stringify(blocks), /rearrangement/)
    for (const i of [0, 1, 2]) assert.equal(powerArgument(trace.toSpliced(i, 1), rec), undefined)
    trace[2].provenance?.branches?.reverse()
    assert.equal(powerArgument(trace, rec), undefined)
  }
})
test("reject missing or displaced recursion evidence, unrelated assumptions and wrong exponents", async () => {
  const { rec, client, goals, terms } = fixture()
  assert.equal(await powerEquations(rec, { ...client, hoverInfo: async () => null }, 4), undefined)
  const trace = await powerEquations(rec, client, 4)
  assert.ok(trace)
  for (const bad of [
    source.replace("0 ≤ x", "x ≤ 0"),
    source.replace("LinearOrder", "PartialOrder"),
    source.replace("i + 2 =>", "i + 3 =>"),
    source.replace("p - 1", "p - 2"),
    source.replace("estimate hx hy", "estimate hy hx"),
  ])
    assert.equal(powerArgument(trace, parseSource(bad)[1]), undefined)
  const shadowed = parseSource(
    source.replace("lemma squares", "axiom pow_nonneg : False\nlemma squares"),
  )
  assert.equal(await powerEquations(shadowed[2], client, 4), undefined)
  const key = "estimate hx hy (i + 1)"
  for (const target of ["0 ≤ x", "("]) {
    terms.set(key, raw(target, index))
    assert.equal(await powerEquations(rec, client, 4), undefined)
  }
  terms.set(key, raw(`${lower} ≤ ${upper}`, index))
  goals.delete("| 1 => by simp")
  assert.equal(await powerEquations(rec, client, 4), undefined)
})

for (const method of ["termGoal", "hoverInfo", "goals"]) {
  test(`even powers propagate a rejected nested ${method} query`, async () => {
    const { even, trace, client } = fixture()
    const failure = Error(`Failed ${method}`)
    const broken = { ...client, [method]: () => Promise.reject(failure) }
    await assert.rejects(powerCases(trace, even, broken, 2), failure)
  })
}

test("even powers use a fresh witness, central doubling and both natural subtraction cases", async () => {
  const { even, trace, client, goals } = fixture("anotherBound")
  assert.equal(powerArgument(trace, even), undefined)
  await powerCases(trace, even, client, 2)
  const blocks = powerArgument(trace, even)
  assert.ok(blocks)
  assert.match(
    JSON.stringify(blocks),
    /x \\\\le y.*y \\\\le x.*rearrangement.*without any sign assumptions/,
  )
  assert.ok(
    blocks.some(
      (block) =>
        "display" in block &&
        block.display === String.raw`x \cdot y + y \cdot x \le x \cdot x + y \cdot y`,
    ),
  )
  assert.match(JSON.stringify(blocks), /commutes with/)
  assert.match(JSON.stringify(blocks), /natural subtraction/)
  const badSource = source.replaceAll("estimate", "anotherBound").replace("0 ≤ x", "0 ≤ y")
  assert.equal(powerArgument(trace, parseSource(badSource)[2]), undefined)
  const wrong = structuredClone(trace)
  wrong[2].provenance?.premises?.reverse()
  assert.equal(powerArgument(wrong, even), undefined)
  const ref = trace[2].provenance?.references?.[0]
  assert.ok(ref)
  ref.name = `Shadow.${ref.name}`
  assert.equal(powerArgument(trace, even), undefined)
  ref.name = ref.text
  goals.delete("· rfl")
  await powerCases(trace, even, client, 3)
  assert.equal(powerArgument(trace, even), undefined)
})

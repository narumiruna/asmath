import assert from "node:assert/strict"
import { join } from "node:path"
import test from "node:test"
import { antisymmetry, reasoning } from "../src/inference.ts"
import { LeanClient } from "../src/lean.ts"
import { squareMinimum, sublevelWitness } from "../src/minima.ts"
import { compose } from "../src/paper.ts"
import { parseSource } from "../src/source.ts"
import { type Goal, type Trace, traceProof } from "../src/trace.ts"

function goal(target: string, branch = ""): Goal {
  return { target, facts: new Map(), branch }
}
function step(text: string, before: Goal, ...after: Goal[]): Trace {
  const start = { line: 4, character: 2 }
  return { step: { text, start, end: start }, before, after, terms: [], rewrites: [] }
}
const gap = { missing: 5, character: 2 }

test("only connected comparisons in the same direction and operation form a chain", () => {
  const trace = step("calc", goal("a < c"))
  trace.terms = ["a < b", "b ≤ c"]
  assert.equal(reasoning(trace)?.rule, "calculation")
  for (const terms of [
    ["a ≤ b", "b ≤ c"],
    ["a < b", "b ≥ c"],
    ["a < r • x", "r * x ≤ c"],
    ["a < b", "b ≤ d"],
    ["a < b"],
    ["a < _", "_ < c"],
  ]) {
    assert.deepEqual(compose([{ ...trace, terms }]), [gap])
  }
  const subst = step("refine (bound h).trans_eq ?_", goal("a ≤ c"), goal("b = c"))
  subst.terms = ["a ≤ b"]
  assert.equal(reasoning(subst)?.rule, "substitution")
  subst.terms = ["b ≤ a"]
  assert.deepEqual(compose([subst]), [gap])
})

test("missing or mismatched premises and unvisited siblings cannot close an argument", () => {
  const before = goal("a = b")
  before.facts.set("h", "a ≤ b")
  const t = step("exact Nat.le_antisymm h k", before)
  for (const second of [undefined, "a ≤ b", "c ≤ a", "b ≥ a", "b < a"]) {
    if (second) before.facts.set("k", second)
    assert.equal(antisymmetry(t), undefined)
    assert.deepEqual(compose([t]), [gap])
  }
  before.facts.set("k", "b ≤ a")
  assert.equal(antisymmetry(t)?.rule, "antisymmetry")
  const first = goal("a ≤ b", "left")
  const second = goal("b ≤ a", "right")
  const split = step("apply Nat.le_antisymm", before, first, second)
  for (const last of [[], [step("assumption", goal("b ≤ a", "other"))]]) {
    assert.deepEqual(compose([split, step("assumption", first), ...last]).at(-1), gap)
  }
  const other = step("exact add_comm a b", goal("a + b = b + a"))
  for (const kind of ["constant", "unknown", "local"] as const) {
    other.provenance = { kind: "term", target: "term", head: { kind, name: "Other.add_comm" } }
    assert.deepEqual(compose([other]), [gap])
  }
  assert.deepEqual(compose([step("exact add_comm a b", goal("a * b = b * a"))]), [gap])
  const local = goal("P")
  local.facts.set("rfl", "P")
  assert.match(JSON.stringify(compose([step("exact rfl", local)])), /hypotheses/)
})

test("bounds require the matching premise, order, operation and endpoints", () => {
  for (const [body, valid, invalid] of [
    ["sup_le_sup", "a ≤ c → b ≤ d → max a b ≤ max c d", "a ≤ c → b ≤ d → max a b ≤ max c a"],
    ["le_sup_of_le_left", "a ≤ b → a ≤ max b c", "a ≤ c → a ≤ max b c"],
    ["le_sup_of_le_right", "a ≤ c → a ≤ max b c", "a ≤ b → a ≤ max b c"],
    ["sup_le_sup_left h c", "max c a ≤ max c b", "max c a ≤ max d b"],
    ["sup_le_sup_right h c", "max a c ≤ max b c", "max b c ≤ max a c"],
    [
      "sup_inf_left _ _ _",
      "max a (min b c) = min (max a b) (max a c)",
      "max a (min b c) = min (max a b) (max b c)",
    ],
    [
      "sup_inf_right _ _ _",
      "max (min a b) c = min (max a c) (max b c)",
      "max (min a b) c = min (max c a) (max b c)",
    ],
    ["iInf₂_le x hx", "infimum f S ≤ ↑(f x)", "infimum f T ≤ ↑(f x)"],
  ]) {
    const proof = (target: string) => {
      const before = goal(target)
      before.facts = new Map(
        Object.entries({
          inst: "LinearOrder α",
          h: "a ≤ b",
          hx: "x ∈ S",
          hS: "IsCompact S",
          ne: "S.Nonempty",
          hf: "ContinuousOn f S",
        }),
      )
      return step("exact " + body, before)
    }
    assert.doesNotMatch(JSON.stringify(compose([proof(valid)])), /missing/, body)
    assert.deepEqual(compose([proof(invalid)]), [gap], body)
  }
  for (const fn of ["f", "g"]) {
    const before = goal(`(solutions ${fn} S).Nonempty`)
    before.facts = new Map(
      Object.entries({ hS: "IsCompact S", ne: "S.Nonempty", hf: "ContinuousOn f S" }),
    )
    // Compactness says nothing about an unresolved set-valued function.
    assert.deepEqual(compose([step("exact hS.exists_isMinOn ne hf", before)]), [gap])
  }
  const max = step("exact sup_inf_left _ _ _", goal("max a (min b c) = min (max a b) (max a c)"))
  assert.deepEqual(compose([max]), [gap])
  const chain = step("exact (first h).trans (second h)", goal("p = q ↔ t ∈ U"))
  chain.terms = ["p = q ↔ SomeCondition p", "SomeCondition p ↔ t ∈ U"]
  assert.equal(reasoning(chain)?.rule, "transitivity")
  chain.terms[1] = "SomeCondition q ↔ t ∈ U"
  assert.deepEqual(compose([chain]), [gap])
})

test("minimization requires the real square or both branches of the same sublevel set", () => {
  const [, d] =
    parseSource(`def best {X : Type} (f : X → ℝ) (S : Set X) := {x | x ∈ S ∧ IsMinOn f S x}
example : (0 : ℝ) ∈ best (fun x => x ^ 2) Set.univ := by sorry`)
  const min = goal("IsMinOn (fun x => x ^ 2) Set.univ 0")
  const last = goal("y ∈ {x | (fun x => (fun x => x ^ 2) 0 ≤ (fun x => x ^ 2) x) x}")
  last.facts.set("y", "ℝ").set("hy", "y ∈ Set.univ")
  const done = step("simpa using sq_nonneg y", last)
  done.terms = ["0 ≤ y ^ 2"]
  done.provenance = {
    kind: "tactic",
    target: "goal",
    head: { kind: "constant", name: "sq_nonneg" },
  }
  const square = [
    step("refine ⟨Set.mem_univ _, ?_⟩", goal("0 ∈ best (fun x => x ^ 2) Set.univ"), min),
    step("intro y _", min, last),
    done,
  ]
  assert.deepEqual(squareMinimum(d, square), { y: "y", f: "f" })
  last.facts.set("y", "ℂ")
  assert.equal(squareMinimum(d, square), undefined)
  last.facts.set("y", "ℝ")
  done.terms = ["0 ≤ z ^ 2"]
  assert.equal(squareMinimum(d, square), undefined)
  done.terms = ["0 ≤ y ^ 2"]
  done.provenance.head = { kind: "local", name: "sq_nonneg" }
  assert.equal(squareMinimum(d, square), undefined)

  const level = "{x | x ∈ S ∧ f x ≤ c}"
  const before = goal("(best f S).Nonempty")
  before.facts
    .set("hc", "IsCompact " + level)
    .set("hne", level + ".Nonempty")
    .set("hf", "LowerSemicontinuousOn f S")
  const chosen = structuredClone(before)
  chosen.facts.set("hx", "x ∈ " + level).set("hm", "IsMinOn f " + level + " x")
  const compare = structuredClone(chosen)
  compare.target = "y ∈ {z | (fun t => f x ≤ f t) z}"
  compare.facts.set("hy", "y ∈ S")
  const low = structuredClone(compare)
  const high = structuredClone(compare)
  low.facts.set("h", "f y ≤ c")
  high.facts.set("h", "c ≤ f y")
  const cases = [
    step("obtain ⟨x, hx, hm⟩ := ...", before, chosen),
    step("refine ⟨x, ?_⟩", chosen, compare),
    step("rcases le_total (f y) c with h | h", compare, low, high),
    step("exact hm ⟨hy,h⟩", low),
    step("exact hx.2.trans h", high),
  ]
  assert.deepEqual(sublevelWitness(cases), { x: "x", y: "y", s: "S", c: "c", f: "f" })
  high.facts.set("h", "d ≤ f y")
  assert.equal(sublevelWitness(cases), undefined)
  assert.ok(compose(cases).some((b) => "missing" in b))
})

test("a disconnected obligation or a partial simpa term leaves a gap", () => {
  const initial = step("apply h", goal("P"), goal("Q"))
  initial.before.facts.set("h", "Q → P")
  assert.deepEqual(compose([initial, step("trivial", goal("True"))]).at(-1), gap)
  assert.deepEqual(compose([step("simpa using h.left", goal("P"))]), [gap])
})

test("term, exact, apply and calc use Lean premises rather than short names", async (t) => {
  const cwd = process.cwd()
  const client = new LeanClient(cwd)
  t.after(() => client.close())
  const forms = [
    "Nat.le_antisymm h k",
    "by exact (Nat.le_antisymm h k)",
    "by apply Nat.le_antisymm; exact h; exact k",
    "by apply Nat.le_antisymm h k",
  ]
  const source =
    forms
      .map((body) => `example (a b : Nat) (h : a ≤ b) (k : b ≤ a) : a = b := ${body}`)
      .join("\n") +
    `
example (P : Prop) (add_comm : Nat → P) (n : Nat) : P := by exact add_comm n
example (a b : Nat) : a + b = b + a := by exact Nat.add_comm a b
example (a b c : Nat) (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  calc
    a ≤ b := h
    _ ≤ c := k`
  const path = join(cwd, "Inference.lean")
  assert.deepEqual(await client.check(path, source, 1), [])
  const traces = []
  for (const d of parseSource(source)) traces.push(await traceProof(d, client, 1))
  for (const [i, trace] of traces.slice(0, 4).entries()) {
    const ir = antisymmetry(trace[0])
    assert.equal(ir?.source.provenance?.kind, i === 0 ? "term" : "tactic")
    assert.deepEqual(ir?.conclusion, { left: ["a"], op: "=", right: ["b"] })
    assert.deepEqual(ir?.premises, [
      { left: ["a"], op: "≤", right: ["b"] },
      { left: ["b"], op: "≤", right: ["a"] },
    ])
    assert.doesNotMatch(JSON.stringify(compose(trace)), /missing/)
  }
  assert.equal(traces[4][0].provenance?.head?.kind, "local")
  assert.match(JSON.stringify(compose(traces[4])), /hypothesis/)
  assert.doesNotMatch(JSON.stringify(compose(traces[4])), /commutativ/)
  assert.match(JSON.stringify(compose(traces[5])), /commutativity/)
  assert.equal(reasoning(traces[6][0])?.premises.length, 2)
  const old = client.goals(traces[6][0].step.start, 1)
  const next = client.check(join(cwd, "Other.lean"), "example : True := by trivial", 2)
  assert.equal(await old, null)
  await next
  assert.equal(await client.goals(traces[6][0].step.start, 1), null)
})

test("an unavailable final goal is not a closed goal, and a failed hover is not evidence", async () => {
  const [d] = parseSource("example (a b : Nat) : a + b = b + a := by exact Nat.add_comm a b")
  for (const end of [null, []]) {
    const client = {
      goals: async (pos: unknown) =>
        pos === d.steps[0].start ? ["a b : Nat\n⊢ a + b = b + a"] : end,
      termGoal: async () => null,
      hoverInfo: async () => {
        throw Error("unavailable")
      },
    }
    let line: number | undefined
    const trace = await traceProof(d, client, 1, (pos) => {
      line = pos.line
    })
    if (end === null) {
      assert.equal(line, 0)
      assert.deepEqual(trace, [])
    } else {
      assert.equal(trace[0].provenance?.head?.kind, "unknown")
      assert.ok(compose(trace).some((x) => "missing" in x))
    }
  }
})

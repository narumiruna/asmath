import assert from "node:assert/strict"
import test from "node:test"
import katex from "katex"
import { finiteInduction } from "../src/induction.ts"
import { compose } from "../src/paper.ts"
import { type Declaration, parseSource } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

const source = `namespace Model
inductive Grove (A : Type*) where
  | bare
  | bud (a : A)
  | fork (weight : ℝ) (west east : Grove A)
namespace Grove
variable {X : Type*}
def fruit : Grove X → Set X
  | .bare => ∅
  | .bud x => {x}
  | .fork _ l r => l.fruit ∪ r.fruit

theorem small (g : Grove X) : g.fruit.Finite := by
  induction g with
  | bare => exact Set.finite_empty
  | bud y => exact Set.finite_singleton y
  | fork _ _ _ hw he => exact hw.union he`

function fixture(input = source) {
  const d = parseSource(input).at(-1)
  assert.ok(d)
  const { steps } = d
  function tactic(
    i: number,
    branch: string,
    target: string,
    locals: Record<string, string>,
    name?: string,
  ): Trace {
    const step = steps[i]
    const before = { branch, target, facts: new Map(Object.entries({ X: "Type u_1", ...locals })) }
    const references = []
    if (name) {
      const text = name === "Set.Finite.union" ? "union" : name
      const start = {
        line: step.start.line,
        character: step.start.character + step.text.indexOf(text),
      }
      references.push({
        text,
        name,
        start,
        end: { ...start, character: start.character + text.length },
      })
    }
    return {
      step,
      before,
      after: branch ? [] : [structuredClone(before)],
      terms: [],
      rewrites: [],
      provenance: { kind: "tactic", target: "goal", references },
    }
  }
  const trace = [
    tactic(0, "", "g.fruit.Finite", { g: "Grove X" }),
    tactic(1, "bare", "bare.fruit.Finite", {}, "Set.finite_empty"),
    tactic(2, "bud", "(bud y).fruit.Finite", { y: "X" }, "Set.finite_singleton"),
    tactic(
      3,
      "fork",
      "(fork weight✝ west✝ east✝).fruit.Finite",
      {
        "weight✝": "ℝ",
        "west✝": "Grove X",
        "east✝": "Grove X",
        hw: "west✝.fruit.Finite",
        he: "east✝.fruit.Finite",
      },
      "Set.Finite.union",
    ),
  ]
  return { d, trace }
}

function incomplete(trace: Trace[], d: Declaration) {
  assert.equal(finiteInduction(trace, d), undefined)
  assert.ok(compose(trace, d).some((b) => "missing" in b))
}

test("renamed constructors give a finite union without disjointness or stored bound assumptions", () => {
  const { d, trace } = fixture()
  const proof = finiteInduction(trace, d)
  assert.ok(proof)
  assert.deepEqual(compose(trace, d), proof)
  const text = proof
    .map((b) => {
      assert.ok("paragraph" in b)
      return b.paragraph
        .map((r) => {
          if (typeof r === "string") return r
          katex.renderToString(r.math, { throwOnError: true, strict: "error", trust: false })
          return r.math
        })
        .join("")
    })
    .join("\n")
  assert.match(
    text,
    /induction on g.*bare.*empty.*finite.*bud.*singleton.*finite.*fork.*finite sets.*induction hypotheses.*union is finite/s,
  )
  assert.doesNotMatch(text, /disjoint|bound|weight|feasib|hw|he\.union|✝/i)
})

test("every constructor needs its own closed branch and resolved proof reference", () => {
  const { d, trace } = fixture()
  for (const i of [1, 2, 3]) {
    const partial = trace.filter((_, j) => j !== i)
    incomplete(partial, d)
    incomplete(partial, { ...d, steps: partial.map((t) => t.step) })
    const open = structuredClone(trace)
    open[i].after.push(open[i].before)
    incomplete(open, d)
    const unresolved = structuredClone(trace)
    const { provenance } = unresolved[i]
    assert.ok(provenance)
    provenance.references = []
    incomplete(unresolved, d)
  }
  const swapped = structuredClone(trace)
  ;[swapped[1].before, swapped[2].before] = [swapped[2].before, swapped[1].before]
  incomplete(swapped, d)
})

test("the two induction hypotheses must establish finiteness for their respective subtrees", () => {
  for (const name of ["hw", "he"]) {
    const { d, trace } = fixture()
    trace[3].before.facts.delete(name)
    incomplete(trace, d)
  }
  const { d, trace } = fixture()
  trace[3].before.facts.set("hw", "east✝.fruit.Finite").set("he", "west✝.fruit.Finite")
  incomplete(trace, d)
  const repeated = fixture()
  const branch = repeated.trace[3].before
  branch.target = "(fork weight✝ west✝ west✝).fruit.Finite"
  branch.facts.delete("east✝")
  branch.facts.set("he", "west✝.fruit.Finite")
  incomplete(repeated.trace, repeated.d)
  const reversed = fixture(source.replace("hw.union he", "he.union hw"))
  incomplete(reversed.trace, reversed.d)
})

test("unchanged proof evidence cannot justify changed set operations or recursive arguments", () => {
  for (const input of [
    source.replace("{x}", "∅"),
    source.replace("∪", "∩"),
    source.replace("r.fruit", "l.fruit"),
    source.replace("l.fruit ∪ r.fruit", "r.fruit ∪ l.fruit"),
  ]) {
    const { d, trace } = fixture(input)
    incomplete(trace, d)
  }
})

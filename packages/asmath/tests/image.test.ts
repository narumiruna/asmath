import assert from "node:assert/strict"
import test from "node:test"
import { imageArgument } from "../src/image.ts"
import { parseSource } from "../src/source.ts"
import { traceProof } from "../src/trace.ts"

async function fixture(inf: boolean, f = "f", rule = "project", args = "a b h") {
  const left = "domain a r b"
  const pairs = "lifted a r b"
  const image = `Prod.fst '' ${pairs}`
  const app = `${rule} ${args}`
  const eq = `${left} = ${image}`
  const rhs = inf
    ? `optimalValue (fun p => ${f} p.1) (${pairs})`
    : `(fun p => ${f} p.1) '' ${pairs}`
  const lhs = (set: string) => (inf ? `optimalValue ${f} (${set})` : `${f} '' ${set}`)
  const target = `${lhs(left)} = ${rhs}`
  const rules = inf ? "optimalValue, iInf_image" : "Set.image_image"
  const d = parseSource(`namespace Optimlib
variable {I J : Type} [Fintype J]
local notation "X" => EuclideanSpace ℝ J
def lifted (a r : I → X) (b : I → ℝ) : Set (X × ℝ) := Set.univ
def domain (a r : I → X) (b : I → ℝ) := Prod.fst '' lifted a r b
variable (a : I → X) {r : I → X} (b : I → ℝ)
lemma ${rule} (h : ∀ i j, 0 ≤ r i j) : ${eq} := by rfl
lemma exampleClaim (h : ∀ i j, 0 ≤ r i j) (${f} : X → ℝ) : ${target} := by
  rw [${app}, ${rules}]${inf ? "\n  rfl" : ""}
end Optimlib`).at(-1)
  assert.ok(d?.conclusionStart)
  const conclusion = { start: d.conclusionStart, text: target }
  const [rw, close] = d.steps
  const states = [
    lhs(image),
    ...(inf
      ? [`⨅ x ∈ ${image}, ↑(${f} x)`, `⨅ y ∈ ${pairs}, ↑(${f} y.1)`]
      : [`(fun x => ${f} x.1) '' ${pairs}`]),
  ].map((s) => `${s} = ${rhs}`)
  const context = `I J : Type\na r : I → X\nb : I → ℝ\nh : ∀ (i : I) (j : J), 0 ≤ (r i).ofLp j\n${f} : X → ℝ\n⊢ `
  const trace = await traceProof(
    d,
    {
      async goals(p) {
        if (p === rw.start) return [context + target]
        if (p === close?.end || (!inf && p === rw.end)) return []
        if (p === close?.start || p === rw.end) return [context + states.at(-1)]
        return [
          context +
            states[rw.text.slice(0, p.character - rw.start.character).split(",").length - 1],
        ]
      },
      async termGoal(start) {
        return {
          goal: context + eq,
          range: { start, end: { ...start, character: start.character + app.length } },
        }
      },
      async hoverInfo(start) {
        const section = start.line === rw.start.line ? rw : conclusion
        const text = section.text
          .slice(start.character - section.start.character)
          .match(/^[\w.]+/)?.[0]
        if (!text) return null
        const name = ["Set.image_image", "iInf_image"].includes(text) ? text : `Optimlib.${text}`
        return {
          contents: {
            kind: "markdown",
            value: `\`\`\`lean\n${name} (x : X) : Prop\n\`\`\``,
          },
          range: { start, end: { ...start, character: start.character + text.length } },
        }
      },
    },
    1,
  )
  return { d, trace }
}

test("a projection carries both images and extended-real infima, independently of binder names", async () => {
  for (const inf of [false, true])
    for (const f of ["f", "cost"]) {
      const { d, trace } = await fixture(inf, f, f === "f" ? "project" : "projectedDomain")
      const result = JSON.stringify(imageArgument(trace, d))
      assert.match(result, /nonnegative.*first coordinates.*lifted/)
      assert.match(result, new RegExp(`${f}.*Conversely`))
      assert.equal(result.includes("extended reals"), inf)
    }
})

test("stale, shadowed, misdirected and incomplete projection arguments are not explained", async () => {
  for (const inf of [false, true]) {
    const swapped = await fixture(inf, "f", "project", "b a h")
    assert.equal(imageArgument(swapped.trace, swapped.d), undefined)
    const { d, trace } = await fixture(inf)
    const reject = (edit: (copy: typeof trace) => void) => {
      const copy = structuredClone(trace)
      edit(copy)
      assert.equal(imageArgument(copy, d), undefined)
    }
    reject(([t]) => delete t.provenance?.application)
    reject(([t]) => {
      assert.ok(t.provenance?.application)
      t.provenance.application.type = "lifted a r b = Prod.fst '' domain a r b"
    })
    reject(([t]) => {
      const ref = t.provenance?.references?.at(-1)
      assert.ok(ref)
      ref.name = "Other.image"
    })
    reject(([t]) => t.before.facts.delete("h"))
    reject(([t]) => t.before.facts.set("domain", "Set X"))
    reject(([t]) => t.before.facts.set("h", "∀ (i : I) (j : J), 0 ≤ (a i).ofLp j"))
    reject(([t]) => t.before.facts.set("p", "X"))
    reject(([t]) => t.rewrites.splice(0, 1))
    reject(([t]) => (t.rewrites[0] = t.rewrites[0].replace("Prod.fst", "Prod.snd")))
    reject(([t]) => (t.rewrites[1] = t.rewrites[1].replace("f x", "f p")))
    reject((ts) => ts.at(-1)?.after.push(ts[0].before))
    if (inf) {
      reject(([t]) => t.after.push(t.before))
      reject(([t]) => (t.rewrites[2] = t.rewrites[2].replace("y.1", "x.1")))
    }
    d.conclusion = d.conclusion?.replace("p.1", "p.2")
    assert.equal(imageArgument(trace, d), undefined)
  }
})

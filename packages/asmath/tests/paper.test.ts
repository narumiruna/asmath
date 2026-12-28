import assert from "node:assert/strict"
import { existsSync } from "node:fs"
import { readFile } from "node:fs/promises"
import { join } from "node:path"
import test from "node:test"
import katex from "katex"
import { LeanClient } from "../src/lean.ts"
import { type Block, compose } from "../src/paper.ts"
import { parseSource } from "../src/source.ts"
import { traceProof } from "../src/trace.ts"

function complete(blocks: Block[]) {
  assert.ok(blocks.length > 0)
  const displays: string[] = []
  const check = (tex: string, displayMode = false) => {
    katex.renderToString(tex, { displayMode, throwOnError: true, strict: "ignore", trust: false })
    return tex
  }
  const text = blocks
    .map((b) => {
      if ("missing" in b) assert.fail(`Missing passage at L${b.missing}`)
      if ("display" in b) {
        displays.push(check(b.display, true))
        return b.display
      }
      return b.paragraph.map((run) => (typeof run === "string" ? run : check(run.math))).join("")
    })
    .join("\n")
  assert.doesNotMatch(
    text,
    /\b(?:rw|constructor|simpa|exact|apply|by_cases|calc|WithLp)\b|\bhave\s+\w+[^.\n]*:=/,
  )
  assert.doesNotMatch(text, /\p{Script=Han}/u)
  return { text, displays }
}

test("a whole calculation uses Lean's row types, including implicit left sides and term proofs", async (t) => {
  const cwd = process.cwd()
  const client = new LeanClient(cwd)
  t.after(() => client.close())
  const src = `example (a b c : Nat) (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  calc
    a ≤ b := h
    _ ≤ c := k
example (a b c : Nat) (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  calc a ≤ b := h
    _ ≤ c := k
example (a b c : Nat) (h : a ≤ b) (k : b ≤ c) : a ≤ c := Nat.le_trans h k
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  have hq : Q := by
    exact h.right
  have hp := h.left
  exact ⟨hq, hp⟩
example (a b : Nat) (h : a = b) : b = a := (h).symm
example (a b : Nat) (h : a = 1) (k : b = 2) : a + 1 = b := by rw [h, k]
example : True := by decide`
  assert.deepEqual(await client.check(join(cwd, "PaperTest.lean"), src, 1), [])
  const ds = parseSource(src)
  const render = async (i: number) => compose(await traceProof(ds[i], client, 1))
  for (const i of [0, 1, 2]) {
    assert.deepEqual(complete(await render(i)).displays, [
      String.raw`\begin{aligned}a &\le b \\ &\le c\end{aligned}`,
    ])
  }
  assert.match(complete(await render(3)).text, /P \\land Q.*Q \\land P/)
  assert.match(complete(await render(4)).text, /reversing the two sides of a = b/)
  assert.match(complete(await render(5)).text, /a \+ 1 &= 1 \+ 1 .*&= 2 .*&= b/)
  assert.deepEqual(await render(6), [
    { missing: ds[6].position.line + 1, character: ds[6].steps[0].start.character },
  ])

  const trace = await traceProof(ds[0], client, 1)
  for (const terms of [
    ["a ≤ b", "d ≤ c"],
    ["a ≤ b", "b ≥ c"],
    ["a ≤ b", "b ≤ d"],
  ]) {
    assert.ok(compose([{ ...trace[0], terms }]).some((b) => "missing" in b))
  }
})

const project = process.cwd()
const soc = join(project, "Optimlib/Cone/SecondOrder")
const built = existsSync(
  join(project, ".lake/build/lib/lean/Optimlib/Cone/SecondOrder/SelfDuality.olean"),
)

test("Optimlib: self-duality and projection become continuous mathematical proofs", {
  skip: !built,
}, async (t) => {
  const client = new LeanClient(project)
  t.after(() => client.close())
  let version = 0
  async function load(name: string) {
    const file = join(soc, name + ".lean")
    const source = await readFile(file, "utf8")
    const diagnostics = await client.check(file, source, ++version)
    assert.deepEqual(
      diagnostics.filter((d) => d.severity === 1),
      [],
    )
    const ds = parseSource(source)
    return async (label: string) => {
      const d = ds.find((d) => d.name === label)
      assert.ok(d)
      return complete(compose(await traceProof(d, client, version)))
    }
  }
  const selfDual = await load("SelfDuality")
  const pointwise = await selfDual("mem_secondOrderCone_iff_inner_nonneg")
  assert.match(pointwise.text, /forward implication\. Assume .*Cauchy–Schwarz/s)
  assert.match(
    pointwise.text,
    /converse.*Suppose .* = 0.*Suppose .*\\ne 0.*positive factor.*In both cases/s,
  )
  assert.equal(pointwise.displays.length, 4)
  assert.match(pointwise.displays[0], /lvert.*\\le.*lVert.*\\le.*\\cdot/)
  assert.match(pointwise.displays[1], /langle x , y.*\\ge 0/)
  assert.match(pointwise.displays[2], /1 , 0.*= \{x\}_\{1\}/)
  assert.match(pointwise.displays[3], /- \{x\}_\{2\}.*-\s.*\\rVert \^\{2\}/)

  const dual = await selfDual("innerDual_secondOrderCone")
  assert.match(dual.text, /symmetry of the real inner product/)
  assert.match(dual.displays[0], /\\iff.*langle y , x.*\\iff.*langle x , y.*\\iff x \\in/)
  const projection = await (await load("Complementarity"))("secondOrderCone_projection_sub_eq_iff")
  assert.match(projection.displays[0], /\\Pi_.*\\iff.*\^\{\*\}.*\\iff.*y \\in K_.*= 0/)
})

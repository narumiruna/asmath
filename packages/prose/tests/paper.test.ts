import assert from "node:assert/strict"
import { existsSync } from "node:fs"
import { readFile } from "node:fs/promises"
import { join } from "node:path"
import test from "node:test"
import { fileToMarkdown } from "@narumitw/prose/markdown"
import katex from "katex"
import { LeanClient } from "../src/lean.ts"
import rules from "../src/paper.json" with { type: "json" }
import { type Block, compose } from "../src/paper.ts"
import { parseSource } from "../src/source.ts"
import { type Goal, type Trace, traceProof } from "../src/trace.ts"

function checkTemplate(name: string, value: unknown) {
  assert.ok(typeof value === "string" && value.trim(), `${name}: expected nonempty text`)
  assert.doesNotMatch(value.replace("{target}", ""), /[{}]/, `${name}: unexpected placeholder`)
}

test("paper templates contain nonempty text and at most one {target}", () => {
  for (const [section, table] of Object.entries(rules)) {
    for (const [key, value] of Object.entries(table)) checkTemplate(`${section}.${key}`, value)
  }
  for (const value of ["", "  ", null, 42, "{goal}", "{target} and {target}", "{target"]) {
    assert.throws(() => checkTemplate("finish.bad", value), /finish\.bad/)
  }
})

function goal(target: string, facts: Record<string, string> = {}): Goal {
  return { target, facts: new Map(Object.entries(facts)), branch: "" }
}

function step(text: string, before: Goal, ...after: Goal[]): Trace {
  const start = { line: 6, character: 4 }
  const end = { line: 6, character: 4 + text.length }
  return { step: { text, start, end }, before, after, terms: [], rewrites: [] }
}

test("closing tactics preserve prose, punctuation and inline math", () => {
  const definition = ["The two sides agree by definition."]
  const expansion = [
    "Expanding and collecting like terms gives ",
    { math: "x + x = 2 \\cdot x" },
    ".",
  ]
  const collection = [
    "Collecting terms and combining coefficients gives ",
    { math: "x - x = 0" },
    ".",
  ]
  for (const [text, target, paragraph] of [
    ["rfl", "x = x", definition],
    ["exact rfl", "x = x", definition],
    ["exact Iff.rfl", "P ↔ P", definition],
    ["assumption", "x ≤ y", ["This is precisely the hypothesis ", { math: "x \\le y" }, "."]],
    ["ring", "x + x = 2 * x", expansion],
    ["ring_nf", "x + x = 2 * x", expansion],
    ["norm_num", "2 + 2 = 4", ["Direct calculation gives ", { math: "2 + 2 = 4" }, "."]],
    ["abel", "x - x = 0", collection],
    ["module", "x - x = 0", collection],
    ["trivial", "True", ["The claim follows immediately."]],
  ] as const) {
    assert.deepEqual(compose([step(text, goal(target))]), [{ paragraph }], text)
  }
})

test("a closed goal is not an explanation of a simplification or linear combination", () => {
  for (const text of ["simp", "simp only [real_inner_comm]", "linarith [h]", "linarith only [h]"]) {
    assert.deepEqual(compose([step(text, goal("x ≤ y"))]), [{ missing: 7, character: 4 }])
  }
  const rewrite = step("rw [rule]", goal("f x = f y"))
  rewrite.rewrites = ["f y = f y"]
  assert.deepEqual(compose([rewrite]), [{ missing: 7, character: 4 }])
})

test("exact recognizes commutativity by theorem head but prefers a local hypothesis", () => {
  for (const prefix of ["", "Nat.", "Int.", "Real."]) {
    for (const [body, target, math] of [
      ["add_comm", "x + y = y + x", "x + y = y + x"],
      ["mul_comm x y", "x * y = y * x", "x \\cdot y = y \\cdot x"],
    ]) {
      const text = `exact ${prefix}${body}`
      assert.deepEqual(
        compose([step(text, goal(target))]),
        [{ paragraph: ["By commutativity, ", { math }, "."] }],
        text,
      )
    }
  }
  assert.deepEqual(compose([step("exact add_comm", goal("P", { add_comm: "P" }))]), [
    { paragraph: ["The hypotheses give ", { math: "P" }, "."] },
  ])
})

// A local predicate and its lemma can have the same checked names and term
// types as Mathlib's. Replay each example with and without those declarations.
function symmetricTerm(source: string, before: Goal, term: string, names: string[]) {
  const d = parseSource(source).at(-1)
  assert.ok(d?.bodyStart)
  const start = d.bodyStart
  const at = (offset: number) => ({ line: start.line, character: start.character + offset })
  const t = step(`exact ${d.body}`, before)
  t.step = { ...t.step, start, end: at(d.body.length) }
  t.terms = [term]
  t.provenance = {
    kind: "term",
    target: "declaration",
    references: names.map((name) => {
      const text = name.slice(name.lastIndexOf(".") + 1)
      const pos = d.body.indexOf(`.${text}`) + 1
      return { text, name, start: at(pos), end: at(pos + text.length) }
    }),
  }
  return compose([t], d)
}

test("antichain symmetry rejects a same-buffer predicate that holds for every set", () => {
  const explain = (prefix: string) =>
    symmetricTerm(
      `${prefix}
example (r : Nat → Nat → Prop) (s : Set Nat) (a : Nat) (h : IsAntichain r s)
    (ha : a ∈ s) (hr : r a a) : a = a := (h.eq ha ha hr).symm`,
      goal("a = a", {
        r: "ℕ → ℕ → Prop",
        s: "Set ℕ",
        a: "ℕ",
        h: "IsAntichain r s",
        ha: "a ∈ s",
        hr: "r a a",
      }),
      "a = a",
      ["IsAntichain.eq", "Eq.symm"],
    )
  assert.match(
    JSON.stringify(explain("import Mathlib.Order.Antichain")),
    /both belong to the antichain/,
  )
  const fake = explain(`import Mathlib.Data.Set.Basic
def IsAntichain (r : Nat → Nat → Prop) (s : Set Nat) : Prop := True
theorem IsAntichain.eq {r : Nat → Nat → Prop} {s : Set Nat} {a : Nat}
    (_h : IsAntichain r s) (_ha _hb : a ∈ s) (_hr : r a a) : a = a := rfl`)
  assert.ok("missing" in fake[0])
})

test("atom symmetry rejects a same-buffer predicate that only excludes bottom", () => {
  const explain = (prefix: string) =>
    symmetricTerm(
      `${prefix}
example (a : α) (ha : IsAtom a) (h : a ≤ a) : a ≠ ⊥ ↔ a = a :=
  (ha.ne_iff_eq_bot h).not_right.symm`,
      goal("a ≠ ⊥ ↔ a = a", {
        α: "Type",
        "inst✝¹": "PartialOrder α",
        "inst✝": "OrderBot α",
        a: "α",
        ha: "IsAtom a",
        h: "a ≤ a",
      }),
      "a ≠ a ↔ a = ⊥",
      ["IsAtom.ne_iff_eq_bot", "Iff.not_right", "Iff.symm"],
    )
  const order = "variable {α : Type} [PartialOrder α] [OrderBot α]"
  assert.match(JSON.stringify(explain(`import Mathlib.Order.Atoms\n${order}`)), /is an atom/)
  const fake = explain(`import Mathlib.Order.BoundedOrder.Basic
${order}
def IsAtom (a : α) : Prop := a ≠ ⊥
theorem IsAtom.ne_iff_eq_bot {a : α} (ha : IsAtom a) (_h : a ≤ a) : a ≠ a ↔ a = ⊥ :=
  iff_of_false (not_not_intro rfl) ha`)
  assert.ok("missing" in fake[0])
})

test("norm_num and ring_nf simplify rather than conclude when a new goal remains", () => {
  const next = goal("x = 4", { h: "x = 4" })
  for (const text of ["norm_num", "ring_nf"]) {
    assert.deepEqual(
      compose([step(text, goal("x = 2 + 2"), next), step("assumption", next)]),
      [
        {
          paragraph: [
            "After simplification, it suffices to prove ",
            { math: "x = 4" },
            ".",
            " ",
            "This is precisely the hypothesis ",
            { math: "x = 4" },
            ".",
          ],
        },
      ],
      text,
    )
  }
})

test("have with an inline tactic concludes the new fact, not the outer goal", () => {
  const next = goal("x = x", { h: "1 < 2" })
  assert.deepEqual(
    compose([step("have h : 1 < 2 := by norm_num", goal("x = x"), next), step("rfl", next)]),
    [
      {
        paragraph: [
          "Direct calculation gives ",
          { math: "1 < 2" },
          ".",
          " ",
          "The two sides agree by definition.",
        ],
      },
    ],
  )
})

test("unsupported targets, tactics and theorems preserve the source position", () => {
  for (const text of ["rfl", "trivial", "norm_num", "exact Iff.rfl", "exact add_comm"]) {
    assert.deepEqual(compose([step(text, goal("(x"))]), [{ missing: 7, character: 4 }], text)
  }
  for (const text of [
    "unknown",
    "toString",
    "exact toString",
    "exact unknown x",
    "exact Other.add_comm",
    "exact Nat.Int.mul_comm x y",
    "exact rfl x",
    "exact Iff.rfl P",
  ]) {
    assert.deepEqual(compose([step(text, goal("P"))]), [{ missing: 7, character: 4 }], text)
  }
})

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

  const article = await fileToMarkdown(join(soc, "Complementarity.lean"))
  const theorem = article
    .split("## ")
    .find((section) => section.startsWith("Theorem `secondOrderCone_projection_sub_eq_iff`"))
  assert.ok(theorem)
  assert.match(
    theorem.split("**Proof.**")[0],
    /Define the second-order cone.*metric projection.*\\Pi_\{K_\{E\}/s,
  )
})

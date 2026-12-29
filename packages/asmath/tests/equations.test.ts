import assert from "node:assert/strict"
import test from "node:test"
import katex from "katex"
import { refers } from "../src/declarations.ts"
import { structuralStatement } from "../src/equations.ts"
import { type Declaration, parseSource } from "../src/source.ts"
import { statementBlocks } from "../src/statements.ts"

const tree = `namespace Model
inductive Fork (A : Type*) where
  | vacant
  | sample (a : A)
  | join (cost : ℝ) (first second : Fork A)
namespace Fork
variable {X : Type*}`
const sets = `def labels : Fork X → Set X
  | .vacant => ∅
  | .sample x => {x}
  | .join _ l r => l.labels ∪ r.labels`
const validity = `def admissible (g : X → ℝ) : Fork X → Prop
  | .vacant | .sample _ => True
  | .join b l r => (∀ z ∈ l.labels ∪ r.labels, b ≤ g z) ∧ admissible g l ∧ admissible g r`
const finite = `theorem done (t : Fork X) : t.labels.Finite := by sorry`

function last(...source: string[]) {
  const d = parseSource(source.join("\n")).at(-1)
  assert.ok(d)
  return d
}

function prose(d: Declaration, hover?: string) {
  const blocks = statementBlocks(d, hover)
  assert.ok(blocks, d.name)
  function check(math: string) {
    katex.renderToString(math, { throwOnError: true, strict: "error", trust: false })
    return math
  }
  return blocks
    .map((b) => {
      if ("display" in b) return check(b.display)
      assert.ok("paragraph" in b)
      return b.paragraph.map((r) => (typeof r === "string" ? r : check(r.math))).join("")
    })
    .join("\n")
}

test("constructor fields and recursive calls are linked by binding and declaration identity", () => {
  const [data, values] = parseSource(`${tree}\n${sets}`)
  const type = structuralStatement(data)?.content
  assert.ok(type?.kind === "inductive")
  const sample = type.constructors[1].fields[0]
  assert.ok(refers(sample.type, type.parameters[0]))
  const pair = type.constructors[2].fields[1]
  assert.ok(pair.type.kind === "apply" && pair.type.head.definition === data)
  const f = structuralStatement(values)
  assert.ok(f?.content.kind === "equations")
  const [empty, single, combined] = f.content.cases
  assert.equal(empty.constructor.name, "vacant")
  assert.ok(single.value.kind === "singleton" && refers(single.value.element, single.args[0]))
  assert.ok(single.args[0].type && refers(single.args[0].type, f.bindings[0]))
  assert.equal(combined.args[0].name, "")
  const expr = combined.value
  assert.ok(expr.kind === "binary" && expr.op === "∪")
  for (const [i, call] of [expr.left, expr.right].entries()) {
    assert.ok(call.kind === "apply" && call.head.definition === values)
    assert.ok(refers(call.args[0], combined.args[i + 1]))
    assert.equal(combined.args[i + 1].type, f.content.domain)
  }
  assert.match(
    prose(data),
    /leaf.*vacant.*leaf.*sample.*a \\in A.*internal node.*join.*cost.*\\in \\mathbb\{R\}.*subtrees.*first.*second/s,
  )
  const hover = "```lean\nModel.Fork.labels.{u} {X : Type u} : Fork X → Set X\n```"
  for (const text of [prose(values), prose(values, hover)]) {
    assert.match(
      text,
      /labels\}\(t\) \\subseteq X.*vacant.*empty.*sample\}\(x\).*singleton.*\\\{x\\\}.*join.*union.*labels\}\(l\).*labels\}\(r\)/s,
    )
    assert.doesNotMatch(text, /disjoint|bound|\\mapsto|\\mid|\\_/)
  }
})

test("set operations and arguments follow the equations, not the constructor names", () => {
  const qualified = sets.replaceAll("| .", "| Fork.")
  assert.equal(prose(last(tree, qualified)), prose(last(tree, sets)))
  const changed = sets
    .replace("l.labels ∪ r.labels", "labels r ∩ (labels l)")
    .replace(".sample x => {x}", ".sample _ => ∅")
  const text = prose(last(tree, changed))
  assert.match(text, /sample.*empty.*intersection.*labels\}\(r\).*labels\}\(l\)/s)
  assert.doesNotMatch(text, /union|singleton/)
  const plain = `inductive Coin where | heads | tails
def side : Coin → Prop | .tails => False | .heads => True`
  const [coin, side] = parseSource(plain)
  assert.doesNotMatch(prose(coin), /subtree|leaf/)
  assert.match(prose(side), /tails.*never holds.*heads.*always holds/s)
})

test("grouped cases retain the quantified range, comparison direction and both recursive requirements", () => {
  const d = last(tree, sets, validity)
  const hover = "```lean\nModel.Fork.admissible.{u} {X : Type u} (g : X → ℝ) : Fork X → Prop\n```"
  for (const text of [prose(d), prose(d, hover)]) {
    assert.match(
      text,
      /vacant.*always holds.*sample.*always holds.*join.*b \\le g\(z\) for every z \\in .*labels\}\(l\) \\cup .*labels\}\(r\).*admissible\}\(g, l\).*admissible\}\(g, r\)/s,
    )
    assert.doesNotMatch(text, /disjoint|feasible|lower bound/)
  }
  const implied = validity.replace("∀ z ∈ l.labels ∪ r.labels,", "∀ z, z ∈ l.labels ∪ r.labels →")
  assert.equal(prose(last(tree, sets, implied)), prose(d))
  const changed = validity
    .replace("b ≤ g z", "g z < b")
    .replace("l.labels ∪ r.labels", "labels r")
    .replace(" ∧ admissible g l", "")
  const text = prose(last(tree, sets, changed))
  assert.match(text, /g\(z\) < b for every z \\in .*labels\}\(r\)/)
  assert.doesNotMatch(text, /\\le|labels\}\(l\)|admissible\}\(g, l\)/)
  const shadow = validity.replace("∀ z", "∀ l").replace("g z", "g l")
  assert.match(prose(last(tree, sets, shadow)), /g\(l'\).*every l' \\in .*labels\}\(l\)/)
})

test("finiteness is attached only to a resolved set-valued method on the right type", () => {
  for (const statement of [finite, finite.replace("t.labels.Finite", "Set.Finite (labels t)")]) {
    const d = last(tree, sets, statement)
    assert.match(prose(d), /The set .*labels\}\(t\) is finite/)
  }
  for (const changed of [
    "",
    `${sets}\n${sets}`,
    sets.replace("Set X", "Prop"),
    sets.replace("Fork X →", "List X →"),
    `def labels (n : ℕ) : Fork X → Set X := fun _ => ∅`,
    `${sets}\ndef _root_.Set.Finite := True`,
  ]) {
    assert.doesNotMatch(prose(last(tree, changed, finite)), /is finite/)
  }
})

test("partial, ill-scoped, overlapping and unsupported equations retain the fallback", () => {
  for (const changed of [
    sets.replace("| .sample x => {x}", ""),
    `${sets}\n  | .vacant => ∅`,
    `${sets}\n  | .sample x`,
    sets.replace(".vacant", "Other.vacant"),
    sets.replace(".vacant", "_"),
    sets.replace(".vacant", ".absent"),
    sets.replace(".join _ l r", ".join l r"),
    sets.replace(".join _ l r", ".join _ l l"),
    sets.replace(".sample x", ".sample (.sample x)"),
    sets.replace("{x}", "{y}"),
    sets.replace("{x}", "{}"),
    sets.replace("{x}", "{x, x}"),
    sets.replace("{x}", "{x"),
    sets.replace("{x}", "x.labels"),
    sets.replace("r.labels", "r.missing"),
    sets.replace("r.labels", "labels x"),
    sets.replace("r.labels", "labels r r"),
    sets.replace("r.labels", "by sorry"),
    sets.replace("r.labels", "r.labels ∩ l.labels"),
    sets.replace(".join _ l r", ".join _ labels r"),
    sets.replace("Set X", "Set ℝ"),
    sets.replace("Fork X", "Fork ℝ"),
    sets.replace("Fork X", "Option X"),
    sets.replace("Fork X", "Fork X X"),
    `local infix:65 " ∪ " => inter\n${sets}`,
    `def labels := True\n${sets}`,
    `variable (Fork : Type → Type)\n${sets}`,
  ])
    assert.equal(statementBlocks(last(tree, changed)), undefined, changed)
  for (const changed of [
    validity.replace("admissible g l", "admissible g b"),
    validity.replace("admissible g l", "admissible f l"),
    validity.replace("b ≤ g z", "b ≤ g b"),
    validity.replace("b ≤ g z", "l ≤ g z"),
    validity.replace("r.labels", "r.bad"),
    validity.replace("True", "sorry"),
    validity.replace(".sample _", ".sample g"),
  ]) {
    assert.equal(statementBlocks(last(tree, sets, changed)), undefined, changed)
  }
  assert.equal(statementBlocks(last(tree, validity)), undefined)
  assert.equal(statementBlocks(last(sets)), undefined)
})

test("indexed, dependent, malformed or ambiguous inductive declarations are not flattened", () => {
  for (const change of [
    tree.replace("Fork A)", "Fork ℝ)"),
    tree.replace("Fork A)", "List (Fork A))"),
    tree.replace("| vacant", "| vacant : Fork A"),
    tree.replace("| vacant", "| sample"),
    tree.replace("(a : A)", "(a : A) (u : a)"),
    tree.replace("(a : A)", "{a : A}"),
    tree.replace("(a : A)", "(a : A) (a : A)"),
    tree.replace("Type*) where", "Type*) : ℕ → Type where"),
    tree.replace("Type*) where", "Type*) : Prop where"),
  ]) {
    assert.equal(statementBlocks(last(change)), undefined, change)
    assert.equal(statementBlocks(last(change, sets)), undefined, change)
  }
  const ambiguous = `${tree.replace("namespace Fork\nvariable {X : Type*}", "")}\n${tree.replace("namespace Model", "")}`
  assert.equal(statementBlocks(last(ambiguous, sets)), undefined)
})

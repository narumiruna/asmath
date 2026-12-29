import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { leanFileToMarkdown } from "asmath/markdown"
import { extractFile, renderConclusion, renderProof } from "../src/ir.ts"
import { inventory } from "../tools/inventory.ts"
import { alignTheorems } from "../tools/lean-pilot.ts"

const project = process.cwd()
const file = resolve(project, "Mathlib/Order/MinMax.lean")
const skip = !existsSync(file) && "Run from a trusted Mathlib checkout"

test("MinMax links duals to source declarations, not internal proofs", { skip }, async () => {
  const input = readFileSync(file, "utf8")
  const { commands, errors, module } = inventory(input, file, project)
  assert.deepEqual(errors, [])
  assert.equal(module, "Mathlib.Order.MinMax")
  const { rows } = extractFile(input, file, project, module)
  const report = alignTheorems(commands, rows)
  assert.deepEqual(report.issues, [])

  const generated = report.generated ?? []
  const sources = new Map(report.theorems.map(({ id }) => [id.fullName, id]))
  const links = new Map(generated.map(({ source, id }) => [source, id.fullName]))
  assert.equal(links.size, generated.length)
  assert.equal(links.size, commands.filter((c) => c.dual).length)
  for (const { source, id } of generated) {
    const { commandIndex, fullName: target, selection } = id
    const command = commands[commandIndex]
    assert.equal(sources.get(source)?.commandIndex, commandIndex)
    assert.deepEqual(sources.get(source)?.selection, command.identifier)
    assert.deepEqual(command.dual, { source, target, selection })
  }

  const lines = input.split("\n")
  const selected = new Map<string, string>()
  for (const entry of [...report.theorems, ...generated]) {
    assert.ok("ir" in entry)
    const { commandIndex, fullName, selection } = entry.id
    assert.ok(fullName && !selected.has(fullName), fullName)
    assert.equal(entry.ir.name, fullName)
    const decl = commands[commandIndex].declarations.find((d) => d.name === fullName)
    assert.ok(decl?.proof, fullName)
    assert.deepEqual(decl.selection, selection)
    if (fullName === "max_idem" || fullName === "min_idem") assert.equal(decl.instance, true)
    const { start, end } = selection
    assert.equal(start.line, end.line)
    selected.set(fullName, lines[start.line].slice(start.character, end.character))
  }
  assert.equal(links.get("max_idem"), "min_idem")
  assert.equal(selected.get("max_idem"), "max_idem")
  assert.equal(selected.get("min_idem"), "to_dual")
  for (const [entries, op, noun] of [
    [report.theorems, "max", "maximum"],
    [generated, "min", "minimum"],
  ] as const) {
    const name = `${op}_idem`
    const entry = entries.find(({ id }) => id.fullName === name)
    assert.ok(entry && "ir" in entry, name)
    assert.deepEqual(entry.ir, {
      name,
      kind: "orderIdempotence",
      binders: [{ kind: "type" }, { kind: "linearOrder", domain: 0 }],
      args: [{ op, order: 1 }],
      proof: { rule: "self", lemma: `${op}_self`, definition: `${op}_def` },
    })
    assert.equal(
      renderConclusion(entry.ir),
      `For every element x of a linearly ordered set, ${op}(x, x) = x.`,
    )
    assert.equal(
      renderProof(entry.ir),
      `The ${noun} selects one of its two arguments. Both arguments are x, so the result is x.`,
    )
  }
  for (const [side, operand, id] of [
    ["left", "a", 2],
    ["right", "b", 3],
  ] as const) {
    const source = `le_of_max_le_${side}`
    const target = `le_of_le_min_${side}`
    assert.equal(links.get(source), target)
    for (const [entries, name, op] of [
      [report.theorems, source, "max"],
      [generated, target, "min"],
    ] as const) {
      const entry = entries.find(({ id }) => id.fullName === name)
      assert.ok(entry && "ir" in entry, name)
      const max = op === "max"
      const lemma = max ? `le_max_${side}` : `min_le_${side}`
      assert.deepEqual(entry.ir, {
        name,
        kind: "orderBound",
        binders: [
          { kind: "type" },
          { kind: "linearOrder", domain: 0 },
          ...["a", "b", "c"].map((name) => ({ kind: "element", domain: 0, name })),
          { kind: "bound", order: 1, op, operands: [2, 3], bound: 4 },
        ],
        args: max ? [id, 4] : [4, id],
        proof: {
          rule: "transitivity",
          theorem: max ? "le_trans" : "ge_trans",
          premises: [{ lemma }, { hypothesis: 5 }],
        },
      })
      const hypothesis = max ? "max(a, b) ≤ c" : "c ≤ min(a, b)"
      const goal = max ? `${operand} ≤ c` : `c ≤ ${operand}`
      assert.equal(
        renderConclusion(entry.ir),
        `Let a, b, and c belong to a linearly ordered set. Suppose ${hypothesis}. Then ${goal}.`,
      )
      assert.equal(
        renderProof(entry.ir),
        max
          ? `The maximum is at least ${operand}. By the hypothesis, ${operand} ≤ max(a, b) ≤ c.`
          : `The minimum is at most ${operand}. By the hypothesis, c ≤ min(a, b) ≤ ${operand}.`,
      )
    }
  }
  for (const [source, target, relation, side] of [
    ["le_max_of_le_left", "min_le_of_left_le", "le", "left"],
    ["le_max_of_le_right", "min_le_of_right_le", "le", "right"],
    ["lt_max_of_lt_left", "min_lt_of_left_lt", "lt", "left"],
    ["lt_max_of_lt_right", "min_lt_of_right_lt", "lt", "right"],
  ] as const) {
    assert.equal(links.get(source), target)
    const operand = side === "left" ? "b" : "c"
    const id = side === "left" ? 3 : 4
    const sign = relation === "le" ? "≤" : "<"
    for (const [entries, name, op] of [
      [report.theorems, source, "max"],
      [generated, target, "min"],
    ] as const) {
      const entry = entries.find(({ id }) => id.fullName === name)
      assert.ok(entry && "ir" in entry, name)
      const max = op === "max"
      const extremum = { op, order: 1, operands: [3, 4] }
      const comparison = max ? `le_max_${side}` : `min_le_${side}`
      assert.deepEqual(entry.ir, {
        name,
        kind: "extremumBound",
        binders: [
          { kind: "type" },
          { kind: "linearOrder", domain: 0 },
          ...["a", "b", "c"].map((name) => ({ kind: "element", domain: 0, name })),
          { kind: "comparison", order: 1, relation, args: max ? [2, id] : [id, 2] },
        ],
        relation,
        args: max ? [2, extremum] : [extremum, 2],
        proof:
          relation === "le"
            ? {
                rule: "latticeBound",
                lemma: max ? `le_sup_of_le_${side}` : `inf_le_of_${side}_le`,
                hypothesis: 5,
                comparison,
              }
            : {
                rule: "strictTransitivity",
                theorem: max ? "LT.lt.trans_le" : "LT.lt.trans_le'",
                premises: [{ hypothesis: 5 }, { lemma: comparison }],
              },
      })
      const hypothesis = max ? `a ${sign} ${operand}` : `${operand} ${sign} a`
      const goal = max ? `a ${sign} max(b, c)` : `min(b, c) ${sign} a`
      assert.equal(
        renderConclusion(entry.ir),
        `Let a, b, and c belong to a linearly ordered set. Suppose ${hypothesis}. Then ${goal}.`,
      )
      assert.equal(
        renderProof(entry.ir),
        max
          ? `The maximum is at least ${operand}. By the hypothesis, ${hypothesis} ≤ max(b, c).`
          : `The minimum is at most ${operand}. By the hypothesis, min(b, c) ≤ ${hypothesis}.`,
      )
    }
  }
  assert.equal(links.get("MonotoneOn.map_max"), "MonotoneOn.map_min")
  assert.equal(selected.get("MonotoneOn.map_max"), "MonotoneOn.map_max")
  assert.equal(links.get("max_min_distrib_left"), "min_max_distrib_left")
  assert.equal(links.get("le_max_of_le_left"), "min_le_of_left_le")
  assert.equal(selected.get("min_le_of_left_le"), "min_le_of_left_le")
  assert.equal(links.get("instLawfulOrderSup_mathlib"), "instLawfulOrderInf_mathlib")
  assert.equal(selected.get("instLawfulOrderSup_mathlib"), "instance")

  const article = await leanFileToMarkdown(file)
  const names = Array.from(article.matchAll(/^(?:## Theorem |- )`([^`]+)`/gm), (m) => m[1])
  assert.deepEqual(names.sort(), [...selected.keys()].sort())
  assert.ok(article.includes("## Theorem `min_idem`\n\nFor every element x"))
  assert.ok(article.includes("**Proof.** The minimum selects one of its two arguments."))
  assert.ok(article.includes("Suppose a < b. Then a < max(b, c)."))
  assert.ok(article.includes("By the hypothesis, min(b, c) ≤ b < a."))

  const helpers = commands.flatMap((c) => c.declarations).filter((d) => d.internal)
  const other = new Set(report.other.map((r) => r.conclusion.name))
  const unlocated = new Set(report.unlocated.map((r) => r.fullName))
  assert.ok(helpers.length > 0)
  for (const { name, selection } of helpers) {
    assert.ok(!selected.has(name), name)
    assert.ok((selection ? other : unlocated).has(name), name)
  }
})

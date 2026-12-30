import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { leanFileToMarkdown } from "@narumitw/prose/markdown"
import { extractFile } from "../src/ir.ts"
import { inventory } from "../tools/inventory.ts"
import { alignTheorems } from "../tools/lean-pilot.ts"

const project = process.cwd()
const file = resolve(project, "Mathlib/Order/MinMax.lean")
const skip = !existsSync(file) && "Run from a trusted Mathlib checkout"

const binders = (...names: string[]) => [
  { kind: "type" },
  { kind: "linearOrder", domain: 0 },
  ...names.map((name) => ({ kind: "element", domain: 0, name })),
]
const min = (a: unknown, b: unknown) => ({ op: "min", order: 1, operands: [a, b] })
const max = (a: unknown, b: unknown) => ({ op: "max", order: 1, operands: [a, b] })

// The duals retain the argument order but select the larger element in each case.
const distributions = [
  {
    name: "min_max_distrib_left",
    source: "max_min_distrib_left",
    lemma: "inf_sup_left",
    args: [min(2, max(3, 4)), max(min(2, 3), min(2, 4))],
    pair: [3, 4],
    select: [4, 3],
    equation: "min(a, max(b, c)) = max(min(a, b), min(a, c))",
    first: "If b ≤ c, then max(b, c) = c and min(a, b) ≤ min(a, c), so both sides equal min(a, c).",
    second:
      "If c ≤ b, then max(b, c) = b and min(a, c) ≤ min(a, b), so both sides equal min(a, b).",
  },
  {
    name: "max_min_distrib_left",
    lemma: "sup_inf_left",
    args: [max(2, min(3, 4)), min(max(2, 3), max(2, 4))],
    pair: [3, 4],
    select: [3, 4],
    equation: "max(a, min(b, c)) = min(max(a, b), max(a, c))",
    first: "If b ≤ c, then min(b, c) = b and max(a, b) ≤ max(a, c), so both sides equal max(a, b).",
    second:
      "If c ≤ b, then min(b, c) = c and max(a, c) ≤ max(a, b), so both sides equal max(a, c).",
  },
  {
    name: "min_max_distrib_right",
    source: "max_min_distrib_right",
    lemma: "inf_sup_right",
    args: [min(max(2, 3), 4), max(min(2, 4), min(3, 4))],
    pair: [2, 3],
    select: [3, 2],
    equation: "min(max(a, b), c) = max(min(a, c), min(b, c))",
    first: "If a ≤ b, then max(a, b) = b and min(a, c) ≤ min(b, c), so both sides equal min(b, c).",
    second:
      "If b ≤ a, then max(a, b) = a and min(b, c) ≤ min(a, c), so both sides equal min(a, c).",
  },
  {
    name: "max_min_distrib_right",
    lemma: "sup_inf_right",
    args: [max(min(2, 3), 4), min(max(2, 4), max(3, 4))],
    pair: [2, 3],
    select: [2, 3],
    equation: "max(min(a, b), c) = min(max(a, c), max(b, c))",
    first: "If a ≤ b, then min(a, b) = a and max(a, c) ≤ max(b, c), so both sides equal max(a, c).",
    second:
      "If b ≤ a, then min(a, b) = b and max(b, c) ≤ max(a, c), so both sides equal max(b, c).",
  },
]

test("MinMax translates both distributions, their duals and min_le_max", { skip }, async () => {
  const input = readFileSync(file, "utf8")
  const { commands, errors, module } = inventory(input, file, project)
  assert.deepEqual(errors, [])
  assert.equal(module, "Mathlib.Order.MinMax")
  const { rows } = extractFile(input, file, project, module)
  const report = alignTheorems(commands, rows)
  assert.deepEqual(report.issues, [])
  const article = await leanFileToMarkdown(file)
  const names = [...distributions.map(({ name }) => name), "min_le_max"]
  const listings = Array.from(article.matchAll(/^(## Theorem |- )`([^`]+)`/gm))
  assert.deepEqual(
    listings.filter((m) => names.includes(m[2])).map((m) => m[0]),
    names.map((name) => `## Theorem \`${name}\``),
  )

  const lines = input.split("\n")
  function check<T extends { name: string }>(
    ir: T,
    statement: string,
    proof: string,
    source?: string,
  ) {
    const { name } = ir
    const entries = source ? report.generated : report.theorems
    const entry = entries?.find(({ id }) => id.fullName === name)
    assert.ok(entry && "ir" in entry, name)
    const { commandIndex, selection } = entry.id
    const command = commands[commandIndex]
    assert.ok(selection)
    if (source) {
      assert.ok("source" in entry && entry.source === source)
      assert.deepEqual(command.dual, { source, target: name, selection })
      const owner = report.theorems.find(({ id }) => id.fullName === source)
      assert.equal(owner?.id.commandIndex, commandIndex)
    } else {
      assert.deepEqual(selection, command.identifier)
    }
    const { start, end } = selection
    assert.equal(start.line, end.line)
    assert.equal(lines[start.line].slice(start.character, end.character), source ? "to_dual" : name)
    assert.deepEqual(entry.ir, ir, name)
    assert.equal(entry.statement, statement, name)
    assert.equal(entry.proof, proof, name)
    const section = `## Theorem \`${name}\`\n\n${statement}\n\n**Proof.** ${proof}\n`
    assert.ok(article.includes(section), name)
  }

  for (const law of distributions) {
    const { name, source, lemma, args, pair, select, equation, first, second } = law
    const [x, y] = pair
    check(
      {
        name,
        kind: "extremumDistribution",
        binders: binders("a", "b", "c"),
        args,
        proof: {
          rule: "latticeDistribution",
          lemma,
          arguments: [2, 3, 4],
          cases: [
            { le: [x, y], select: select[0] },
            { le: [y, x], select: select[1] },
          ],
        },
      },
      `Let a, b, and c belong to a linearly ordered set. Then ${equation}.`,
      `${first} ${second} These cases cover every possibility.`,
      source,
    )
  }
  check(
    {
      name: "min_le_max",
      kind: "extremumComparison",
      binders: binders("a", "b"),
      args: [min(2, 3), max(2, 3)],
      proof: {
        rule: "transitivity",
        theorem: "le_trans",
        via: 2,
        premises: [{ lemma: "min_le_left" }, { lemma: "le_max_left" }],
      },
    },
    "Let a and b belong to a linearly ordered set. Then min(a, b) ≤ max(a, b).",
    "The minimum is at most a, and the maximum is at least a. Thus min(a, b) ≤ a ≤ max(a, b).",
  )
})

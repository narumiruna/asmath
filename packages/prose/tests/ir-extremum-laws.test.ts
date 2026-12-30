import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { leanFileToMarkdown } from "@narumitw/prose/markdown"
import { extractFile, renderConclusion, renderProof } from "../src/ir.ts"
import { inventory } from "../tools/inventory.ts"
import { alignTheorems } from "../tools/lean-pilot.ts"

const project = process.cwd()
const file = resolve(project, "Mathlib/Order/MinMax.lean")
const skip = !existsSync(file) && "Run from a trusted Mathlib checkout"

type Op = "min" | "max"
const element = (name: string) => ({ kind: "element", domain: 0, name })
const order = [{ kind: "type" }, { kind: "linearOrder", domain: 0 }]

function split(op: Op, renamed = false) {
  const [x, y] = renamed ? [3, 2] : [2, 3]
  const [p, q] = op === "min" ? [x, y] : [y, x]
  return {
    kind: "extremumCases",
    binders: [...order, ...(renamed ? ["y", "x"] : ["a", "b"]).map(element)],
    args: [
      { op, order: 1, operands: [x, y] },
      [
        { select: x, relation: "le", args: [p, q] },
        { select: y, relation: "lt", args: [q, p] },
      ],
    ],
    proof: {
      rule: "checkedSplit",
      theorem: "le_or_gt",
      cases: [
        { lemma: `${op}_eq_left`, select: x },
        { lemma: `${op}_eq_right`, select: y, weaken: "le_of_lt" },
      ],
    },
  }
}

function move(op: Op, renamed = false) {
  const [x, y, z] = renamed ? [3, 4, 2] : [2, 3, 4]
  const term = (...operands: unknown[]) => ({ op, order: 1, operands })
  return {
    kind: "extremumRearrangement",
    binders: [...order, ...(renamed ? ["z", "x", "y"] : ["a", "b", "c"]).map(element)],
    args: [term(term(x, y), z), term(term(x, z), y)],
    proof: {
      rule: "rewrite",
      steps: [
        { lemma: `${op}_assoc`, arguments: [x, y, z] },
        { lemma: `${op}_comm`, arguments: [y, z] },
        { lemma: `${op}_assoc`, arguments: [x, z, y], reverse: true },
      ],
    },
  }
}

function mapLaw(input: Op, mode: "local" | "preserve" | "reverse", renamed = false) {
  const local = mode === "local"
  const reverse = mode === "reverse"
  const output = reverse ? (input === "max" ? "min" : "max") : input
  const [f, s, a, b] = renamed ? ["g", "t", "x", "y"] : ["f", "s", "a", "b"]
  const [x, y] = local ? [6, 7] : [5, 6]
  const hypothesis = { kind: reverse ? "antitone" : "monotone", fn: 4, orders: [2, 3] }
  const lemma = (op: Op, side: string) =>
    local ? `${op}_eq_${side}` : `${op === "max" ? "sup" : "inf"}_of_le_${side}`
  const right = input === "max" ? [x, y] : [y, x]
  const left = right.toReversed()
  return {
    kind: "extremumMap",
    binders: [
      { kind: "type" },
      { kind: "type" },
      { kind: "linearOrder", domain: 0 },
      { kind: "linearOrder", domain: 1 },
      { kind: "function", domain: 0, codomain: 1, name: f },
      ...(local ? [{ kind: "set", domain: 0, name: s }] : []),
      element(a),
      element(b),
      ...(local
        ? [
            { ...hypothesis, set: 5 },
            { kind: "member", set: 5, element: x },
            { kind: "member", set: 5, element: y },
          ]
        : [hypothesis]),
    ],
    args: [
      { fn: 4, arg: { op: input, order: 2, operands: [x, y] } },
      {
        op: output,
        order: 3,
        operands: [
          { fn: 4, arg: x },
          { fn: 4, arg: y },
        ],
      },
    ],
    proof: {
      rule: "mapCases",
      theorem: "le_total",
      hypothesis: local ? 8 : 7,
      cases: [
        {
          le: right,
          imageLe: reverse ? left : right,
          select: y,
          input: lemma(input, "right"),
          output: lemma(output, "right"),
          ...(local ? { members: [9, 10] } : {}),
        },
        {
          le: left,
          imageLe: reverse ? right : left,
          select: x,
          input: lemma(input, "left"),
          output: lemma(output, "left"),
          ...(local ? { members: [10, 9] } : {}),
        },
      ],
    },
  }
}

test("renamed laws require the original proof path, orders and hypotheses", { skip }, () => {
  const source = readFileSync(
    new URL("../../prose-lean/Tests/ExtremumLaws.lean", import.meta.url),
    "utf8",
  )
  const { rows } = extractFile(source, "ProseExtremumLaws.lean", project)
  const byName = new Map(rows.map((row) => [row.conclusion.name, row]))
  function check(id: string, goal: object, incomplete = false) {
    const name = `ExtremumLawChecks.${id}`
    const row = byName.get(name)
    assert.ok(row, name)
    assert.equal(row.incomplete, incomplete, name)
    assert.deepEqual(row.conclusion, { name, ...goal }, name)
    if ("proof" in goal) assert.ok(renderProof(row.conclusion), name)
    return row.conclusion
  }
  for (const [op, suffix] of [
    ["min", "Low"],
    ["max", "High"],
  ] as const) {
    check(`split${suffix}`, split(op, true))
    check(`move${suffix}`, move(op, true))
    for (const mode of ["local", "preserve", "reverse"] as const) {
      check(`${mode}${suffix}`, mapLaw(op, mode, true))
    }
  }
  check("citeNestedSplit.source", split("min", true))
  for (const [id, reference, incomplete = false] of [
    ["citeSplit", "splitLow"],
    ["citeSplitHelper", "splitHigh"],
    ["citeNestedSplit", "citeNestedSplit.source"],
    ["unusedLaw", "splitLow"],
    ["citeMove", "moveLow"],
    ["backwardsMove", "moveLow"],
    ["citeLocal", "localHigh"],
    ["citePreserve", "preserveLow"],
    ["citeReverse", "reverseHigh"],
    ["unfinishedSplit", "splitHigh", true],
    ["unfinishedMove", "moveHigh", true],
    ["unfinishedLocal", "localLow", true],
    ["unfinishedPreserve", "preserveHigh", true],
    ["unfinishedReverse", "reverseLow", true],
  ] as const) {
    const original = byName.get(`ExtremumLawChecks.${reference}`)?.conclusion
    assert.ok(original && "proof" in original)
    const { name, proof, ...statement } = original
    const actual = check(id, statement, incomplete)
    assert.ok(renderConclusion(actual))
    assert.equal(renderConclusion(actual), renderConclusion(original))
    assert.equal(renderProof(actual), undefined)
  }
  for (const id of [
    "otherBoundary",
    "otherRelation",
    "extraSplit",
    "otherInner",
    "extraMove",
    "otherInput",
    "otherOutput",
    "otherOrders",
    "otherDirection",
    "extraMap",
    "reversedImages",
    "swappedMembers",
    "otherMembership",
    "restrictedReverse",
  ]) {
    check(id, { kind: "unsupported", args: [] })
  }
})

test("MinMax publishes ten checked laws with source and dual IDs", { skip }, async () => {
  const input = readFileSync(file, "utf8")
  const { commands, errors, module } = inventory(input, file, project)
  assert.deepEqual(errors, [])
  assert.equal(module, "Mathlib.Order.MinMax")
  const { rows } = extractFile(input, file, project, module)
  const report = alignTheorems(commands, rows)
  assert.deepEqual(report.issues, [])
  const entries = [...report.theorems, ...(report.generated ?? [])]
  assert.equal(entries.length, 60)
  const article = await leanFileToMarkdown(file)
  const ids = Array.from(article.matchAll(/^(?:## Theorem |- )`([^`]+)`/gm), (m) => m[1])
  assert.deepEqual(ids.sort(), entries.map((e) => e.id.fullName).sort())
  assert.equal(article.match(/^## Theorem /gm)?.length, 35)
  assert.equal(article.match(/^\*\*Proof\.\*\* /gm)?.length, 35)

  function check(name: string, goal: object, source?: string) {
    const entry = entries.find((e) => e.id.fullName === name)
    assert.ok(entry && "ir" in entry, name)
    const { commandIndex, selection } = entry.id
    const command = commands[commandIndex]
    if (source) {
      assert.ok("source" in entry && entry.source === source, name)
      assert.deepEqual(command.dual, { source, target: name, selection })
    } else {
      assert.ok(!("source" in entry), name)
      assert.deepEqual(selection, command.identifier)
    }
    assert.deepEqual(entry.ir, { name, ...goal }, name)
    const { statement, proof } = entry
    assert.ok(statement && proof, name)
    const section = `## Theorem \`${name}\`\n\n${statement}\n\n**Proof.** ${proof}\n`
    assert.ok(article.includes(section), name)
    return { statement, proof }
  }

  for (const op of ["min", "max"] as const) {
    const min = op === "min"
    const cases = check(`${op}_cases`, split(op), min ? undefined : "min_cases")
    assert.match(cases.statement, min ? /a ≤ b.*b < a/ : /b ≤ a.*a < b/)
    assert.match(cases.proof, /alternative|independent|separate|instead|another/i)
    assert.match(cases.proof, min ? /a ≤ b.*(b < a|a > b)/ : /b ≤ a.*(a < b|b > a)/)

    const rewrite = check(`${op}_right_comm`, move(op), min ? undefined : "min_right_comm")
    assert.ok(rewrite.statement.includes(`${op}(${op}(a, b), c) = ${op}(${op}(a, c), b)`))
    assert.ok(rewrite.proof.includes(`${op}(a, ${op}(b, c))`))
    assert.ok(rewrite.proof.includes(`${op}(a, ${op}(c, b))`))
    assert.match(rewrite.proof, /associat|regroup|parenthes/i)
    assert.match(rewrite.proof, /commut|swap|interchang|exchang/i)

    for (const [prefix, mode] of [
      ["MonotoneOn", "local"],
      ["Monotone", "preserve"],
      ["Antitone", "reverse"],
    ] as const) {
      const name = `${prefix}.map_${op}`
      const source = min ? `${prefix}.map_max` : undefined
      const { statement, proof } = check(name, mapLaw(op, mode), source)
      const reverse = mode === "reverse"
      const output = reverse ? (min ? "max" : "min") : op
      assert.ok(statement.includes(`f(${op}(a, b)) = ${output}(f(a), f(b))`), name)
      const direction = reverse
        ? /antiton|non[- ]?increas|revers/i
        : /monoton|non[- ]?decreas|preserv/i
      assert.match(statement, direction, name)
      if (mode === "local") {
        assert.match(statement, /\ba\b.*\bb\b.*\bs\b/, name)
        assert.match(statement, /∈|belong|in s|members/i, name)
      } else {
        assert.doesNotMatch(statement, /\bs\b/, name)
      }
      const forward = /a ≤ b.*f\(a\) ≤ f\(b\)/
      const backward = /b ≤ a.*f\(b\) ≤ f\(a\)/
      assert.match(proof, reverse ? /a ≤ b.*f\(b\) ≤ f\(a\)/ : forward, name)
      assert.match(proof, reverse ? /b ≤ a.*f\(a\) ≤ f\(b\)/ : backward, name)
    }
    assert.ok(article.includes(`- \`AntitoneOn.map_${op}\``))
  }
})

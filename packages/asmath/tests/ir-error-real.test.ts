import assert from "node:assert/strict"
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import test from "node:test"
import { extractFile, renderConclusion, renderProof } from "../src/ir.ts"

const project = process.cwd()
const skip =
  !existsSync(resolve(project, "Mathlib/Analysis/SpecialFunctions/Pow/Real.lean")) &&
  "Run from a trusted Mathlib checkout"

function variables(nat: string, ...reals: string[]) {
  return [{ kind: "nat", name: nat }, ...reals.map((name) => ({ kind: "real", name }))]
}

const division = {
  kind: "errorBound",
  binders: [
    ...variables("n", "A", "tol", "x"),
    { kind: "positive", arg: 0 },
    { kind: "positive", arg: 2 },
    { kind: "le", args: [3, { div: [1, { cast: 0 }] }] },
    { kind: "le", args: [{ div: [1, 2] }, { cast: 0 }] },
  ],
  args: [3, 2],
}
const divProof = {
  rule: "transitivity",
  theorem: "LE.le.trans",
  first: 6,
  steps: [
    { lemma: "div_le_iff₀'", direction: "mp", positive: 5, source: 7 },
    { lemma: "div_le_iff₀", direction: "mpr", positive: { lemma: "Nat.cast_pos", source: 4 } },
  ],
}
const geometric = {
  kind: "errorBound",
  binders: [
    ...variables("k", "B", "p", "ε", "y"),
    { kind: "positive", arg: 2 },
    { kind: "belowOne", arg: 2 },
    { kind: "positive", arg: 1 },
    { kind: "positive", arg: 3 },
    { kind: "le", args: [4, { mul: [{ pow: [2, 0] }, 1] }] },
    { kind: "le", args: [{ div: [{ log: { div: [3, 1] } }, { log: 2 }] }, { cast: 0 }] },
  ],
  args: [4, 3],
}
const geoProof = {
  rule: "transitivity",
  theorem: "LE.le.trans",
  first: 9,
  steps: [
    {
      lemma: "div_le_iff_of_neg",
      direction: "mp",
      negative: { lemma: "Real.log_neg", sources: [5, 6] },
      source: 10,
    },
    {
      lemma: "Real.pow_le_iff_le_log",
      direction: "mpr",
      base: 5,
      positive: { lemma: "div_pos", sources: [8, 7] },
    },
    { lemma: "le_div_iff₀", direction: "mp", positive: 7 },
  ],
}

test("real error bounds check every hypothesis and proof application", { skip }, () => {
  const source = readFileSync(
    new URL("../../asmath-lean/Tests/ErrorBounds.lean", import.meta.url),
    "utf8",
  )
  const { rows } = extractFile(source, "AsMathErrorBounds.lean", project)
  function check(local: string, expected: object, incomplete = false) {
    const name = `ErrorBoundChecks.${local}`
    const row = rows.find(({ conclusion }) => conclusion.name === name)
    assert.ok(row, name)
    assert.equal(row.incomplete, incomplete, name)
    assert.deepEqual(row.conclusion, { name, ...expected })
    return row.conclusion
  }

  const div = check("reciprocal", { ...division, proof: divProof })
  check("reciprocalGreek", {
    ...division,
    binders: [...variables("n", "A", "ε", "r"), ...division.binders.slice(4)],
    proof: divProof,
  })
  const geo = check("decay", { ...geometric, proof: geoProof })
  check("decayAscii", {
    ...geometric,
    binders: [...variables("m", "D", "a", "e", "z"), ...geometric.binders.slice(5)],
    proof: geoProof,
  })
  assert.equal(
    renderConclusion(div),
    "Let n be a positive natural number and let A, tol, and x be real numbers with tol > 0. If x ≤ A / n and A / tol ≤ n, then x ≤ tol.",
  )
  assert.match(renderProof(div) ?? "", /A ≤ tol · n\..*Hence x ≤ A \/ n ≤ tol\./)
  assert.equal(
    renderConclusion(geo),
    "Let k be a nonnegative integer and let B, p, ε, and y be real numbers with 0 < p < 1, B > 0, and ε > 0. Write ln for the natural logarithm. If y ≤ (p^k) · B and ln(ε / B) / ln(p) ≤ k, then y ≤ ε.",
  )
  assert.match(
    renderProof(geo) ?? "",
    /ln\(p\) < 0\..*reverses.*k · ln\(p\) ≤ ln\(ε \/ B\).*p\^k ≤ ε \/ B/,
  )

  for (const suffix of ["Div", "Geo"]) {
    const goal = suffix === "Div" ? division : geometric
    for (const prefix of ["cited", "changed", "draft"]) {
      const row = check(prefix + suffix, goal, prefix === "draft")
      assert.equal(renderProof(row), undefined)
    }
  }

  for (const name of ["extraDiv", "strictCount", "otherDiv", "otherCast"]) {
    check(name, { kind: "le", args: ["x", "tol"] })
  }
  check("reserved", { kind: "le", args: ["r", "log"] })
  for (const name of ["extraGeo", "swappedRatio", "otherOne", "otherPower", "otherOrder"]) {
    check(name, { kind: "le", args: ["y", "ε"] }, name === "swappedRatio")
  }
})

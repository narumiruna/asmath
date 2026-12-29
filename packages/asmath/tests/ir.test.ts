import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { resolve } from "node:path"
import test, { type TestContext } from "node:test"
import { extractorPath } from "../src/extractor.ts"
import { decodeConclusions, extractConclusions, renderConclusion, renderProof } from "../src/ir.ts"

test("order IR rejects unknown kinds, malformed arguments and incomplete output", () => {
  for (const json of [
    '[{"name":"p","kind":"other","args":["a","b"]}]',
    '[{"name":"p","kind":"meetEqBot","args":["a"]}]',
    '[{"name":"p","kind":"leastUpperBound","args":["s",1]}]',
    '[{"name":"p","kind":"unsupported","args":["a","b"]}]',
    '[{"name":"p"',
  ]) {
    assert.throws(() => decodeConclusions(json))
  }
})

test("order IR keeps the set and point distinct and leaves unsupported conclusions untranslated", () => {
  const [bound, gap] = decodeConclusions(`[
    {"name":"bound","kind":"leastUpperBound","args":["S","y"]},
    {"name":"gap","kind":"unsupported","args":[]}
  ]`)
  assert.equal(renderConclusion(bound), "y is a least upper bound of S.")
  assert.equal(renderConclusion(gap), undefined)
})

function fact(name: string, left: string, right: string) {
  return { name, args: [left, right] }
}

function step(left: unknown, right: unknown) {
  return { rule: "transitivity", premises: [left, right] }
}

const ab = fact("ab", "a", "b")
const bc = fact("bc", "b", "c")
const cd = fact("cd", "c", "d")
const ac = { args: ["a", "c"], proof: step(ab, bc) }
const ce = { args: ["c", "e"], proof: step(cd, fact("de", "d", "e")) }
const balanced = step(ac, ce)
const abc = "Since a ≤ b and b ≤ c, transitivity gives a ≤ c."
const cde = "Since c ≤ d and d ≤ e, transitivity gives c ≤ e."
const balancedText = `${abc} ${cde} Combining a ≤ c with c ≤ e, we obtain a ≤ e.`

test("an inequality alone is not evidence for transitivity", () => {
  const goal = { kind: "le", args: ["a", "c"] }
  const proof = step(fact("h", "a", "b"), fact("k", "b", "c"))
  const rows = [
    { ...goal, name: "withProof", proof },
    { ...goal, name: "withoutProof" },
  ]
  const [explained, gap] = decodeConclusions(JSON.stringify(rows))
  assert.equal(renderProof(explained), abc)
  assert.equal(renderConclusion(gap), renderConclusion(explained))
  assert.equal(renderProof(gap), undefined)
})

test("order IR preserves both branches and explains them before the parent step", () => {
  const row = { name: "balanced", kind: "le", args: ["a", "e"], proof: balanced }
  const [decoded] = decodeConclusions(JSON.stringify([row]))
  assert.deepEqual(decoded, row)
  assert.equal(renderProof(decoded), balancedText)
})

test("order IR rejects malformed or mismatched proof evidence", () => {
  const given = fact("ac", "a", "c")
  for (const [kind, rule, premises] of [
    ["le", "assumption", [given, given]],
    ["le", "transitivity", [given]],
    ["le", "transitivity", [ab, fact("dc", "d", "c")]],
    ["le", "transitivity", [ab, fact("bd", "b", "d")]],
    ["le", "assumption", [ab]],
    ["disjoint", "assumption", [given]],
    ["le", "unknown", [given]],
  ]) {
    const row = { name: "p", kind, args: ["a", "c"], proof: { rule, premises } }
    const json = JSON.stringify([row])
    assert.throws(() => decodeConclusions(json), json)
  }
})

test("order IR rejects invalid derived premises even when the outer step matches", () => {
  for (const left of [
    { ...ac, proof: step(ab, fact("dc", "d", "c")) },
    { ...ac, proof: step(fact("db", "d", "b"), bc) },
    { ...ac, proof: step(ab, fact("bd", "b", "d")) },
    { ...ac, proof: { rule: "transitivity", premises: [ab] } },
    { ...ac, proof: { rule: "assumption", premises: [fact("given", "a", "c")] } },
    { args: ["a", "c"] },
    { ...ac, name: "ac" },
  ]) {
    const row = { name: "p", kind: "le", args: ["a", "d"], proof: step(left, cd) }
    const json = JSON.stringify([row])
    assert.throws(() => decodeConclusions(json), json)
  }
})

function add(x: unknown, y: unknown) {
  return { add: [x, y] }
}

test("a shift must preserve the premise and add the same term on the indicated side", () => {
  const k = { nat: "9007199254740993" }
  const proof = { rule: "addRight", premises: [ab] }
  const row = { name: "large", kind: "le", args: [add("a", k), add("b", k)], proof }
  const [valid] = decodeConclusions(JSON.stringify([row]))
  assert.equal(renderConclusion(valid), "a + 9007199254740993 ≤ b + 9007199254740993")
  for (const change of [
    { args: [add("a", k), add("b", "c")] },
    { args: [add("a", k), add("c", k)] },
    { args: [add("a", k), add(k, "b")] },
    { proof: { ...proof, rule: "addLeft" } },
    { proof: { ...proof, premises: [ab, bc] } },
    ...[{ nat: -1 }, { nat: "01" }, { nat: "1", add: ["x", "y"] }, { add: ["x"] }].map((bad) => ({
      args: [add("a", bad), add("b", bad)],
    })),
  ]) {
    const json = JSON.stringify([{ ...row, ...change }])
    assert.throws(() => decodeConclusions(json), json)
  }
})

test("adding inequalities preserves both ordered pairs", () => {
  const goal = { kind: "le", name: "pair", args: [add("a", "c"), add("b", "d")] }
  function decode(premises: unknown[]) {
    return decodeConclusions(JSON.stringify([{ ...goal, proof: { rule: "addBoth", premises } }]))
  }
  assert.equal(renderProof(decode([ab, cd])[0]), "Adding a ≤ b and c ≤ d gives a + c ≤ b + d.")
  for (const wrong of [[cd, ab], [ab], [ab, bc], [ab, fact("dc", "d", "c")]]) {
    assert.throws(() => decode(wrong))
  }
})

const skip = !existsSync("Mathlib/Order/Disjoint.lean") && "Run from a trusted Mathlib checkout"

test("Lean combines Nat addition and transitivity without assuming a rule from the goal", {
  skip,
}, (t) => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/Mixed.lean")
  const rows = extractConclusions(readFileSync(fixture, "utf8"), process.cwd())
  const actual = rows.map((row) => [row.name, renderConclusion(row), renderProof(row)])
  const sum = "a + 1 ≤ d + 1"
  assert.deepEqual(actual, [
    [
      "shifted",
      sum,
      `${abc} Combining a ≤ c with c ≤ d, we obtain a ≤ d. Adding 1 to both sides gives ${sum}.`,
    ],
    ["shiftedLeft", "k + a ≤ k + b", "Adding k to both sides of a ≤ b gives k + a ≤ k + b."],
    ["givenSum", sum, `The inequality ${sum} is a hypothesis.`],
    [
      "addedTwice",
      "a + (k + 2) ≤ b + (k + 2)",
      "Adding k + 2 to both sides of a ≤ b gives a + (k + 2) ≤ b + (k + 2).",
    ],
    [
      "insideChain",
      "a + k ≤ c + k",
      "Adding k to both sides of a ≤ b gives a + k ≤ b + k. Adding k to both sides of b ≤ c gives b + k ≤ c + k. Combining a + k ≤ b + k with b + k ≤ c + k, we obtain a + k ≤ c + k.",
    ],
    ["opaqueSum", "a + k ≤ b + k", undefined],
    ["independentSums", "a + c ≤ b + d", "Adding a ≤ b and c ≤ d gives a + c ≤ b + d."],
    [
      "pairChain",
      "a + (x + k) ≤ c + (y + k)",
      `${abc} Adding k to both sides of x ≤ y gives x + k ≤ y + k. Adding a ≤ c and x + k ≤ y + k gives a + (x + k) ≤ c + (y + k).`,
    ],
    ["pairGiven", "a + c ≤ b + d", "The inequality a + c ≤ b + d is a hypothesis."],
    ["pairGap", "a + x ≤ b + y", undefined],
    ["productNotation", undefined, undefined],
    ["customOne", undefined, undefined],
    ["customOrder", undefined, undefined],
    ["ordinaryOrder", "a ≤ c", abc],
  ])
  for (const [name, goal, proof] of actual)
    t.diagnostic(`${name}: ${proof ?? goal ?? "unsupported"}`)
})

test("tactic and term proofs share explanations only with matching evidence", { skip }, (t) => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/Tactics.lean")
  const rows = extractConclusions(readFileSync(fixture, "utf8"), process.cwd())
  const pair = "Adding a ≤ b and c ≤ d gives a + c ≤ b + d."
  const fixedRight = "Adding k to both sides of a ≤ b gives a + k ≤ b + k."
  const fixedLeft = "Adding k to both sides of a ≤ b gives k + a ≤ k + b."
  assert.deepEqual(
    rows.map((row) => [row.name, renderProof(row)]),
    [
      ["directPair", pair],
      ["appliedPair", pair],
      ["congrPair", pair],
      [
        "omegaPair",
        "Suppose b + d < a + c. Adding a ≤ b and c ≤ d to this inequality and cancelling common terms gives 0 < 0, a contradiction.",
      ],
      ["congrRight", fixedRight],
      ["congrLeft", fixedLeft],
      ["fakeRule", undefined],
      ["mathlibRight", fixedRight],
      ["mathlibLeft", fixedLeft],
      ["givenRefl", "Adding a ≤ b and k ≤ k gives a + k ≤ b + k."],
    ],
  )
  for (const row of rows) {
    assert.equal(row.kind, "le")
    t.diagnostic(`${row.name}: ${renderProof(row) ?? renderConclusion(row)}`)
  }
})

function combine(left: unknown, right: unknown, m = "1", n = "1") {
  return { combine: { left, right, m, n } }
}

function arithmetic(args: unknown[], certificate: unknown) {
  const row = { name: "p", kind: "le", args, proof: { rule: "sumContradiction", certificate } }
  return decodeConclusions(JSON.stringify([row]))[0]
}

test("a contradiction must cancel variables and leave a strictly impossible bound", () => {
  const chain = combine({ given: ab }, { given: bc })
  const valid = arithmetic(["a", "c"], combine(chain, "negated"))
  assert.equal(
    renderProof(valid),
    "Suppose c < a. Adding a ≤ b and b ≤ c to this inequality and cancelling common terms gives 0 < 0, a contradiction.",
  )
  for (const invalid of [
    combine(combine({ given: ab }, { given: cd }), "negated"),
    combine(combine({ given: ab }, chain), "negated"),
    combine({ given: { ...ac, name: "ac" } }, "negated"),
    combine({ given: { ...ac, proof: step(ab, cd) } }, "negated"),
    combine(chain, { divide: { source: "negated" } }),
    combine(chain, combine("negated", "negated")),
    combine(chain, "negated", "2"),
    combine(chain, "negated", "0"),
    combine(chain, "negated", "-1"),
    chain,
  ])
    assert.throws(() => arithmetic(["a", "c"], invalid))
  assert.throws(() => arithmetic(["a", "a"], "negated"))
  assert.throws(() => arithmetic([add("a", { nat: "1" }), "b"], combine({ given: ab }, "negated")))
})

test("ordinary and arithmetic steps share one expansion budget", () => {
  const certificate = combine(combine({ given: ab }, { given: bc }), "negated")
  const row = { name: "p", kind: "le", args: ["a", "c"] }
  let proof: unknown = { rule: "sumContradiction", certificate }
  const extend = () => step({ args: row.args, proof }, fact("cc", "c", "c"))
  // One contradiction, five certificate nodes, and 58 transitivity steps.
  for (let i = 0; i < 58; ++i) proof = extend()
  assert.doesNotThrow(() => decodeConclusions(JSON.stringify([{ ...row, proof }])))
  assert.throws(() => decodeConclusions(JSON.stringify([{ ...row, proof: extend() }])))
})

test("integer division rounds a negative upper bound down and checks the weight exactly", () => {
  const scaled = arithmetic(
    [add("a", "a"), add("b", "b")],
    combine({ divide: { source: "negated" } }, { given: ab }),
  )
  assert.match(renderProof(scaled) ?? "", /dividing b \+ b \+ 1 ≤ a \+ a by 2 gives b \+ 1 ≤ a/)
  const k = "9007199254740993"
  const valid = arithmetic(["a", "b"], combine({ given: ab }, "negated", k, k))
  assert.match(renderProof(valid) ?? "", /9007199254740993 ≤ 0/)
  assert.throws(() =>
    arithmetic(["a", "b"], combine({ given: ab }, "negated", "9007199254740992", k)),
  )
})

test("arithmetic certificates keep the hypotheses used, not every available hypothesis", {
  skip,
}, (t) => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/Arithmetic.lean")
  const rows = extractConclusions(readFileSync(fixture, "utf8"), process.cwd())
  const actual = rows.map((row) => {
    assert.equal(row.kind, "le")
    const evidence = row.proof?.premises.map((p) => ("name" in p ? p.name : undefined))
    t.diagnostic(`${row.name}: ${renderProof(row) ?? renderConclusion(row)}`)
    return [row.name, row.proof?.rule, evidence]
  })
  assert.deepEqual(actual, [
    ["spare", "sumContradiction", ["ab", "cd"]],
    ["haveResult", "assumption", ["sum"]],
    ["cross", "sumContradiction", ["ad", "cb"]],
    ["path", "sumContradiction", ["ab", "bc"]],
    ["offset", "sumContradiction", ["ab", "bc"]],
    ["twoPaths", "sumContradiction", ["ab", "bd"]],
    ["scaled", "sumContradiction", ["ab"]],
    ["divide", "sumContradiction", ["h"]],
    ["roundDown", "sumContradiction", ["h"]],
    ["weighted", "sumContradiction", ["ab", "cd"]],
    ["larger", "sumContradiction", ["ab"]],
    ["reverseDouble", "sumContradiction", ["ab"]],
    ["nestedOmega", "addRight", [undefined]],
    ["bothOmega", "addBoth", [undefined, undefined]],
    ["omegaUsesHave", "sumContradiction", ["cd", undefined]],
    ["hiddenInput", undefined, undefined],
  ])
  const byName = Object.fromEntries(rows.map((r) => [r.name, renderProof(r)]))
  assert.match(byName.roundDown ?? "", /by 2 gives a ≤ b/)
  assert.match(byName.weighted ?? "", /2 times \(a ≤ b\).*gives d \+ 1 ≤ c/)
  assert.match(byName.larger ?? "", /3 ≤ 0/)
  assert.match(byName.reverseDouble ?? "", /by 3 gives b \+ 1 ≤ a.*by 2 gives a ≤ b/)
  assert.match(
    byName.nestedOmega ?? "",
    /Thus a ≤ c\. Adding k to both sides gives a \+ k ≤ c \+ k/,
  )
  assert.match(byName.bothOmega ?? "", /Thus a ≤ c\..*Thus x ≤ z\. Adding a ≤ c and x ≤ z/)
  assert.ok(byName.omegaUsesHave?.startsWith(`${abc} Suppose d < a.`))
  assert.equal(byName.hiddenInput, undefined)
})

test("Lean resolves notation and checks the instances used by disjoint_iff", { skip }, (t) => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/Order.lean")
  const rows = extractConclusions(readFileSync(fixture, "utf8"), process.cwd())
  const actual = rows.map((row) => [row.name, renderConclusion(row)])
  assert.deepEqual(actual, [
    ["lub", "x is a least upper bound of s."],
    ["glb", "x is a greatest lower bound of s."],
    ["redirected", "x is a greatest lower bound of s."],
    ["escaped", "x is a least upper bound of s."],
    ["Demo.custom", undefined],
    ["singleOrder", "a ⊓ b = ⊥"],
    ["competingOrder", "Disjoint(a, b)"],
    ["competingMeet", "Disjoint(a, b)"],
    ["extraClass", "a ⊓ b = ⊥"],
  ])
  for (const [name, result] of actual) t.diagnostic(`${name}: ${result ?? "unsupported"}`)
})

test("Lean preserves transitivity steps and hypotheses in proof order", { skip }, (t) => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/Proof.lean")
  const rows = extractConclusions(readFileSync(fixture, "utf8"), process.cwd())
  const actual = rows.map((row) => {
    assert.equal(row.kind, "le")
    return [row.name, row.args, renderConclusion(row), renderProof(row), row.proof]
  })
  const xyz = "Since x ≤ y and y ≤ z, transitivity gives x ≤ z."
  const demo = step(fact("h₁", "a", "b"), fact("h₂", "b", "c"))
  const reordered = step(fact("xy", "x", "y"), fact("yz", "y", "z"))
  const given = { rule: "assumption", premises: [fact("ac", "a", "c")] }
  const left = step(ac, cd)
  const right = step(ab, { args: ["b", "d"], proof: step(bc, cd) })
  const bcd = "Since b ≤ c and c ≤ d, transitivity gives b ≤ d."
  const leftText = `${abc} Combining a ≤ c with c ≤ d, we obtain a ≤ d.`
  const rightText = `${bcd} Combining a ≤ b with b ≤ d, we obtain a ≤ d.`
  assert.deepEqual(actual, [
    ["demo", ["a", "c"], "a ≤ c", abc, demo],
    ["reordered", ["x", "z"], "x ≤ z", xyz, reordered],
    ["dotted", ["a", "c"], "a ≤ c", abc, ac.proof],
    ["calculation", ["a", "c"], "a ≤ c", abc, ac.proof],
    ["given", ["a", "c"], "a ≤ c", "The inequality a ≤ c is a hypothesis.", given],
    ["shadowed", ["a", "c"], "a ≤ c", undefined, undefined],
    ["nested", ["a", "d"], "a ≤ d", leftText, left],
    ["nestedRight", ["a", "d"], "a ≤ d", rightText, right],
    ["balanced", ["a", "e"], "a ≤ e", balancedText, balanced],
    ["longCalc", ["a", "d"], "a ≤ d", leftText, left],
    ["hiddenLeft", ["a", "d"], "a ≤ d", undefined, undefined],
    ["hiddenRight", ["a", "d"], "a ≤ d", undefined, undefined],
    ["byHave", ["a", "d"], "a ≤ d", leftText, left],
  ])
  for (const [name, , goal, proof] of actual) {
    t.diagnostic(`${name}: ${proof ?? `${goal} (no explanation)`}`)
  }
})

test("the expansion limit counts steps across both branches of a reused proof", { skip }, () => {
  // Doubling the chain six times produces 63 transitivity steps.
  const chain = Array.from(
    { length: 6 },
    (_, i) => `  have h${i + 1} := Nat.le_trans h${i} h${i}`,
  ).join("\n")
  const input = `theorem within (a : Nat) (h0 : a ≤ a) : a ≤ a := by
${chain}
  exact Nat.le_trans h6 h0
theorem over (a : Nat) (h0 : a ≤ a) : a ≤ a := by
${chain}
  exact Nat.le_trans (Nat.le_trans h6 h0) h0`
  const [within, over] = extractConclusions(input, process.cwd())
  assert.equal(renderProof(within)?.split(". ").length, 64)
  assert.equal(renderProof(over), undefined)
  assert.equal(renderConclusion(over), "a ≤ a")
})

test("a theorem reference must prove the same inequality and retain its evidence", () => {
  const row = { name: "p", kind: "le", args: ["a", "c"] }
  function decode(theorem: unknown, premises: unknown[]) {
    const proof = { rule: "reference", theorem, premises }
    return decodeConclusions(JSON.stringify([{ ...row, proof }]))[0]
  }
  assert.equal(renderProof(decode("relay", [ac])), `Expanding relay: ${abc}`)
  for (const bad of [[], [ab], [ac, ac], [{ ...ac, proof: step(ab, cd) }]]) {
    assert.throws(() => decode("relay", bad))
  }
  assert.throws(() => decode("", [ac]))
  assert.throws(() => decode(0, [ac]))
})

test("Lean expands visible theorems with the arguments actually used", { skip }, (t) => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/References.lean")
  const rows = extractConclusions(readFileSync(fixture, "utf8"), process.cwd())
  const proofs = Object.fromEntries(rows.map((r) => [r.name, renderProof(r)]))
  assert.equal(rows.length, 10)
  assert.equal(
    proofs.chainViaRelay,
    `Expanding relay: ${abc} Combining a ≤ c with c ≤ d, we obtain a ≤ d.`,
  )
  assert.equal(proofs.viaGiven, "Expanding keep: The inequality a ≤ c is a hypothesis.")
  assert.ok(proofs.viaOmega?.startsWith(`Expanding shiftByOmega: ${abc} Suppose c + k < a + k.`))
  assert.equal(proofs.viaUnknown, undefined)
  assert.equal(proofs.usingTrans, `Expanding viaUnknown: ${abc}`)
  assert.equal(proofs.usingGiven, "Expanding viaUnknown: The inequality a ≤ c is a hypothesis.")
  const abstract = rows.find((r) => r.name === "passingThrough")
  assert.ok(abstract)
  assert.equal(renderConclusion(abstract), "a ≤ c")
  assert.equal(renderProof(abstract), undefined)
  for (const row of rows) t.diagnostic(`${row.name}: ${renderProof(row) ?? renderConclusion(row)}`)
})

function compileModule(t: TestContext, name: string, source: string) {
  const root = resolve(import.meta.dirname, "../../asmath-lean")
  const out = mkdtempSync(resolve(tmpdir(), "asmath-ir-"))
  t.after(() => rmSync(out, { recursive: true, force: true }))
  const prefix = resolve(out, name)
  writeFileSync(`${prefix}.lean`, source)
  execFileSync("lake", ["env", "lean", "-R", out, "-o", `${prefix}.olean`, `${prefix}.lean`], {
    cwd: root,
    timeout: 120_000,
  })
  function run(input: string) {
    const json = execFileSync("lake", ["env", extractorPath(root)], {
      cwd: root,
      input,
      timeout: 120_000,
      encoding: "utf8",
      env: { ...process.env, LEAN_PATH: out },
    })
    return decodeConclusions(json)
  }
  return { run, artifact: (ext: string) => readFileSync(prefix + ext) }
}

test("module imports do not invent a proof from the published theorem type", { skip }, (t) => {
  const fixture = resolve(import.meta.dirname, "../../asmath-lean/Tests/References.lean")
  const compiled = compileModule(t, "References", readFileSync(fixture, "utf8"))
  function run(header: string) {
    return compiled.run(`${header}
public theorem checkedChain (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : a ≤ d :=
  chainViaRelay a b c d ab bc cd

public theorem checkedGiven (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (ac : a ≤ c) : a ≤ c :=
  viaGiven a b c ab bc ac

public theorem checkedOmega (a b c k : Nat) (ab : a ≤ b) (bc : b ≤ c) : a + k ≤ c + k :=
  viaOmega a b c k ab bc
`)
  }
  const hidden = run("module\nimport References")
  assert.deepEqual(hidden.map(renderConclusion), ["a ≤ d", "a ≤ c", "a + k ≤ c + k"])
  assert.deepEqual(hidden.map(renderProof), [undefined, undefined, undefined])
  const visible = run("module\nimport all References")
  assert.deepEqual(visible, run("import References"))
  assert.deepEqual(visible.map(renderConclusion), hidden.map(renderConclusion))
  const [chain, given, omega] = visible.map(renderProof)
  assert.match(chain ?? "", /chainViaRelay:.*relay:.*transitivity gives a ≤ c.*we obtain a ≤ d/)
  assert.match(given ?? "", /viaGiven:.*keep:.*a ≤ c is a hypothesis/)
  assert.match(omega ?? "", /viaOmega:.*shiftByOmega:.*transitivity gives a ≤ c.*contradiction/)
})

test("different proofs can have byte-identical public module artifacts", { skip }, (t) => {
  const chain = "Nat.le_trans ab bc"
  // Match the source range so that the server metadata is identical too.
  const [a, b] = [chain, "ac".padStart(chain.length)].map((body) =>
    compileModule(
      t,
      "PathProof",
      `module
set_option linter.unusedVariables false
public theorem route (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (ac : a ≤ c) : a ≤ c :=
  ${body}
`,
    ),
  )
  for (const ext of [".olean", ".olean.server", ".ir", ".ir.sig"]) {
    assert.deepEqual(a.artifact(ext), b.artifact(ext), ext)
  }
  assert.notDeepEqual(a.artifact(".olean.private"), b.artifact(".olean.private"))
  const call = `public theorem useRoute (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) (ac : a ≤ c) : a ≤ c :=
  route a b c ab bc ac`
  const publicInput = `module\nimport PathProof\n${call}`
  const fullInput = `module\nimport all PathProof\n${call}`
  const summary = a.run(publicInput)
  assert.deepEqual(summary, b.run(publicInput))
  assert.deepEqual(summary.map(renderConclusion), ["a ≤ c"])
  assert.equal(renderProof(summary[0]), undefined)
  assert.equal(renderProof(a.run(fullInput)[0]), `Expanding route: ${abc}`)
  assert.equal(
    renderProof(b.run(fullInput)[0]),
    "Expanding route: The inequality a ≤ c is a hypothesis.",
  )
})

test("failed Lean elaboration does not produce conclusions", { skip }, () => {
  const input = "theorem broken : True := False.intro"
  assert.throws(() => extractConclusions(input, process.cwd()), { status: 1 })
})

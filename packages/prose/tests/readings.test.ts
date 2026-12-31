import assert from "node:assert/strict"
import test from "node:test"
import { parseReading } from "../src/readings.ts"

test("the final paragraph supplies the reading, not the preceding documentation", () => {
  const doc =
    "Membership in a closed interval.\n\nProse: $`x` lies in the closed interval $`[lo, hi]`."
  assert.deepEqual(parseReading(doc, ["lo", "hi", "x"]), [
    { kind: "slot", name: "x" },
    " lies in the closed interval ",
    { kind: "interval", left: "[", right: "]", lo: "lo", hi: "hi" },
    ".",
  ])
  const digit = "Prose: $`k` is a decimal digit."
  const expected = [{ kind: "slot", name: "k" }, " is a decimal digit."]
  assert.deepEqual(parseReading(digit, ["k"]), expected)
  assert.deepEqual(parseReading("Prose:     $`k` is a decimal digit.", ["k"]), expected)
  assert.deepEqual(parseReading(`See \`Nat\`.\r\n \t\r\n  ${digit}`, ["k"]), expected)
})

test("inline mentions in earlier paragraphs are not reading labels", () => {
  const reading = "Prose: $`k` is a decimal digit."
  const expected = parseReading(reading, ["k"])
  assert(expected)
  for (const newline of ["\n", "\r\n"]) {
    const doc = ["An introduction to Prose: examples.", "See `Prose:` below.", "", `  ${reading}`]
    assert.deepEqual(parseReading(doc.join(newline), ["k"]), expected)
    for (const label of ["  Prose:", "\tProse:invalid", `  ${reading}`]) {
      assert.equal(parseReading([label, "", ...doc].join(newline), ["k"]), undefined)
    }
  }
})

test("only math slots count, in author order and with repetitions", () => {
  const doc = "Prose: x isn’t “α₁” — $`α₁`, then $`x'` (again: $`α₁`)!"
  assert.deepEqual(parseReading(doc, ["x'", "α₁"]), [
    "x isn’t “α₁” — ",
    { kind: "slot", name: "α₁" },
    ", then ",
    { kind: "slot", name: "x'" },
    " (again: ",
    { kind: "slot", name: "α₁" },
    ")!",
  ])
  assert.equal(parseReading("Prose: x equals $`y`.", ["x", "y"]), undefined)
})

test("all four intervals retain both boundaries and their slot order", () => {
  for (const left of ["[", "("]) {
    for (const right of ["]", ")"]) {
      assert.deepEqual(parseReading(`Prose: $\`${left}a,b${right}\``, ["b", "a"]), [
        { kind: "interval", left, right, lo: "a", hi: "b" },
      ])
    }
  }
})

test("binary set operations stay structured even with repeated operands", () => {
  assert.deepEqual(parseReading("Prose: $`A ∩ B` lies in $`B∪B`.", ["B", "A"]), [
    { kind: "set", left: "A", op: "∩", right: "B" },
    " lies in ",
    { kind: "set", left: "B", op: "∪", right: "B" },
    ".",
  ])
})

test("one standalone final Prose: line is required", () => {
  const reading = "Prose: $`x` is small."
  for (const doc of [
    "",
    "Ordinary documentation.",
    "Read as: $`x` is small.",
    "Prose:$`x` is small.",
    "Prose:\t$`x` is small.",
    `About ${reading}`,
    `About x.\n${reading}`,
    `${reading}\ncontinued.`,
    `${reading}\n\nMore documentation.`,
    `${reading}\n\n${reading}`,
    `Notes.\n  Prose: bad\n\nOther text.\n\n${reading}`,
    `${reading} ${reading}`,
  ])
    assert.equal(parseReading(doc, ["x"]), undefined, doc)
})

test("slots must unambiguously cover a nonempty list of explicit parameters", () => {
  assert.equal(parseReading("Prose: a constant.", []), undefined)
  assert.equal(parseReading("Prose: $`x`.", []), undefined)
  assert.equal(parseReading("Prose: $`x`.", ["x", "x"]), undefined)
  assert.equal(parseReading("Prose: $`x`.", ["x", "y"]), undefined)
  assert.equal(parseReading("Prose: $`x` of type $`α`.", ["x"]), undefined)
  assert.equal(parseReading("Prose: $`[x, y]`.", ["x"]), undefined)
  assert.equal(parseReading("Prose: $`x ∩ y`.", ["y"]), undefined)
  for (const name of ["_", "0", "x + y", "x.y", "<b>", "\\alpha"])
    assert.equal(parseReading(`Prose: $\`${name}\``, [name]), undefined, name)
})

test("a malformed or unsupported span rejects the whole reading", () => {
  for (const span of [
    "$`x",
    "$``",
    "$`x``",
    "$x$",
    "$$`x`",
    "$`x + 1`",
    "$`[x, 1]`",
    "$`[x, x`",
    "$`x, x]`",
    "$`[x, x, x]`",
    "$`(x)`",
    "$`x ∪`",
    "$`x ∩ x ∪ x`",
    "$`x \\cap x`",
    "$`\\text{x}`",
  ])
    assert.equal(parseReading(`Prose: $\`x\` equals ${span}.`, ["x"]), undefined, span)
})

test("list markers are not plain text, but negative and decimal numbers are", () => {
  for (const prefix of ["- ", "   - ", "1. ", "10) "])
    assert.equal(parseReading(`Prose: ${prefix}$\`x\`.`, ["x"]), undefined)
  for (const prefix of ["-1", "1.5"]) assert(parseReading(`Prose: ${prefix} times $\`x\`.`, ["x"]))
})

test("only plain prose is permitted outside the math spans", () => {
  for (const markup of [
    "<em>small</em>",
    "&lt;em&gt;",
    "\\htmlClass{red}{small}",
    "`code`",
    "{lean}[term]",
    "[link](url)",
    "**bold**",
    "_emphasis_",
    "~~deleted~~",
    "hidden\u202etext",
    "another\u2028line",
  ])
    assert.equal(parseReading(`Prose: $\`x\` is ${markup}.`, ["x"]), undefined, markup)
})

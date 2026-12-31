import assert from "node:assert/strict"
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises"
import { tmpdir } from "node:os"
import { join } from "node:path"
import test, { type TestContext } from "node:test"
import { createDocument, type DocumentState } from "@narumitw/prose/document"
import { fileToMarkdown } from "@narumitw/prose/markdown"
import katex from "katex"
import { LeanClient } from "../src/lean.ts"

const fixture = (file: string) => readFile(join(import.meta.dirname, "fixtures", file), "utf8")
const supported = { skip: process.platform === "win32" }

async function manuscript(t: TestContext) {
  const dir = await mkdtemp(join(tmpdir(), "prose-reading-"))
  t.after(() => rm(dir, { recursive: true, force: true }))
  const path = join(dir, "Example.lean")
  return async (code: string) => {
    await writeFile(path, code)
    return fileToMarkdown(path)
  }
}

function withoutTemplates(code: string) {
  return code.replace(/Prose: [^\n]*?(?= *-\/|\r?$)/gm, "")
}

test(
  "the same two predicates with both, one, neither or a malformed reading",
  supported,
  async (t) => {
    const code = await fixture("Prose.lean")
    const render = await manuscript(t)
    const both = await render(code)
    assert(
      both.includes(
        "We say that $x$ lies in the closed interval $[\\text{lo}, \\text{hi}]$ if and only if $\\text{lo} \\le x \\land x \\le \\text{hi}$.",
      ),
    )
    assert(
      both.includes(
        "We say that $k$ is a decimal digit if and only if $k$ lies in the closed interval $[0, 9]$.",
      ),
    )
    assert(both.includes("Suppose that $k$ is a decimal digit.\n\nThen $k \\le 9$."))
    assert(both.includes("$k + 1$ lies in the closed interval $[0, 9]$."))
    const partial = both.split("## Expression").at(-1)
    assert.equal(
      partial?.trim(),
      "The predicate on $\\mathbb{N}$ holds for $x$ exactly when $x$ lies in the closed interval $[0, 9]$.",
    )
    assert(!both.includes("Prose:"))
    const single = await render(code.replace("Prose: $`k` is a decimal digit.", ""))
    assert(
      single.includes(
        "The condition $\\text{IsDigit}(k)$ means that $k$ lies in the closed interval $[0, 9]$.",
      ),
    )
    assert(single.includes("Suppose that $\\text{IsDigit}(k)$."))
    assert(!single.includes("decimal digit"))
    assert.equal(await render(code.replace("$`k` is a", () => "$`other` is a")), single)
    const onlyDigit = await render(code.replace("[lo, hi]", "[lo, missing]"))
    assert(
      onlyDigit.includes(
        "We say that $k$ is a decimal digit if and only if $\\text{InRange}(0, 9, k)$.",
      ),
    )
    assert(onlyDigit.includes("Suppose that $k$ is a decimal digit."))
    const neither = await render(withoutTemplates(code))
    assert(!neither.includes("closed interval"))
    assert(neither.includes("\\text{InRange}(0, 9, k)"))
    assert(neither.includes("Suppose that $\\text{IsDigit}(k)$."))
    assert.equal(
      await render(code.replace("[lo, hi]", "[lo, lo]").replace("$`k` is", "it is")),
      neither,
    )
    assert.equal(
      both.split("**Proof.**")[1].split("##")[0],
      neither.split("**Proof.**")[1].split("##")[0],
    )
  },
)

test(
  "Lean owns named arguments, shadowing, constants, hidden inputs and partial predicates",
  supported,
  async (t) => {
    const code = await fixture("ReadingCases.lean")
    const render = await manuscript(t)
    const articles = (text: string) =>
      text
        .trim()
        .split(/^## /m)
        .slice(1)
        .map((s) => s.trim())
    const rows = articles(await render(code))
    const baseline = articles(await render(withoutTemplates(code)))
    assert.equal(rows.length, baseline.length)
    const checks = rows.filter((s) => s.startsWith("Expression"))
    assert.equal(checks.length, 21)
    assert.equal(checks[0], checks[1])
    assert(checks[0].includes("$k + 1$ is at least $0$ and $k + 1$ is at most $9$."))
    assert(rows[1].includes("is a decimal digit if and only if"))
    assert(rows[2].includes("Suppose that $n$ is at least $0$ and $n$ is at most $9$."))
    assert(rows[2].includes("Then $n$ is a decimal digit."))
    assert(checks[4].includes("is at most $255$."))
    assert(checks[5].includes("is at most $v \\left[ 0 \\right]$."))
    assert(checks[6].includes("holds for $x'$ exactly when $x'$ is at least $x$"))
    assert(checks[11].includes("$k$ is at most $9$."))
    assert(checks[20].includes("$k$ lies in $(0, 9)$."))
    assert(
      rows.some((row) =>
        row.includes("Define $\\text{answer} \\in \\mathbb{N}$ to be twice $21$."),
      ),
    )
    const ordinary = baseline.filter((s) => s.startsWith("Expression"))
    for (const i of [2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19])
      assert.equal(checks[i], ordinary[i], `unrecognized or incomplete use ${i}`)
    for (const name of ["Theorem `shadow`", "Definition `digitPredicate`", "Definition `HasText`"])
      assert.equal(
        rows.find((r) => r.startsWith(name)),
        baseline.find((r) => r.startsWith(name)),
      )
  },
)

test("a named premise and a conclusion use their readings independently", supported, async (t) => {
  const render = await manuscript(t)
  const code = await fixture("ReadingCases.lean")
  const theorem = (md: string) => md.split("## Theorem `digit_of_bounds`")[1].split("## ")[0]
  const onlyDigit = code.replace(/^\/-- Prose: .*? -\//m, "")
  const md = theorem(await render(onlyDigit))
  assert(md.includes("Suppose that $\\text{InRange}(0, 9, n)$."))
  assert(md.includes("Then $n$ is a decimal digit."))
  assert(!md.includes("at least"))
  assert.equal(theorem(await render(code.replace("$`hi`", () => "$`unknown`"))), md)
  const onlyRange = theorem(await render(code.replace("Prose: $`n` is a decimal digit.", "")))
  assert(onlyRange.includes("Suppose that $n$ is at least $0$ and $n$ is at most $9$."))
  assert(!onlyRange.includes("decimal digit"))
  const namedConclusion = code
    .replace("Prose: $`n` is a decimal digit.", "")
    .replace("IsDigit n :=", "IsDigit (n := n) :=")
  const named = theorem(await render(namedConclusion))
  assert(named.includes("Suppose that $n$ is at least $0$ and $n$ is at most $9$."))
  assert(named.includes("Then $\\text{IsDigit}(n := n)$."))
  const extra = code.replace("digit_of_bounds (n : Nat)", "digit_of_bounds (n : Nat := 0)")
  assert.equal(theorem(await render(extra)), theorem(await render(withoutTemplates(extra))))
})

test("named readings keep unrelated types and applications neutral", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/-- Prose: $`n` is a decimal digit. -/",
    "def DemoDigit (n : Nat) : Prop := n ≤ 9",
    "structure DemoCarrier where",
    "  Set : Type",
    "  Fin : Type",
    "  min : Nat → Nat",
    "namespace DemoCarrier",
    "def keep (b : DemoCarrier) (x : Set b)",
    "    (h : DemoDigit (n := 7)) : Set b := x",
    "abbrev keepFin (b : DemoCarrier) (x : Fin b)",
    "    (h : DemoDigit (n := 7)) : Fin b := x",
    "theorem same (b : DemoCarrier) (h : DemoDigit (n := 7)) : min b 7 = min b 7 := rfl",
    "theorem hex (b : DemoCarrier) (h : DemoDigit (n := 7)) : min b 0xFF = min b 255 := rfl",
    "end DemoCarrier",
    "/-- Prose: twice $`n`. -/",
    "def twice (n : Nat) : Nat := n + n",
    "def answer : Nat := twice (n := 21)",
  ].join("\n")
  const sections = (md: string) => md.split("## Definition `keep`")[1].split(/^## /m)
  const [keep, fin, same, hex, , answer] = sections(await render(code))
  const [ordinary, , , plainHex] = sections(await render(withoutTemplates(code)))
  assert(!ordinary.includes("\\subseteq"))
  for (const part of [keep, fin, same]) assert(part.includes("$7$ is a decimal digit"))
  assert(keep.includes("\\text{keep}(b, x, h) : \\text{Set}(b)"))
  assert(!keep.includes("\\subseteq") && !keep.includes("\\mathcal{P}"))
  assert(fin.includes("\\text{keepFin}(b, x, h) : \\text{Fin}(b)"))
  assert(same.includes("Then $\\text{min}(b, 7) = \\text{min}(b, 7)$."))
  assert.equal(hex, plainHex)
  assert(answer.includes("Define $\\text{answer} \\in \\mathbb{N}$ to be twice $21$."))
})

test("assignment text in comments does not disable named readings", supported, async (t) => {
  const render = await manuscript(t)
  const code = await fixture("ReadingCases.lean")
  const header = "digit_of_bounds (n : Nat)"
  const statement = async (text: string) =>
    (await render(text)).split("## Theorem `digit_of_bounds`")[1].split("**Proof.**")[0]
  const expected = await statement(code)
  assert(expected.includes("Then $n$ is a decimal digit."))
  for (const comment of ["/- example: n := 3 -/", "/- 𝒏 /- := -/ -/ -- n := 3\r\n"]) {
    const annotated = code.replace(header, `${header} ${comment}\n    `)
    assert.equal(await statement(annotated), expected)
  }
})

test("explicit overrides of hidden inputs retain the formula", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/-- Prose: $`a` is at most $`b`. -/",
    "def DemoAtMost {α : Type} [ordLE : LE α] (a b : α) : Prop := a ≤ b",
    "def demoReverseLE : LE Nat := ⟨fun a b => b ≤ a⟩",
    "/-- Prose: $`n` is admissible. -/",
    "def WithCondition {P : Prop} (n : Nat) : Prop := n = 0 ∧ P",
    "#check DemoAtMost 10 1",
    "#check DemoAtMost (ordLE := demoReverseLE) 10 1",
    "#check WithCondition (P := True) 0",
    "#check WithCondition (P := False) 0",
  ].join("\n")
  const checks = (md: string) => md.split("## Expression").slice(1)
  const [inferred, ...overrides] = checks(await render(code))
  assert(inferred.includes("$10$ is at most $1$."))
  assert.deepEqual(overrides, checks(await render(withoutTemplates(code))).slice(1))
  assert(overrides[0].includes("demoReverseLE"))
  assert(overrides[1].includes("True") && overrides[2].includes("False"))
})

test(
  "shadowing, holes, inserted defaults and unsupported numerals fall back safely",
  supported,
  async (t) => {
    const code = [
      "/-- Prose: $`k` is a decimal digit. -/",
      "def IsDigit (k : Nat) : Prop := k ≤ 9",
      "/-- Prose: $`x` is a sample. -/",
      "def Sample (x : Float) : Prop := x = x",
      "theorem dup (k : Nat) (h : IsDigit k) (h : 10 = 20) : False := by omega",
      "theorem dup2 (k : Nat) (h : IsDigit k) (k : Nat) (h2 : 10 = 20) : IsDigit k := by omega",
      "#check IsDigit (id (α := _) 3)",
      "/-- Prose: $`n` has example $`s`. -/",
      'def HasLength (n : Nat) (s : optParam String "") : Prop := s.length = n',
      "#check HasLength 0",
      "/-- Prose: $`n` agrees with $`x`. -/",
      "def Auto (n : Nat) (x : Nat := by exact 5) : Prop := n = x",
      "#check Auto 5",
      "#check Sample 1e3",
      "#check Sample (1.25e-9 + 3)",
    ].join("\n")
    const render = await manuscript(t)
    const checked = await render(code)
    const baseline = await render(withoutTemplates(code))
    const remaining = (md: string) => md.slice(md.indexOf("## Theorem"))
    assert(checked.includes("is a decimal digit") && checked.includes("is a sample"))
    assert.equal(remaining(checked), remaining(baseline))
    assert(checked.includes("10 = 20"))
  },
)

test("readings never reinterpret nested functions by their spelling", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "def Real.sqrt (n : Nat) : Nat := n - n",
    "def WithLp.toLp (n k : Nat) : Nat := n",
    "/-- Prose: $`k` is a decimal digit. -/",
    "def IsDigit (k : Nat) : Prop := k ≤ 9",
    "theorem sample : IsDigit (Real.sqrt 100) := by unfold IsDigit Real.sqrt; decide",
    "#check IsDigit (Real.sqrt 100)",
    "#check IsDigit (WithLp.toLp 2 100)",
    "#check IsDigit (1 + Real.sqrt 100)",
  ].join("\n")
  const checked = await render(code)
  const uses = (md: string) => md.slice(md.indexOf("## Theorem"))
  assert(checked.includes("is a decimal digit"))
  assert.equal(uses(checked), uses(await render(withoutTemplates(code))))
  assert(!uses(checked).includes("is a decimal digit"))
})

test("fresh inputs avoid printed names and preamble dependencies", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/-- Prose: $`x_1` exceeds $`lo`. -/",
    "def Above (lo x_1 : Nat) : Prop := lo < x_1",
    "/-- Prose: $`x₁` exceeds $`lo`. -/",
    "def Above' (lo x₁ : Nat) : Prop := lo < x₁",
    "variable (x₁ x_1 x' : Nat) (v : Vector Nat (x₁ + 1))",
    "#check Above x₁",
    "#check Above' x_1",
    "#check Above v[0]",
    "#check Above (x₁ + x')",
    "#check Above x₁ x_1",
  ].join("\n")
  const [, first, second, vector, primes, ambiguous] = (await render(code)).split("## Expression")
  assert(first.includes("holds for $x'$ exactly when $x'$ exceeds $x_{1}$."))
  assert.equal(first, second)
  assert(vector.includes("holds for $x'$ exactly when $x'$ exceeds $v \\left[ 0 \\right]$."))
  assert(primes.includes("holds for $x''$ exactly when $x''$ exceeds $x_{1} + x'$."))
  assert.equal(ambiguous, (await render(withoutTemplates(code))).split("## Expression").at(-1))
})

test(
  "definition slots follow renamed parameters, not a global in an earlier type",
  supported,
  async (t) => {
    const render = await manuscript(t)
    const code = [
      "def x : Nat := 0",
      "/-- Prose: $`x` is positive. -/",
      "def DemoIsPositive {h : x = 0} (x : Nat) : Prop := 0 < x",
      "/-- Prose: $`x'` precedes $`x` and $`x` is positive. -/",
      "abbrev DemoPair {h : x = 0} (x x' : Nat) : Prop := x' < x ∧ 0 < x",
      "/-- Prose: the number $`x`. -/",
      "def DemoValue {h : x = 0} (x : Nat) : Nat := x",
    ].join("\n")
    const md = await render(code)
    const ordinary = await render(withoutTemplates(code))
    const assumptions = (article: string) => article.match(/^(?:Let|Suppose) .+$/gm)
    assert.deepEqual(assumptions(md), assumptions(ordinary))
    assert.equal(md.match(/Suppose that \$x = 0\$\./g)?.length, 3)
    assert(md.includes("We say that $x'$ is positive if and only if $0 < x'$."))
    assert(
      md.includes(
        "$x'$ precedes $x''$ and $x''$ is positive if and only if $x' < x'' \\land 0 < x''$.",
      ),
    )
    assert(
      md.includes("Define $\\text{DemoValue}(x') \\in \\mathbb{N}$, the number $x'$, to be $x'$."),
    )
  },
)

test("a reducible alias of Prop is still a predicate result", supported, async (t) => {
  const render = await manuscript(t)
  const md = await render(
    [
      "abbrev Statement := Prop",
      "/-- Prose: $`k` is a decimal digit. -/",
      "def IsDigit (k : Nat) : Statement := k ≤ 9",
      "theorem bound (k : Nat) (h : IsDigit k) : k ≤ 9 := h",
      "def small (k : Nat) : Statement := IsDigit k",
    ].join("\n"),
  )
  assert(md.includes("We say that $k$ is a decimal digit if and only if $k \\le 9$."))
  assert(md.includes("Suppose that $k$ is a decimal digit."))
  assert(md.includes("The condition $\\text{small}(k)$ means that $k$ is a decimal digit."))
})

test("an implicit proof or index bound cannot disappear from a reading", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/-- Prose: the first index below $`n`. -/",
    "def firstIndex (n : Nat) {h : 0 < n} : Fin n := ⟨0, h⟩",
    "/-- Prose: $`x` lies in $`[lo, hi]`. -/",
    "def InRange (lo hi x : Nat) : Prop := lo ≤ x ∧ x ≤ hi",
    "variable (k : Nat) (hk : 0 < k)",
    "#check firstIndex (h := hk) k",
    "variable (i : Nat) (v : Vector Nat k) (h : i < k)",
    "#check InRange 0 v[i]",
    "#check InRange 0 v[i] 1",
  ].join("\n")
  const checks = (md: string) => md.split("## Expression").slice(1)
  const checked = checks(await render(code))
  assert.deepEqual(checked, checks(await render(withoutTemplates(code))))
  assert(checked[0].includes("0 < k"))
  assert(checked[1].includes("i < k") && checked[2].includes("i < k"))
})

test("a reading cannot discard an instance or the parameters of its type", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "abbrev NoIndex (_ : Nat) := Fin 0",
    "/-- Prose: the default index below $`n`. -/",
    "def demoDefaultIndex (n : Nat) [inst : Inhabited (Fin n)] : Fin n := default",
    "#check demoDefaultIndex 1",
    "section",
    "variable (k : Nat) [j : Inhabited (Fin k)]",
    "#check demoDefaultIndex k",
    "end",
    "section",
    "variable (k : Nat) [j : Inhabited (NoIndex k)]",
    "#check demoDefaultIndex (inst := j) 0",
    "#check demoDefaultIndex 0",
    "end",
    "variable (k : Nat) [Inhabited (NoIndex k)]",
    "#check demoDefaultIndex 0",
  ].join("\n")
  const checks = (md: string) => md.split("## Expression").slice(1)
  const [safe, named, ...unsafe] = checks(await render(code))
  assert(safe.includes("the default index below $1$."))
  assert(named.includes("Suppose that $\\text{Inhabited}(\\text{Fin}(k))$."))
  assert(named.includes("the default index below $k$."))
  assert.equal(unsafe.length, 3)
  assert.deepEqual(unsafe, checks(await render(withoutTemplates(code))).slice(2))
  assert(unsafe[0].includes("Inhabited") && unsafe[0].includes("NoIndex"))
  assert(unsafe[0].includes("k \\in \\mathbb{N}"))
})

test("partial domains must be distinct from printed inputs", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "inductive A_1 where | mark",
    "/-- Prose: $`x` accepts $`n`. -/",
    "def Accepts (n : Nat) (x : A_1) : Prop := n = 0 ∧ x = A_1.mark",
    "#check Accepts 0",
    "section",
    "variable (A₁ : Nat)",
    "#check Accepts A₁",
    "#check Accepts (A₁ + 1)",
    "end",
    "variable (A_1 : Nat)",
    "#check Accepts A_1",
  ].join("\n")
  const checks = (md: string) => md.split("## Expression").slice(1)
  const [safe, ...ambiguous] = checks(await render(code))
  assert(safe.includes("The predicate on $A_{1}$ holds for $x$"))
  assert.equal(ambiguous.length, 3)
  assert.deepEqual(ambiguous, checks(await render(withoutTemplates(code))).slice(1))
})

test("an inline Prose: mention preserves both readings", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/--",
    "An introduction to Prose: examples.",
    "",
    "Prose: $`k` is a decimal digit.",
    "-/",
    "def IsDigit (k : Nat) : Prop := k ≤ 9",
    "#check IsDigit 7",
  ].join("\n")
  const md = await render(code)
  assert(md.includes("We say that $k$ is a decimal digit if and only if $k \\le 9$."))
  assert.equal(md.split("## Expression\n\n")[1], "$7$ is a decimal digit.\n")
})

test("extra spaces after Prose: do not indent a Markdown reading", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/-- Prose:     $`k` is a decimal digit. -/",
    "def IsDigit (k : Nat) : Prop := k ≤ 9",
    "#check IsDigit 7",
  ].join("\n")
  const md = await render(code)
  assert(md.includes("We say that $k$ is a decimal digit"))
  assert.equal(md.split("## Expression\n\n")[1], "$7$ is a decimal digit.\n")
})

test("a leading Markdown list marker disables the entire reading", supported, async (t) => {
  const render = await manuscript(t)
  const code = ["-", "1.", "1)"]
    .flatMap((marker, i) => [
      `/-- Prose: ${marker} $\`k\` is a decimal digit. -/`,
      `def IsDigit${i} (k : Nat) : Prop := k ≤ 9`,
      `#check IsDigit${i} 7`,
    ])
    .join("\n")
  assert.equal(await render(code), await render(withoutTemplates(code)))
})

test("readings require standard syntax and arithmetic instances", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/-- Prose: $`k` is a decimal digit. -/",
    "def IsDigit (k : Nat) : Prop := k ≤ 9",
    "#check IsDigit (8 * 1)",
    'local infixl:70 (priority := high) " * " => Nat.sub',
    "theorem sample : IsDigit (100 * 100) := by unfold IsDigit; decide",
    "#check IsDigit (100 * 100)",
    "local instance (priority := high) : HAdd Nat Nat Nat := ⟨Nat.sub⟩",
    "#check IsDigit (100 + 100)",
    "#check IsDigit ((100 + 100) - 1)",
  ].join("\n")
  const uses = (md: string) => md.slice(md.indexOf("## Theorem"))
  const checked = await render(code)
  assert(checked.includes("$8 \\cdot 1$ is a decimal digit."))
  assert.equal(uses(checked), uses(await render(withoutTemplates(code))))
  assert(!uses(checked).includes("is a decimal digit"))
})

test("checked premises resolve local and opened type names", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "namespace Demo",
    "abbrev Set (_ : Type) := Nat",
    "/-- Prose: $`n` is a decimal digit. -/",
    "def IsDigit (n : Nat) : Prop := n ≤ 9",
    "variable (x : Set Nat)",
    "#check IsDigit x",
    "end Demo",
    "open Demo (Set)",
    "variable (y : Set Nat)",
    "#check Demo.IsDigit y",
  ].join("\n")
  const checks = (md: string) => md.split("## Expression").slice(1)
  const readings = checks(await render(code))
  const baseline = checks(await render(withoutTemplates(code)))
  for (const [i, name] of ["x", "y"].entries()) {
    assert(baseline[i].includes(`${name} : \\text{Set} \\mathbb{N}`))
    assert(readings[i].includes(`${name} : \\text{Set}(\\mathbb{N})`))
    assert(readings[i].includes(`$${name}$ is a decimal digit.`))
    assert(!readings[i].includes("\\subseteq"))
  }
})

test("checked premises keep projection types neutral", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "/-- Prose: $`v` equals itself. -/",
    "def DemoSelf {α : Type} (v : α) : Prop := v = v",
    "structure DemoCarrier where",
    "  Set : Type",
    "  Fin : Type",
    "namespace DemoCarrier",
    "variable (b : DemoCarrier) (x : Set b) (y : Fin b)",
    "#check DemoSelf x",
    "#check DemoSelf y",
    "end DemoCarrier",
    "variable (n : Nat) (z : Int) (f : Nat → Nat)",
    "#check DemoSelf n",
    "#check DemoSelf z",
    "#check DemoSelf f",
  ].join("\n")
  const checks = (md: string) => md.split("## Expression").slice(1)
  const [set, fin, nat, int, unsupported] = checks(await render(code))
  const [plain, , , , ordinary] = checks(await render(withoutTemplates(code)))
  assert(plain.includes("x : \\text{Set} b"))
  assert(set.includes("x : \\text{Set}(b)"))
  assert(fin.includes("y : \\text{Fin}(b)"))
  assert(!set.includes("\\subseteq") && !fin.includes("y \\in"))
  assert(set.includes("$x$ equals itself.") && fin.includes("$y$ equals itself."))
  assert(nat.includes("n \\in \\mathbb{N}") && nat.includes("$n$ equals itself."))
  assert(int.includes("z \\in \\mathbb{Z}") && int.includes("$z$ equals itself."))
  assert.equal(unsupported, ordinary)
})

test("a local type cannot acquire a specialized predicate domain", supported, async (t) => {
  const render = await manuscript(t)
  const code = [
    "inductive ENNReal where | mark",
    "/-- Prose: $`x` accepts $`n`. -/",
    "def Accepts (n : Nat) (x : ENNReal) : Prop := n = 0 ∧ x = ENNReal.mark",
    "#check Accepts 0",
  ].join("\n")
  const checked = await render(code)
  assert(checked.includes("Accepts"))
  assert(!checked.includes("predicate on"))
  assert.equal(checked, await render(withoutTemplates(code)))
})

test(
  "each interval and compound set operand stays in a single safe formula",
  supported,
  async (t) => {
    const render = await manuscript(t)
    const code = [
      "variable {α : Type} (S T U : α) [Union α] [Inter α]",
      "/-- Prose: the intersection $`A ∩ B`. -/",
      "def Meet (A B : α) [Inter α] := A ∩ B",
      "#check Meet (B := U) (A := S ∪ T)",
      "#check Meet S (B := T ∪ U)",
      "section",
      "variable [Inter α]",
      "#check Meet S (B := T ∪ U)",
      "end",
      ...["[a, b]", "(a, b]", "[a, b)", "(a, b)"].flatMap((interval, i) => [
        `/-- Prose: the interval $\`${interval}\`. -/`,
        `def I${i} (a b : Nat) := (a, b)`,
        `#check I${i} 2 5`,
      ]),
      '/-- The "input" <b>name</b>.\n\nProse: <b>$`s`</b>. -/',
      'def bad (s : String := "") : String := s',
      "#check bad",
    ].join("\n")
    const md = await render(code)
    assert(md.includes("the intersection $(S \\cup T) \\cap U$."))
    assert(md.includes("the intersection $S \\cap (T \\cup U)$."))
    const ambiguous = md.split("## Expression")[3].split("##")[0]
    assert(ambiguous.includes("\\text{Meet}") && !ambiguous.includes("the intersection"))
    for (const pair of ["[2, 5]", "(2, 5]", "[2, 5)", "(2, 5)"])
      assert(md.includes(`the interval $${pair}$.`))
    assert(!md.includes("Prose:") && !/(^|[^\\])<b>/.test(md))
    for (const [, , formula] of md.matchAll(/(\${1,2})([^$]+)\1/g))
      katex.renderToString(formula, { strict: "error", trust: false })
  },
)

test(
  "readings follow the checked revision only, never a failed check or a different file",
  supported,
  async (t) => {
    const code = await fixture("Prose.lean")
    const reads = t.mock.method(LeanClient.prototype, "readings")
    let ready = Promise.withResolvers<DocumentState>()
    const doc = createDocument(process.cwd(), (s) => {
      if (s.status !== "checking") ready.resolve(s)
    })
    t.after(() => doc.close())
    const entry = async (version: number) =>
      JSON.stringify((await doc.entry(version, 2))?.paragraphs)
    async function check(text: string, name = "Example.lean") {
      ready = Promise.withResolvers<DocumentState>()
      doc.show({ name, code: text, path: join(process.cwd(), name) }, true)
      const state = await ready.promise
      assert.equal(state.status, "checked", state.error)
      return state
    }
    doc.show({ name: "Example.lean", code })
    assert.equal(doc.state.status, "preview")
    assert.doesNotMatch(await entry(doc.state.version), /decimal digit/)
    const a = await check(code)
    assert.match(await entry(a.version), /decimal digit/)
    const proof = await doc.paper(a.version, 2)
    assert(proof?.blocks.length)
    const pending = doc.entry(a.version, 2)
    doc.show(
      {
        name: "Example.lean",
        code: code.replace("decimal", "obsolete"),
        path: join(process.cwd(), "Example.lean"),
      },
      true,
    )
    assert.equal(doc.state.changedIndex, 1)
    assert.equal(await pending, undefined)
    const b = await check(code.replace("decimal", "base ten"))
    assert.equal(b.changedIndex, 1)
    assert.match(await entry(b.version), /base ten digit/)
    assert.deepEqual(await doc.paper(b.version, 2), proof)
    const incomplete = await check(code.replace("h.2", "sorry"))
    assert.match(await entry(incomplete.version), /decimal digit/)
    assert.match((await doc.paper(incomplete.version, 2))?.reason ?? "", /incomplete/)
    const broken = await check(code.replace("h.2", "notInScope"))
    assert(broken.diagnostics.some((d) => d.severity === 1))
    assert.doesNotMatch(await entry(broken.version), /decimal digit/)
    const count = reads.mock.callCount()
    const ordinary = await check(withoutTemplates(code), "Other.lean")
    assert.doesNotMatch(await entry(ordinary.version), /decimal digit|base ten/)
    assert.equal(reads.mock.callCount(), count)
    assert.deepEqual(await doc.paper(ordinary.version, 2), proof)
  },
)

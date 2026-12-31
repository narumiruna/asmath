import assert from "node:assert/strict"
import { existsSync } from "node:fs"
import { readFile } from "node:fs/promises"
import { join } from "node:path"
import test, { type TestContext } from "node:test"
import { createDocument, type DocumentState } from "@narumitw/prose/document"
import { LeanClient, readingWorker } from "../src/lean.ts"
import { loadLexicon } from "../src/lexicon.ts"
import { identifyPackage } from "../src/lexicon-project.ts"
import type { Block } from "../src/paper.ts"
import { projectRoot } from "../src/project.ts"
import { assertPrimeReadings, hasLexiconProject, primeExample } from "./lexicon-external.ts"

const project = process.cwd()

function preparedMathlib() {
  if (
    !existsSync("Mathlib.lean") ||
    !existsSync(".lake/build/lib/lean/Mathlib/Data/Nat/Prime/Defs.olean") ||
    !readingWorker() ||
    projectRoot(join(project, "Example.lean"), project) !== project
  )
    return false
  const owner = identifyPackage(project, "mathlib")
  return loadLexicon().some(
    (pkg) =>
      pkg.package === "mathlib" &&
      owner?.dir === project &&
      owner.source === pkg.source &&
      owner.revision === pkg.revision,
  )
}

const skip = !hasLexiconProject && !preparedMathlib()

function text(blocks: Block[]) {
  return blocks
    .map((block) => {
      if ("missing" in block) assert.fail(`Statement gap at line ${block.missing}`)
      if ("display" in block) return block.display
      return block.paragraph
        .map((run) => (typeof run === "string" ? run : `$${run.math}$`))
        .join("")
    })
    .join("\n")
}

function article(t: TestContext) {
  let ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(project, (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  return async (code: string) => {
    ready = Promise.withResolvers<DocumentState>()
    const name = "Example.lean"
    doc.show({ name, path: join(project, name), code }, true)
    const { version, status, error, diagnostics, labels } = await ready.promise
    assert.equal(status, "checked", error)
    assert.deepEqual(
      diagnostics.filter((d) => d.severity === 1),
      [],
    )
    const rows = []
    for (const index of labels.keys()) {
      const entry = await doc.entry(version, index)
      assert.ok(entry, labels[index])
      const statement = entry.paragraphs ? text(entry.paragraphs) : (entry.display ?? "")
      const proof = await doc.paper(version, index)
      rows.push({ ...entry, statement, proof })
    }
    assert.equal(doc.hadQueryFailure, false)
    return { rows, diagnostics: diagnostics.toSorted((a, b) => a.line - b.line) }
  }
}

test("Mathlib: all five sites in the unannotated Lexicon example", { skip }, async (t) => {
  const { rows, diagnostics } = await article(t)(primeExample)
  assertPrimeReadings(rows)
  assert.equal(diagnostics.filter((d) => d.message.includes("Nat.Prime 7 : Prop")).length, 2)
  for (const check of rows.slice(1, 3)) assert.equal(check.proof, undefined)
})

test("Mathlib: set maps, monotonicity and bounds preserve argument direction", {
  skip,
}, async (t) => {
  const code = await readFile(new URL("fixtures/MathlibReadings.lean", import.meta.url), "utf8")
  const render = article(t)
  const { rows } = await render(code)
  const checks = rows.filter((r) => r.kind === "expr")
  assert.deepEqual(
    checks.map((r) => r.statement),
    [
      "$f$ is injective on $A$.",
      "every element of $B$ has a preimage in $A$ under $f$.",
      "every element of $B$ has a preimage in $A$ under $f$.",
      "$f$ restricts to a bijection from $A$ to $B$.",
      "$g$ is a left inverse of $f$ on $A$.",
      "$g$ is a right inverse of $f$ on $B$.",
      "$g$ is a left inverse of $f$ on $A$ and a right inverse of $f$ on $B$.",
      "$A$ and $B$ are disjoint.",
      "$f$ is bijective.",
      "$f$ semiconjugates $g$ to $h$.",
      "$f$ is order-preserving.",
      "$f$ is order-reversing.",
      "$f$ is strictly increasing.",
      "$f$ is strictly decreasing.",
      "$f$ is order-preserving on $A$.",
      "$f$ is order-reversing on $A$.",
      "$f$ is strictly increasing on $A$.",
      "$f$ is strictly decreasing on $A$.",
      "$A$ is bounded above.",
      "$0$ is a least element of $A$.",
      "$1$ is a greatest element of $A$.",
      "$A$ is cofinal.",
      "every element of $A$ is less than or equal to some element of $B$.",
    ],
  )
  const theorem = rows.find((r) => r.name === "onto")
  assert.ok(theorem?.proof)
  assert.ok(
    theorem.statement.endsWith(
      "Suppose that $u$ restricts to a bijection from $S$ to $T$.\n" +
        "Then every element of $T$ has a preimage in $S$ under $u$.",
    ),
  )
  t.mock.method(LeanClient.prototype, "readings", () => undefined)
  const ordinary = await render(code)
  assert.deepEqual(theorem.proof, ordinary.rows.find((r) => r.name === "onto")?.proof)
})

test("Optimlib and transitive Mathlib: direction, agreement and exact coverage", {
  skip:
    !hasLexiconProject ||
    !existsSync(".lake/build/lib/lean/Optimlib/Algorithm/BranchAndBound.olean"),
}, async (t) => {
  const code = await readFile(new URL("fixtures/Lexicon.lean", import.meta.url), "utf8")
  const render = article(t)
  const { rows } = await render(code)
  for (const [name, phrase] of [
    ["keepMap", "$f$ maps $s$ into $t$"],
    ["keepAgreement", "$f$ and $g$ agree on $s$"],
    ["keepCover", "the set of points represented by $t$ is exactly $S$"],
  ]) {
    const row = rows.find((r) => r.name === name)
    assert.ok(row?.statement.endsWith(`Suppose that ${phrase}.\nThen ${phrase}.`), row?.statement)
  }
  const checks = rows.filter((r) => r.kind === "expr").map((r) => r.statement)
  assert.deepEqual(checks, [
    "$f$ maps $A$ into $B$.",
    "$f$ maps $A$ into $B$.",
    "$f$ maps $B$ into $A$.",
    "$f$ and $g$ agree on $A$.",
    "$f$ and $g$ agree on $A$.",
    "the set of points represented by $u$ is exactly $A$.",
    "the set of points represented by $u$ is exactly $A$.",
  ])

  // Invalidate only Mathlib's checked toolchain evidence, not the prepared checkout.
  const readings = LeanClient.prototype.readings
  t.mock.method(LeanClient.prototype, "readings", function (this: LeanClient, version: number) {
    const facts = readings.call(this, version)
    if (!facts) return
    const imports = facts.imports?.map((target) =>
      target.package === "mathlib" ? { ...target, toolchain: "stale" } : target,
    )
    return { ...facts, imports }
  })
  const stale = await render(code)
  assert.match(stale.rows[0].statement, /Set\.MapsTo/)
  assert.match(stale.rows[1].statement, /Set\.EqOn/)
  assert.deepEqual(stale.rows[2], rows[2])
  assert.doesNotMatch(stale.rows.map((r) => r.statement).join("\n"), / maps | agree on /)
})

test("Mathlib: overloaded set operations stay ordinary without instance evidence", {
  skip,
}, async (t) => {
  const code = `import Mathlib.Data.Set.Operations

def f (x : Nat) := x
def A : Set Nat := {0}
def B : Set Nat := {1}

local instance (priority := high) : Union (Set Nat) := ⟨fun a _ => a⟩
local instance (priority := high) : Inter (Set Nat) := ⟨fun a _ => a⟩

#check Set.MapsTo f (A ∪ B) A
#check Set.MapsTo f (A ∩ B) B

-- Mathlib's own set notation uses Max and Min for Set.
local instance (priority := high) : Max (Set Nat) := ⟨fun a _ => a⟩
local instance (priority := high) : Min (Set Nat) := ⟨fun a _ => a⟩
example : A ∪ B = A := rfl
example : A ∩ B = A := rfl
#check Set.MapsTo f (A ∪ B) A
#check Set.MapsTo f (A ∩ B) B
#check Set.MapsTo f A B
`
  const render = article(t)
  const { rows } = await render(code)
  t.mock.method(LeanClient.prototype, "readings", () => undefined)
  const ordinary = await render(code)
  const checks = rows.filter((r) => r.kind === "expr")
  assert.equal(checks.length, 5)
  assert.deepEqual(checks.slice(0, 4), ordinary.rows.filter((r) => r.kind === "expr").slice(0, 4))
  assert.equal(checks[4].statement, "$f$ maps $A$ into $B$.")
})

const local = "/-- Prose: $`n` is at least $`lo` and $`n` is at most $`hi`. -/"
const mixed = `import Mathlib.Data.Nat.Prime.Defs

${local}
def InRange (lo hi n : ℕ) : Prop := lo ≤ n ∧ n ≤ hi

theorem mixed (n : ℕ) (_h : InRange 0 9 n) (hp : Nat.Prime n) : Nat.Prime n := hp
theorem gap (n : ℕ) (hp : Nat.Prime n) : Nat.Prime n := by first | exact hp
theorem unfinished (n : ℕ) (hp : Nat.Prime n) : Nat.Prime n := by sorry

namespace Nat
theorem shadow (Prime : ℕ → Prop) (n : ℕ) (h : Prime n) : Prime n := h
#check Prime 7
end Nat

#check InRange 0 9
#check Nat.Prime (2 + 5)
#check Prime 7
`

test("Mathlib: local and imported readings preserve proof evidence", { skip }, async (t) => {
  const render = article(t)
  const both = await render(mixed)
  const imported = await render(mixed.replace(local, ""))
  const localOnly = await render(mixed.replaceAll("Nat.Prime n", "Prime n"))
  t.mock.method(LeanClient.prototype, "readings", () => undefined)
  const ordinary = await render(mixed)
  const evidence = ({ paragraphs, statement, ...rest }: (typeof both.rows)[number]) => rest
  assert.deepEqual(both.rows.map(evidence), ordinary.rows.map(evidence))
  assert.deepEqual(both.diagnostics, ordinary.diagnostics)
  const [, theorem, gap, unfinished, shadow, scoped, partial, compound, generic] = both.rows
  assert.ok(theorem.statementReady && theorem.proof?.blocks.some((b) => "paragraph" in b))
  assert.ok(gap.proof?.blocks.some((b) => "missing" in b))
  assert.deepEqual(unfinished.proof?.blocks, [])
  assert.match(unfinished.proof?.reason ?? "", /incomplete/)
  assert.ok(both.diagnostics.some((d) => d.message.includes("sorry")))
  assert.deepEqual(shadow, ordinary.rows[4])
  assert.deepEqual(generic, ordinary.rows[8])
  const range = "$n$ is at least $0$ and $n$ is at most $9$"
  assert.ok(partial.statement.endsWith(`holds for $n$ exactly when ${range}.`))
  assert.equal(compound.statement, "$2 + 5$ is prime.")
  assert.equal(scoped.statement, "$7$ is prime.")
  for (const row of [gap, unfinished]) assert.match(row.statement, /Then \$n\$ is prime\./)
  assert.ok(
    theorem.statement.endsWith(`Suppose that ${range} and $n$ is prime.\nThen $n$ is prime.`),
  )
  assert.match(imported.rows[1].statement, /InRange.*\$n\$ is prime\.\nThen \$n\$ is prime\./)
  assert.ok(localOnly.rows[1].statement.includes(range))
  assert.doesNotMatch(localOnly.rows[1].statement, /is prime/)
})

import assert from "node:assert/strict"
import { join } from "node:path"
import test from "node:test"
import { createDocument, type DocumentState } from "@narumitw/prose/document"
import { LeanClient } from "../src/lean.ts"

const code = `def E (x : Nat) := (x - 3) ^ 2
theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  have hq : Q := by
    exact h.right
  have hp := h.left
  exact ⟨hq, hp⟩
example : True := by decide`

test("a buffer supplies statements before Lean and proofs only for the checked revision", async (t) => {
  const checked = Promise.withResolvers<DocumentState>()
  const doc = createDocument(process.cwd(), (state) => {
    if (state.status !== "checking") checked.resolve(state)
  })
  t.after(() => doc.close())
  const source = { name: "Energy.lean", code }
  doc.show(source, true)
  assert.equal(doc.state.status, "checking")
  assert.deepEqual(doc.state.labels, ["E", "swap", "example · L7"])
  assert.deepEqual(doc.state.numbers, [1, 1, 1])
  assert.equal(doc.state.changedIndex, undefined)
  const version = doc.state.version
  assert.equal((await doc.entry(version, 0))?.display, "E(x) := \\left( x - 3 \\right) ^{2}")
  assert.equal(await doc.paper(version, 1), undefined)
  assert.equal(await doc.goals(version, 1, 0), undefined)
  assert.equal(doc.declarationAt(4), 1)
  assert.deepEqual(doc.position(1, 3), { line: 5, character: 2 })
  assert.equal(doc.position(1, 4), undefined)

  const state = await checked.promise
  assert.equal(state.status, "checked", state.error)
  assert.deepEqual(state.diagnostics, [])
  const hover = t.mock.method(LeanClient.prototype, "hover")
  assert.match(
    JSON.stringify(await doc.paper(version, 1)),
    /We first show.*Together these facts give/,
  )
  assert.deepEqual((await doc.paper(version, 2))?.blocks, [{ missing: 7, character: 21 }])
  assert.equal(hover.mock.callCount(), 0)
  await doc.entry(version, 1)
  await doc.entry(version, 1)
  await doc.paper(version, 1)
  assert.equal(hover.mock.callCount(), 1)
  const goals = await doc.goals(version, 1, 3)
  assert.equal(goals?.before?.[0].target, "Q ∧ P")
  assert.deepEqual(goals?.after, [])

  const pending = [doc.entry(version, 1), doc.paper(version, 1), doc.goals(version, 1, 0)]
  doc.show({ ...source, code: code.replace("3", "5") }, true)
  assert.deepEqual(await Promise.all(pending), [undefined, undefined, undefined])
  const next = doc.state.version
  assert.equal(doc.state.changedIndex, 0)
  assert.match((await doc.entry(next, 0))?.display ?? "", /x - 5/)
  doc.close()
  assert.equal(await doc.entry(next, 0), undefined)
  assert.equal(doc.check(), false)
})

test("Lean checks the same text that was parsed even if the caller reuses its buffer", async (t) => {
  const checked = Promise.withResolvers<DocumentState>()
  const doc = createDocument(process.cwd(), (state) => {
    if (state.status !== "checking") checked.resolve(state)
  })
  t.after(() => doc.close())
  const source = { name: "Example", code: "example : 1 = 2 := by rfl" }
  doc.show(source, true)
  source.code = "example : 1 = 1 := by rfl"
  const state = await checked.promise
  assert.equal(state.status, "checked", state.error)
  assert.equal((await doc.entry(state.version, 0))?.display, "1 = 2")
  assert.deepEqual((await doc.paper(state.version, 0))?.blocks, [])
  assert.ok(state.diagnostics.some((d) => d.severity === 1))
})

test("a checked definition proving a proposition is not a definition of a predicate", async (t) => {
  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(process.cwd(), (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  const source = {
    name: "Obligations",
    code: `def same (n : Nat) : n = n := by rfl
def predicate : Prop := True
example : Nat := 7
class Witness : Prop where
  ok : True
instance : Witness where
  ok := by trivial`,
  }
  doc.show(source, true)
  const v = doc.state.version
  assert.equal((await doc.entry(v, 0))?.hasProof, false)
  const state = await ready.promise
  assert.equal(state.status, "checked", state.error)
  assert.deepEqual(
    state.diagnostics.filter((d) => d.severity === 1),
    [],
  )
  assert.deepEqual(state.numbers, [1, 2, 1, 1, 1])
  assert.equal((await doc.entry(v, 0))?.hasProof, true)
  assert.match(JSON.stringify(await doc.paper(v, 0)), /by definition/)
  for (const i of [1, 2, 3]) {
    assert.equal((await doc.entry(v, i))?.hasProof, false)
    assert.equal(await doc.paper(v, i), undefined)
  }
  assert.equal((await doc.entry(v, 4))?.hasProof, true)
  assert.match((await doc.paper(v, 4))?.reason ?? "", /not yet supported/)
  doc.show({ ...source, code: source.code.replace("by trivial", "by sorry") })
  assert.equal(doc.state.changedIndex, 4)
  assert.equal(await doc.paper(v, 4), undefined)
})

test("a quantified local instance needs a proposition, not a type or predicate", async (t) => {
  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(process.cwd(), (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  const source = {
    name: "Quantified",
    code: `import Init
local instance : ∀ n : Nat, Nonempty (Fin (n + 1)) := fun _ => ⟨0⟩
local instance : ∀ n : Nat, Inhabited (Fin (n + 1)) := fun _ => ⟨0⟩
example : ∀ _ : Nat, Prop := fun n => n = n`,
  }
  doc.show(source, true)
  const v = doc.state.version
  assert.equal((await doc.entry(v, 0))?.hasProof, false)
  const state = await ready.promise
  assert.equal(state.status, "checked", state.error)
  assert.deepEqual(state.diagnostics, [])
  assert.equal((await doc.entry(v, 0))?.hasProof, true)
  const paper = await doc.paper(v, 0)
  assert.deepEqual(paper?.blocks, [])
  assert.match(paper?.reason ?? "", /not yet supported/)
  for (const i of [1, 2]) {
    assert.equal((await doc.entry(v, i))?.hasProof, false)
    assert.equal(await doc.paper(v, i), undefined)
  }
  doc.show({ ...source, code: source.code.replace("Nonempty", "Inhabited") })
  assert.equal(await doc.entry(v, 0), undefined)
  assert.equal(await doc.paper(v, 0), undefined)
})

test("unavailable Lean keeps the current statement and never supplies a proof", async (t) => {
  const failure = Promise.withResolvers<DocumentState>()
  const doc = createDocument(join(import.meta.filename, "missing"), (state) => {
    if (state.status !== "checking") failure.resolve(state)
  })
  t.after(() => doc.close())
  doc.show({ name: "Unavailable", code: "example : 1 = 1 := by rfl" }, true)
  const state = await failure.promise
  assert.equal(state.status, "unavailable")
  assert.ok(state.error)
  assert.equal((await doc.entry(state.version, 0))?.display, "1 = 1")
  assert.equal(await doc.paper(state.version, 0), undefined)
})

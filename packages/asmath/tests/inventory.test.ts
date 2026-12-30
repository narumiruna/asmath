import assert from "node:assert/strict"
import test from "node:test"
import { parseSource } from "../src/source.ts"
import { align, inventory as readInventory } from "../tools/inventory.ts"

function inventory(input: string) {
  return readInventory(input, "Tests/Virtual.lean")
}

test("Lean keeps private, local, anonymous and incomplete items at UTF-16 source positions", () => {
  const source = `import Init
namespace X
/- 🐈 -/ private theorem p : True := by trivial
example : True := by
  have h : True := by trivial
  exact h
example : True := by admit
axiom assumed : True
theorem draft : True := sorry
local instance : Inhabited Nat where default := 5
end X`
  const { commands, errors } = inventory(source.replaceAll("\n", "\r\n"))
  assert.deepEqual(errors, [])
  assert.equal(commands[0].kind, "Lean.Parser.Module.import")
  const [, , p, good, admitted, assumed, draft, local] = commands
  assert.deepEqual(p.start, { line: 2, character: "/- 🐈 -/ ".length })
  assert.deepEqual(p.end, { line: 2, character: source.split("\n")[2].length })
  const [decl] = p.declarations
  assert.match(decl.name, /^_private\.Tests\.Virtual\./)
  assert.equal(decl.userName, "X.p")
  assert.equal(decl.proof, true)
  assert.deepEqual(decl.selection?.start, { line: 2, character: 25 })
  assert.deepEqual(p.identifier, decl.selection)
  for (const example of [good, admitted]) {
    assert.equal(example.identifier, undefined)
    assert.equal(example.items[0].kind, "Lean.Parser.Command.example")
    assert.equal(example.items[0].proof, true)
    assert.deepEqual(example.declarations, [])
  }
  assert.equal(good.items[1].start.line, 4)
  assert.equal(good.sorry, false)
  assert.equal(admitted.sorry, true)
  assert.equal(assumed.declarations[0].kind, "axiom")
  assert.equal(assumed.declarations[0].proof, true)
  assert.equal(draft.declarations[0].sorry, true)
  assert.equal(draft.declarations[0].proof, true)
  assert.equal(local.declarations[0].instance, true)
  assert.equal(local.declarations[0].proof, false)
})

test("Lean selects the instance keyword through modifiers, attributes, priorities and wrappers", () => {
  const source = `import Init
namespace Probe
instance : Inhabited Nat := ⟨1⟩
local instance : Nonempty Nat := ⟨2⟩
scoped instance : Inhabited String := ⟨""⟩
@[inline] local /- instance 🐈 -/ instance (priority := low) : Inhabited Int := ⟨3⟩
local instance abcdefgh : Nonempty Bool := ⟨true⟩
set_option pp.all true in
open Classical in
local
  instance : Nonempty String := ⟨""⟩
end Probe`
  const { commands, errors } = inventory(source)
  assert.deepEqual(errors, [])
  const rows = parseSource(source)
  const { pairs, issues } = align(commands, rows)
  assert.deepEqual(issues, [])
  assert.deepEqual(
    pairs.flat().map(({ row, proof }) => [row, proof]),
    [
      [0, false],
      [1, true],
      [2, false],
      [3, false],
      [4, true],
      [5, true],
    ],
  )
  const instances = commands.filter((cmd) => cmd.declarations.length)
  for (const [i, cmd] of instances.entries()) {
    const { line } = rows[i].position
    const character = source.split("\n")[line].lastIndexOf(rows[i].name || "instance")
    const range = { start: { line, character }, end: { line, character: character + 8 } }
    assert.deepEqual(cmd.identifier, range)
    assert.deepEqual(cmd.declarations[0].selection, range)
    assert.deepEqual(cmd.items[0].instanceKeyword, rows[i].name ? undefined : range)
  }
  const named = instances[4]
  assert.equal(named.declarations[0].name, "Probe.abcdefgh")
  // Even an unnamed row after this eight-character selection cannot turn a name into a keyword.
  assert.ok(named.identifier)
  const forged = { ...rows[4], name: "", position: named.identifier.end }
  assert.equal(align([named], [forged]).pairs[0][0].row, null)
})

test("mutual anonymous instances own separate keywords without a command identifier", () => {
  const source = `import Init
mutual
  local instance : Inhabited Bool := ⟨true⟩
  local instance : Nonempty Nat := ⟨Nat.zero⟩
end`
  const { commands, errors } = inventory(source)
  assert.deepEqual(errors, [])
  const [, mutual] = commands
  assert.equal(mutual.identifier, undefined)
  const { pairs, issues } = align(commands, parseSource(source))
  assert.deepEqual(issues, [])
  assert.deepEqual(
    mutual.items.map((item) => item.instanceKeyword),
    [2, 3].map((line) => ({ start: { line, character: 8 }, end: { line, character: 16 } })),
  )
  assert.equal(pairs[1].length, 2)
  for (const [i, item] of mutual.items.entries()) {
    const pair = pairs[1].find((p) => p.row === i)
    assert.deepEqual(pair?.range, item.instanceKeyword)
    assert.equal(pair?.proof, i === 1)
  }
})

test("Lean selects the inner theorem name through single and nested command wrappers", () => {
  const { commands, errors } = inventory(`open Classical in
theorem opened : True := by trivial
set_option pp.all true in
open Classical in
theorem nestedProof : True := by trivial`)
  assert.deepEqual(errors, [])
  const [opened, nested] = commands
  for (const [command, name, line] of [
    [opened, "opened", 1],
    [nested, "nestedProof", 4],
  ] as const) {
    const [decl] = command.declarations
    assert.equal(decl.userName, name)
    assert.deepEqual(decl.selection, {
      start: { line, character: 8 },
      end: { line, character: 8 + name.length },
    })
    assert.deepEqual(command.identifier, decl.selection)
  }
})

test("Lean distinguishes proofs from predicates and data using the completed declaration type", () => {
  const { commands, errors } = inventory(`def h := True.intro
def P : Prop := True
def predicate (n : Nat) := n = n
abbrev reflProof {α : Sort u} (x : α) := Eq.refl x
def PropAlias := Prop
def Q : PropAlias := True
opaque opaqueProof : Q := h
class Law : Prop where
  ok : True
instance law : Law := ⟨h⟩
example := True.intro
example : Prop := True
example (p : Prop) (hp : p) := hp
example : Nat := by
  have _h := True.intro
  exact 0`)
  assert.deepEqual(errors, [])
  assert.deepEqual(commands[0].identifier, {
    start: { line: 0, character: 4 },
    end: { line: 0, character: 5 },
  })
  const declarations = commands.flatMap((c) => c.declarations)
  assert.ok(declarations.every((d) => typeof d.proof === "boolean"))
  assert.equal(declarations.find((d) => d.userName === "Law.ok")?.projectionOf, "Law")
  assert.equal(declarations.find((d) => d.userName === "h")?.projectionOf, undefined)
  const proof = new Map(declarations.map((d) => [d.userName, d.proof]))
  for (const name of ["h", "reflProof", "opaqueProof", "Law.mk", "Law.ok", "law"])
    assert.equal(proof.get(name), true, name)
  for (const name of ["P", "predicate", "PropAlias", "Q", "Law"])
    assert.equal(proof.get(name), false, name)
  const examples = commands
    .flatMap((c) => c.items)
    .filter((i) => i.kind === "Lean.Parser.Command.example")
  assert.deepEqual(
    examples.map((i) => i.proof),
    [true, false, true, false],
  )
})

test("Lean separates command deltas, quoted templates, expanded examples and guarded failures", () => {
  const { commands, errors } = inventory(`inductive Two where | a | b
macro "demoAnon" : command => do
  let a ← \`(example := True.intro)
  let b ← \`(example := 1)
  pure ⟨Lean.mkNullNode #[a.raw, b.raw]⟩
demoAnon
#guard_msgs (drop warning) in
example : True := by sorry
#guard_msgs (drop error) in
example : True := by exact false`)
  assert.deepEqual(errors, [])
  const [two, template, expanded, guarded, failure] = commands
  assert.deepEqual(two.identifier, {
    start: { line: 0, character: 10 },
    end: { line: 0, character: 13 },
  })
  assert.ok(two.declarations.some((d) => d.name === "Two" && d.kind === "inductive"))
  assert.ok(two.declarations.some((d) => d.name === "Two.a" && d.kind === "constructor"))
  assert.ok(two.declarations.some((d) => d.kind === "recursor" && d.auxiliary))
  assert.deepEqual(template.items, [])
  assert.deepEqual(expanded.declarations, [])
  assert.equal(expanded.items[0].kind, "Lean.Parser.Command.example")
  assert.deepEqual(
    expanded.items.map((i) => i.proof),
    [true, false],
  )
  assert.equal(guarded.sorry, true)
  assert.ok(guarded.guarded && failure.guarded)
  assert.ok(failure.items.some((i) => i.kind === "Lean.Parser.Command.example"))
})

test("Lean reports asynchronous errors and unprocessed input without dropping commands", () => {
  const { commands, errors } = inventory(`example : True := by exact unknownProof
example := missingTerm
#exit
theorem skipped : True := by trivial`)
  assert.ok(errors.some((e) => e.includes("unknownProof")))
  assert.ok(errors.some((e) => e.includes("stopped before the end")))
  assert.equal(commands[0].failed, true)
  assert.equal(commands[0].items[0].kind, "Lean.Parser.Command.example")
  assert.equal(commands[0].items[0].proof, true)
  assert.equal(commands[1].items[0].kind, "Lean.Parser.Command.example")
  assert.equal(commands[1].items[0].proof, null)
  assert.equal(commands.at(-1)?.kind, "Lean.Parser.Command.exit")
})

test("missing imports leave the header visible and block the file", () => {
  const { commands, errors } = inventory(
    "import MissingInventoryDependency\nexample : True := by trivial",
  )
  assert.ok(errors.some((e) => e.includes("MissingInventoryDependency")))
  assert.deepEqual(
    commands.map((c) => c.kind),
    ["Lean.Parser.Module.import"],
  )
})

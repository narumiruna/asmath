import assert from "node:assert/strict"
import test from "node:test"
import { renderToString } from "katex"
import { atomArgument } from "../src/atoms.ts"
import { parseSource } from "../src/source.ts"
import type { Trace } from "../src/trace.ts"

function checked(
  signature: string,
  facts: Record<string, string>,
  proof: string,
  symbols: string,
  references = "",
  target?: string,
  preamble = "",
) {
  const d = parseSource(`${preamble}\nlemma renamed ${signature} := by ${proof}`).at(-1)
  assert.ok(d?.conclusion)
  const [step] = d.steps
  const refs = (names: string) =>
    names
      .split(" ")
      .filter(Boolean)
      .map((s) => {
        const [text, name = text] = s.split(":")
        return { text, name, start: step.start, end: step.end }
      })
  const t: Trace = {
    step,
    before: { target: target ?? d.conclusion, facts: new Map(Object.entries(facts)), branch: "" },
    after: [],
    terms: [],
    rewrites: [],
    provenance: {
      kind: "tactic",
      target: "goal",
      symbols: refs(symbols),
      references: refs(references),
    },
  }
  return { t, d }
}

function reason({ t, d }: ReturnType<typeof checked>) {
  const blocks = atomArgument(t, d)
  assert.ok(blocks?.length, d.code)
  return blocks
    .map((b) => {
      assert.ok("paragraph" in b)
      return b.paragraph
        .map((r) => {
          if (typeof r === "string") return r
          renderToString(r.math, { throwOnError: true })
          return r.math
        })
        .join("")
    })
    .join(" ")
}

const ordered = "{X : Type*} [PartialOrder X] [OrderBot X] {z₁ : X}"
const inputs = { X: "Type u", po: "PartialOrder X", bot: "OrderBot X", "z₁": "X" }
const cover = (preamble = "") =>
  checked(
    `${ordered} : ⊥ ⋖ z₁ ↔ IsAtom z₁`,
    inputs,
    "simp only [IsAtom, CovBy, bot_lt_iff_ne_bot, not_imp_not]",
    "IsAtom",
    "IsAtom CovBy bot_lt_iff_ne_bot not_imp_not",
    undefined,
    preamble,
  )

test("a cover reason requires the preorder's strict relation in a root IsAtom definition", () => {
  const atom = `def IsAtom {A : Type} [Preorder A] [OrderBot A] (a : A) : Prop :=
  a ≠ ⊥ ∧ ∀ b, b < a → b = ⊥`
  assert.match(reason(cover(atom)), /no intermediate element/)
  for (const preamble of [
    atom.replace("[OrderBot A]", "[OrderBot A] [LT A]"),
    `local instance (priority := high) neverLT {T : Type} : LT T := ⟨fun _ _ => False⟩\n${atom}`,
  ]) {
    const { t, d } = cover(preamble)
    assert.equal(atomArgument(t, d), undefined, preamble)
  }
})

test("covers and strict lower intervals use both parts of the definition", () => {
  assert.match(reason(cover()), /z_\{1\} .*no intermediate element/)
  const singleton = checked(
    `${ordered} : Iio z₁ = {⊥} ↔ IsAtom z₁`,
    inputs,
    "simp [IsAtom, superset_antisymm_iff, bot_lt_iff_ne_bot]",
    "Iio:Set.Iio IsAtom",
    "IsAtom superset_antisymm_iff bot_lt_iff_ne_bot",
  )
  assert.match(reason(singleton), /both inclusions/)
  singleton.t.before.target = "Iio z₁ = {z₁} ↔ IsAtom z₁"
  assert.equal(atomArgument(singleton.t, singleton.d), undefined)
})

test("the upper interval carries its own least element, witnessed by the stated comparison", () => {
  const { t, d } = checked(
    "{X : Type} [PartialOrder X] {u v : X} (p : u ≤ v) : u ⋖ v ↔ IsAtom (⟨v, p⟩ : Set.Ici u)",
    { X: "Type", po: "PartialOrder X", u: "X", v: "X", p: "u ≤ v" },
    "simp",
    "IsAtom Set.Ici",
    "",
    "u ⋖ v ↔ IsAtom ⟨v, p⟩",
  )
  assert.match(reason({ t, d }), /least element u.*u < v/)
  assert.equal(
    atomArgument(t, { ...d, conclusion: d.conclusion?.replace("Set.Ici u", "Set.Ici v") }),
    undefined,
  )
  t.before.facts.set("p", "v ≤ u")
  assert.equal(atomArgument(t, d), undefined)
})

function disjoint(
  proof = "simp [← first.not_le_iff_disjoint, second.le_iff, diff, first.ne_bot]",
  preamble = "",
) {
  return checked(
    "{A : Type} [SemilatticeInf A] [OrderBot A] {u v : A} (first : IsAtom u) (second : IsAtom v) (diff : u ≠ v) : Disjoint u v",
    {
      A: "Type",
      inf: "SemilatticeInf A",
      bot: "OrderBot A",
      u: "A",
      v: "A",
      first: "IsAtom u",
      second: "IsAtom v",
      diff: "u ≠ v",
    },
    proof,
    "Disjoint",
    "not_le_iff_disjoint:IsAtom.not_le_iff_disjoint le_iff:IsAtom.le_iff ne_bot:IsAtom.ne_bot",
    undefined,
    preamble,
  )
}

test("a nonleast common lower bound would identify the atoms", () => {
  assert.match(reason(disjoint()), /common lower bound.*equal both.*u \\ne v/)
  const fake = disjoint(undefined, "def Disjoint {A : Type} (_ _ : A) : Prop := True")
  assert.equal(atomArgument(fake.t, fake.d), undefined)
  const swapped = disjoint("simp [← second.not_le_iff_disjoint, first.le_iff, diff, first.ne_bot]")
  assert.equal(atomArgument(swapped.t, swapped.d), undefined)
  for (const [key, type] of Object.entries({
    first: "IsAtom v",
    second: "IsCoatom v",
    diff: "u ≠ u",
    v: "B",
  })) {
    const { t, d } = disjoint()
    t.before.facts.set(key, type)
    assert.equal(atomArgument(t, d), undefined)
  }
})

test("a frame distributes meet over the join indexed by the set", () => {
  const { t, d } = checked(
    "{A : Type} [Frame A] {x : A} {T : Set A} (h : IsAtom x) : x ≤ sSup T ↔ ∃ y ∈ T, x ≤ y",
    { A: "Type", inst: "Frame A", x: "A", T: "Set A", h: "IsAtom x" },
    "simp [sSup_eq_iSup', h.le_iSup]",
    "sSup:SupSet.sSup",
    "sSup_eq_iSup' le_iSup:IsAtom.le_iSup",
  )
  assert.match(reason({ t, d }), /meet distributes.*Conversely.*x \\le y/)
  t.before.target = "x ≤ sSup T ↔ ∃ y ∈ T, y ≤ x"
  assert.equal(atomArgument(t, d), undefined)
})

test("in the implication order atoms and coatoms have opposite truth values", () => {
  const prop = (op: string, rhs: string, preamble = "") =>
    checked(
      `{q : Prop} : ${op} q ↔ ${rhs}`,
      { q: "Prop" },
      "simp",
      op,
      "",
      `${op} q ↔ ${rhs.replace(" ", "")}`,
      preamble,
    )
  assert.match(reason(prop("IsAtom", "q")), /q holds.*strictly below/)
  assert.match(reason(prop("IsCoatom", "¬ q")), /q is false.*strictly above/)
  for (const { t, d } of [
    prop("IsAtom", "¬ q"),
    prop("IsCoatom", "q"),
    prop("IsAtom", "q", "def IsAtom (q : Prop) : Prop := q"),
    prop("IsAtom", "q", 'local notation "IsAtom" => id'),
  ])
    assert.equal(atomArgument(t, d), undefined)
})

function dual(preamble = "") {
  return checked(
    "{X : Type} [Preorder X] : IsStronglyAtomic Xᵒᵈ ↔ IsStronglyCoatomic X",
    { X: "Type", inst: "Preorder X" },
    "simp [isStronglyAtomic_iff, isStronglyCoatomic_iff]",
    "IsStronglyAtomic IsStronglyCoatomic",
    "isStronglyAtomic_iff isStronglyCoatomic_iff",
    undefined,
    preamble,
  )
}

test("dual order requires both genuine cover conditions even for canonical names", () => {
  const classes = `class IsStronglyAtomic (Y : Type) [Preorder Y] : Prop where
  up (a b : Y) : a < b → ∃ x, a ⋖ x ∧ x ≤ b
class IsStronglyCoatomic (Y : Type) [Preorder Y] : Prop where
  down (a b : Y) : b < a → ∃ x, x ⋖ a ∧ b ≤ x`
  assert.match(reason(dual(classes)), /reverses covers/)
  for (const preamble of [
    `def IsStronglyAtomic (X : Type) [Preorder X] : Prop := True
     def IsStronglyCoatomic (X : Type) [Preorder X] : Prop := True
     theorem isStronglyAtomic_iff (X : Type) [Preorder X] : IsStronglyAtomic X ↔ True := Iff.rfl
     theorem isStronglyCoatomic_iff (X : Type) [Preorder X] : IsStronglyCoatomic X ↔ True := Iff.rfl`,
    "class IsStronglyAtomic (Y : Type) [Preorder Y] : Prop where\n  up : True",
    classes.replace("a ⋖ x", "x ⋖ a"),
    classes.replace("b ≤ x", "x ≤ b"),
    `${classes}\nnamespace Other\ndef IsStronglyAtomic := True\nend Other\nopen Other`,
    `${classes}\ntheorem isStronglyAtomic_iff : True := trivial`,
  ]) {
    const { t, d } = dual(preamble)
    assert.equal(atomArgument(t, d), undefined, preamble)
  }
})

test("dual order exchanges the two ends of a cover", () => {
  const { t, d } = dual()
  assert.match(reason({ t, d }), /reverses covers.*immediate predecessor/)
  t.before.target = "IsStronglyAtomic X ↔ IsStronglyCoatomic Xᵒᵈ"
  assert.equal(atomArgument(t, d), undefined)
})

function iso(preamble = "") {
  return checked(
    "{A B : Type} [PartialOrder A] [PartialOrder B] [OrderBot A] [OrderBot B] (g : A ≃o B) : IsAtomic A ↔ IsAtomic B",
    {
      A: "Type",
      B: "Type",
      a: "PartialOrder A",
      b: "PartialOrder B",
      c: "OrderBot A",
      d: "OrderBot B",
      g: "A ≃o B",
    },
    "simp only [isAtomic_iff, g.surjective.forall, g.surjective.exists, ← map_bot g, g.eq_iff_eq, g.le_iff_le, g.isAtom_iff]",
    "IsAtomic IsAtomic",
    "isAtomic_iff surjective:OrderIso.surjective forall:Function.Surjective.forall surjective:OrderIso.surjective exists:Function.Surjective.exists map_bot:OrderIso.map_bot eq_iff_eq:RelIso.eq_iff_eq le_iff_le:OrderIso.le_iff_le isAtom_iff:OrderIso.isAtom_iff",
    undefined,
    preamble,
  )
}

test("atomicity requires an atom below each nonleast element", () => {
  const cls = `class IsAtomic (Y : Type) [PartialOrder Y] [OrderBot Y] : Prop where
  property : ∀ b : Y, b = ⊥ ∨ ∃ a : Y, IsAtom a ∧ a ≤ b`
  assert.match(reason(iso(cls)), /preimage/)
  for (const preamble of [
    cls.replace("a ≤ b", "b ≤ a"),
    cls.replace(/property :.*/, "property : True"),
    "def IsAtomic (X : Type) : Prop := True",
  ]) {
    const { t, d } = iso(preamble)
    assert.equal(atomArgument(t, d), undefined, preamble)
  }
})

test("an order isomorphism transports atoms and the inverse transports them back", () => {
  const { t, d } = iso()
  assert.match(reason({ t, d }), /isomorphism g.*preimage.*inverse/)
  t.before.facts.set("g", "B ≃o A")
  assert.equal(atomArgument(t, d), undefined)
})

test("a pointwise cover changes one coordinate to an atom, equivalently a single update", () => {
  const family =
    "{I : Type} {F : I → Type} [∀ k, PartialOrder (F k)] [∀ k, OrderBot (F k)] {g : ∀ k, F k}"
  const facts = {
    I: "Type",
    F: "I → Type",
    po: "(k : I) → PartialOrder (F k)",
    bot: "(k : I) → OrderBot (F k)",
    g: "(k : I) → F k",
  }
  const goal = "IsAtom g ↔ ∃ x, IsAtom (g x) ∧ ∀ y, y ≠ x → g y = ⊥"
  const point = checked(
    `${family} : ${goal}`,
    facts,
    "simp only [← bot_covBy_iff, Pi.covBy_iff, bot_apply, eq_comm]",
    "IsAtom IsAtom",
    "bot_covBy_iff Pi.covBy_iff bot_apply:Pi.bot_apply eq_comm",
    goal.replace("∀ y", "∀ (y : I)"),
  )
  assert.match(reason(point), /one coordinate.*intermediate function.*index x/)
  point.t.before.target = point.t.before.target.replace("g y", "g x")
  assert.equal(atomArgument(point.t, point.d), undefined)
  const single = checked(
    `${family} [DecidableEq I] : IsAtom g ↔ ∃ x z, IsAtom z ∧ g = Function.update ⊥ x z`,
    { ...facts, eq: "DecidableEq I" },
    "simp [← bot_covBy_iff, covBy_iff_exists_right_eq]",
    "IsAtom IsAtom Function.update",
    "bot_covBy_iff covBy_iff_exists_right_eq:Pi.covBy_iff_exists_right_eq",
  )
  assert.match(reason(single), /Updating.*at x.*value z/)
  single.t.before.facts.set("bot", "(k : I) → OrderBot (G k)")
  assert.equal(atomArgument(single.t, single.d), undefined)
})

test("missing, stale, shadowed, untrusted and incomplete evidence cannot justify a reason", () => {
  for (const { t, d } of [cover(), disjoint()]) {
    const p = t.provenance
    assert.ok(p?.references?.length && p.symbols?.length)
    const stale = structuredClone(t)
    stale.step.end.character++
    const missing = structuredClone(t)
    missing.before.facts.delete("bot")
    const shadow = structuredClone(t)
    shadow.before.facts.set("IsAtom", "Prop → Prop")
    for (const bad of [
      stale,
      missing,
      shadow,
      { ...t, after: [t.before] },
      { ...t, before: { ...t.before, branch: "inl" } },
      { ...t, provenance: undefined },
      { ...t, provenance: { ...p, symbols: [] } },
      { ...t, provenance: { ...p, references: p.references.slice(1) } },
    ])
      assert.equal(atomArgument(bad, d), undefined)
    for (const ref of [...p.symbols, ...p.references]) {
      const name = ref.name
      ref.name = `Other.${name}`
      assert.equal(atomArgument(t, d), undefined)
      ref.name = name
    }
  }
})

import assert from "node:assert/strict"
import { existsSync } from "node:fs"
import { readFile } from "node:fs/promises"
import { join } from "node:path"
import test from "node:test"
import { createDocument, type DocumentState } from "@narumitw/prose/document"
import katex from "katex"
import { LeanClient } from "../src/lean.ts"
import type { Block } from "../src/paper.ts"

const fixture = await readFile(new URL("fixtures/Minimizers.lean", import.meta.url), "utf8")
const project = process.cwd()
const mathlib = ".lake/packages/mathlib/Mathlib"
const skip =
  !existsSync(join(project, mathlib, "Order/MinMax.lean")) ||
  !existsSync(join(project, "Optimlib/Problem/Basic.lean"))

function article(blocks?: Block[]) {
  assert.ok(blocks?.length, "no paragraphs")
  const formula = (tex: string) => {
    katex.renderToString(tex, { throwOnError: true, trust: false, strict: "ignore" })
    return tex
  }
  return blocks
    .map((block) => {
      if ("missing" in block) assert.fail(`Gap at line ${block.missing}`)
      if ("display" in block) return formula(block.display)
      return block.paragraph.map((r) => (typeof r === "string" ? r : formula(r.math))).join("")
    })
    .join("\n")
}

test("a new buffer rebinds downstream notation immediately, even during a delayed check", async (t) => {
  const started = Promise.withResolvers<void>()
  const finish = Promise.withResolvers<[]>()
  const check = t.mock.method(LeanClient.prototype, "check", () => {
    started.resolve()
    return finish.promise
  })
  const doc = createDocument(project, () => {})
  t.after(() => doc.close())
  const source = { name: "First.lean", code: fixture }
  doc.show(source)
  assert.equal(doc.state.status, "preview")
  assert.equal(check.mock.callCount(), 0)
  doc.show(source, true)
  const v = doc.state.version
  await started.promise
  const read = async (index: number) =>
    article((await doc.entry(doc.state.version, index))?.paragraphs)
  assert.match(await read(1), /same value/)
  assert.doesNotMatch(await read(2), /X|Set\.univ/)
  assert.equal(await doc.paper(v, 1), undefined)
  doc.show({ ...source, code: fixture.replace("x ∈ S ∧ IsMinOn f S x", "x ∈ S") })
  assert.doesNotMatch(await read(1), /same value|argmin/)
  finish.resolve([])
  await new Promise((resolve) => setImmediate(resolve))
  assert.equal(doc.state.status, "preview")
  assert.equal(await doc.entry(v, 1), undefined)
  assert.equal(await doc.paper(v, 1), undefined)
  assert.equal(await doc.goals(v, 2, 0), undefined)
  doc.show({ name: "Other.lean", code: fixture.slice(fixture.indexOf("example")) })
  assert.deepEqual(doc.state.labels, ["example · L1"])
  assert.doesNotMatch(await read(0), /argmin|global minimum/)
  assert.equal(doc.position(0, 0)?.line, 1)
  doc.show({ ...source, code: fixture.replaceAll("minimizers", "best").split("simpa")[0] })
  assert.match(await read(1), /same value/)
  assert.equal(check.mock.callCount(), 1)
})

test("checked propositions retain relation grouping and use proof arguments as premises", async (t) => {
  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(project, (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  doc.show(
    {
      name: "Predicates.lean",
      code: `example : (0 = 1) = (0 = 1) := by rfl
example (P : Nat → Prop) (n : Nat) (Q : Prop) (h : P n → Q) (hp : P n) : Q := by exact h hp
example : () = () := by rfl
example (x y : Nat) : (x, y) = (x, y) := by rfl`,
    },
    true,
  )
  const { version, status, diagnostics } = await ready.promise
  assert.equal(status, "checked")
  assert.deepEqual(diagnostics, [])
  const entry = await doc.entry(version, 0)
  assert.ok(entry)
  const { paragraphs, ...legacy } = entry
  const compatible: typeof entry = legacy
  assert.ok(!("paragraphs" in compatible))
  assert.equal(article(paragraphs), "(0 = 1) = (0 = 1).")
  assert.match(article((await doc.paper(version, 0))?.blocks), /by definition/)
  const proof = article((await doc.paper(version, 1))?.blocks)
  assert.match(proof, /From .*P n.* and P n, we obtain Q/)
  assert.doesNotMatch(proof, /hp|\\in /)
  for (const [index, pair] of [
    [2, "()"],
    [3, "(x,y)"],
  ] as const) {
    const statement = article((await doc.entry(version, index))?.paragraphs)
    assert.equal(
      statement
        .split("\n")
        .at(-1)
        ?.replace(/\\left|\\right|\s/g, ""),
      `${pair}=${pair}.`,
    )
    assert.match(article((await doc.paper(version, index))?.blocks), /by definition/)
  }
})

test("a timed-out proof query never replaces a statement or yields a completion mark", async (t) => {
  const ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(project, (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  doc.show({ name: "Timeout.lean", code: "example : 1 = 1 := by rfl" }, true)
  const { version, status } = await ready.promise
  assert.equal(status, "checked")
  const failed = t.mock.method(LeanClient.prototype, "goals", async () => {
    throw Error("Lean server timed out")
  })
  const [result, concurrent] = await Promise.all([doc.paper(version, 0), doc.paper(version, 0)])
  assert.deepEqual(result?.blocks, [])
  assert.match(result?.reason ?? "", /query failed/)
  assert.equal(result?.queryFailed, true)
  assert.deepEqual(concurrent, result)
  assert.equal(failed.mock.callCount(), 2) // one shared pair of before/after queries
  assert.match(article((await doc.entry(version, 0))?.paragraphs), /1 = 1/)
  failed.mock.restore()
  assert.match(article((await doc.paper(version, 0))?.blocks), /by definition/)
})

test("Optimlib: a definition, theorem and example read as one article after checking", {
  skip,
}, async (t) => {
  let checked = Promise.withResolvers<DocumentState>()
  const doc = createDocument(project, (state) => {
    if (state.status !== "checking") checked.resolve(state)
  })
  t.after(() => doc.close())
  doc.show({ name: "Minimizers.lean", code: fixture }, true)
  const { version, diagnostics, status, error } = await checked.promise
  assert.equal(status, "checked", error)
  assert.deepEqual(diagnostics, [])
  const entries = await Promise.all([0, 1, 2].map((i) => doc.entry(version, i)))
  assert.deepEqual(
    entries.map((e) => e?.kind),
    ["def", "theorem", "example"],
  )
  const [definition, theorem, example] = entries.map((e) => article(e?.paragraphs))
  const equality = article((await doc.paper(version, 1))?.blocks)
  const square = article((await doc.paper(version, 2))?.blocks)
  assert.match(definition, /global minimizers.*argmin.*x\\in S.*for all .*y\\in S/s)
  assert.match(theorem, /same value: f\(x\) = f\(y\)/)
  assert.match(
    equality,
    /y \\in S.*f\(x\) \\le f\(y\).*x \\in S.*f\(y\) \\le f\(x\).*f\(x\) = f\(y\)/s,
  )
  assert.match(example, /global minimum at x = 0/)
  assert.match(square, /nonnegative.*f\(0\) = 0 \\le y\^\{2\} = f\(y\)/s)
  assert.doesNotMatch(example + square, /X|unique/)
  assert.doesNotMatch(
    [definition, theorem, equality, example, square].join("\n"),
    /\b(?:hx|hy|exact|Type|IsMinOn|Set.univ|refine|simpa)\b|x = y/,
  )
  checked = Promise.withResolvers<DocumentState>()
  doc.show(
    {
      name: "Minimizers.lean",
      code: fixture.replace("intro y _", "intro f _").replace("sq_nonneg y", "sq_nonneg f"),
    },
    true,
  )
  const next = await checked.promise
  assert.deepEqual(next.diagnostics, [])
  assert.equal(article((await doc.entry(next.version, 2))?.paragraphs), example)
  assert.equal(article((await doc.paper(next.version, 2))?.blocks), square)

  checked = Promise.withResolvers<DocumentState>()
  const shadowed = `example (f : ℝ → ℝ) (S : Set ℝ) (x y : ℝ)
    (h : f x ≤ f y) (k : f y ≤ f x) :
    ∀ (minimizers : (ℝ → ℝ) → Set ℝ → Set ℝ),
      x ∈ minimizers f S → y ∈ minimizers f S → f x = f y := by
  intro minimizers hx hy
  exact le_antisymm h k`
  doc.show({ name: "Minimizers.lean", code: `${fixture}\n${shadowed}` }, true)
  const local = await checked.promise
  assert.equal(local.status, "checked")
  assert.ok(!local.diagnostics.some((d) => d.severity === 1))
  const generic = article((await doc.paper(local.version, 3))?.blocks)
  assert.match(generic, /Combining the two inequalities/)
  assert.doesNotMatch(generic, /minimizes|is a minimizer|[xy] \\in S/)

  checked = Promise.withResolvers<DocumentState>()
  doc.show(
    {
      name: "Minimizers.lean",
      code: fixture.replace(
        "example :",
        "variable (f : ℝ → ℝ) (h : f 0 = 1)\ninclude h in\nexample :",
      ),
    },
    true,
  )
  const included = await checked.promise
  assert.equal(included.status, "checked")
  assert.ok(!included.diagnostics.some((d) => d.severity === 1))
  assert.match(article((await doc.entry(included.version, 2))?.paragraphs), /f\(0\) = 1/)
  const proof = await doc.paper(included.version, 2)
  assert.ok(proof?.blocks.some((b) => "missing" in b))
  assert.doesNotMatch(JSON.stringify(proof), /f\(0\) = 0|global minimizer/)
})

test("library articles follow unsaved definitions, assumptions and both directions of a proof", {
  skip,
}, async (t) => {
  let ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(project, (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  async function show(file: string, code: string, invalid = false) {
    const previous = doc.state.version
    ready = Promise.withResolvers<DocumentState>()
    doc.show({ name: file, path: join(project, file), code }, true)
    assert.equal(await doc.paper(previous, 0), undefined)
    const { status, error, diagnostics, labels, version } = await ready.promise
    assert.equal(status, "checked", error)
    assert.equal(
      diagnostics.some((d) => d.severity === 1),
      invalid,
      JSON.stringify(diagnostics),
    )
    return async (name: string, reason?: RegExp) => {
      const i = labels.indexOf(name)
      const entry = await doc.entry(version, i)
      assert.ok(entry, name)
      const proof = await doc.paper(version, i)
      if (invalid) {
        assert.deepEqual(proof?.blocks, [])
        return ""
      }
      if (reason) {
        assert.ok(entry.hasProof, name)
        assert.match(article(proof?.blocks), reason, name)
      }
      return article(entry.paragraphs)
    }
  }
  const basic = "Optimlib/Problem/Basic.lean"
  const original = await readFile(join(project, basic), "utf8")
  for (const label of ["cost", "optimalValue"]) {
    const read = await show(basic, original.replaceAll("optimalValue", label))
    assert.match(await read(label), /infimum in the extended real line/)
    await read(`${label}_empty`, /Every extended real number.*lower bound.*greatest/s)
    await read(`le_${label}_iff`, /Conversely.*greatest lower bound/)
    await read(`mem_minimizers_iff_${label}`, /feasible.*lower bound.*Conversely.*minimality/s)
  }
  const minmax = `${mathlib}/Order/MinMax.lean`
  const order = await readFile(join(project, minmax), "utf8")
  const changed = order.replace("(hf : MonotoneOn f s)", "(hf : AntitoneOn f s)")
  assert.notEqual(changed, order)
  const invalid = await show(minmax, changed, true)
  await invalid("MonotoneOn.map_max")
  const ordered = await show(minmax, order)
  assert.match(
    await ordered("MonotoneOn.map_max", /a \\le b.*b \\le a.*monotonicity.*If .*If /s),
    /nondecreasing.*on/,
  )
  await ordered("min_cases", /linear order.*minimum/s)
  await ordered("max_idem", /reflexivity/)
  const tree = "Optimlib/Algorithm/BranchAndBound.lean"
  const branching = await show(tree, await readFile(join(project, tree), "utf8"))
  assert.match(await branching("BranchTree"), /split/)
  assert.match(
    await branching("points"),
    /empty.*singleton.*union of .*points.*\(l\).*points.*\(r\)/s,
  )
  assert.match(
    await branching("ValidBounds"),
    /b \\le f\(x\).*for every.*\\cup.*ValidBounds.*ValidBounds/s,
  )
  await branching("points_finite", /empty.*singleton.*induction hypotheses.*union is finite/s)
})

test("Optimlib and Mathlib: retain the original eleven proofs and check the new reasons", {
  skip,
}, async (t) => {
  let ready = Promise.withResolvers<DocumentState>()
  const doc = createDocument(project, (state) => {
    if (state.status !== "checking") ready.resolve(state)
  })
  t.after(() => doc.close())
  async function load(module: string) {
    const path = join(project, module + ".lean")
    ready = Promise.withResolvers<DocumentState>()
    doc.show({ name: module, path, code: await readFile(path, "utf8") }, true)
    const { status, diagnostics, version, error, labels } = await ready.promise
    assert.equal(status, "checked", error)
    assert.deepEqual(
      diagnostics.filter((d) => d.severity === 1),
      [],
    )
    return async (name: string, reason?: RegExp) => {
      const index = labels.indexOf(name)
      assert.ok(index >= 0, `${module}: ${name}`)
      const proof = await doc.paper(version, index)
      assert.ok(proof?.blocks.length, proof?.reason ?? name)
      const text = article(proof.blocks)
      if (reason) assert.match(text, reason)
    }
  }
  const basic = await load("Optimlib/Problem/Basic")
  for (const name of ["mem_minimizers_iff", "optimalValue_empty", "mem_localMinimizers_iff"])
    await basic(name)
  await basic("mem_minimizers_neg_iff", /Negation reverses order.*feasibility/s)
  await basic("minimizers_subset_localMinimizers", /neighborhood.*local minimizer/s)
  await basic("minimizers_nonempty_of_isCompact", /nonempty and compact.*extreme value/s)
  await basic("optimalValue_le", /infimum/)
  await basic("eq_of_mem_minimizers", /two inequalities/)
  const expansion = await load("Optimlib/Analysis/RightExpansion")
  await expansion("neg", /coefficient by coefficient/)
  const shortStep = await load("Optimlib/Algorithm/InteriorPoint/ShortStep")
  await shortStep("tendsto_gap", /geometric sequence.*fixed factor/s)
  await shortStep("LPNewtonDirection.product_shift", /Expanding.*linearized equation.*cancels/s)
  await shortStep("step_eq", /surjectivity.*unique solution.*given direction.*coincide/s)
  await shortStep("gap_iterate", /preserves neighborhood membership.*gap identity/s)
  const criterion = "Optimlib/Convex/SupportFunction"
  const robust = "Optimlib/Problem/Robust"
  const separate = existsSync(join(project, `${criterion}.lean`))
  const pointwise = await load(separate ? criterion : robust)
  await pointwise("supportFunction_le_coe_iff", /extended-real supremum.*every term/s)
  const support = separate ? await load(robust) : pointwise
  await support("robustAffine_iff_supportFunction_le", /adjoint.*pointwise criterion/s)
  await support("affineBall_subset_halfspace_iff", /affine ball criterion/)
  await support("robustBox_values", /projection identity.*first coordinates/s)
  await support("robustBox_optimalValue", /first coordinates.*infima agree/s)
  const sets = await load("Optimlib/Cone/SecondOrder/Robust")
  for (const shape of ["ClosedBall", "AffineBall"]) {
    await sets(`robust${shape}_values`, /hypothesis.*image under/s)
    await sets(`robust${shape}_optimalValue`, /infima agree.*attained/)
  }
  await sets("robustAffineBall_minimizers", /feasibility.*same points/s)
  const tangent = await load("OptimlibTest/PreimageTangent")
  await tangent("square_zero_derivative", /power rule.*zero linear map/s)
  const existence = await load("Optimlib/Problem/Existence")
  await existence(
    "minimizers_nonempty_of_isCompact_sublevel",
    /nonempty and compact.*lower semicontinuous.*If instead.*In either case/s,
  )
  const descent = await load("Optimlib/Analysis/Descent")
  await descent("gradient_step_le", /descent bound.*substitutions.*collecting/s)
  await descent("add_fderiv_le_of_convexOn", /slope of the chord.*chain rule/s)
  const order = await load(mathlib + "/Order/MinMax")
  for (const name of ["min_le_max", "min_right_comm", "le_of_max_le_left", "le_of_max_le_right"])
    await order(name)
  await order("max_le_max", /bounded above/)
  await order("lt_max_of_lt_left", /a &< b .*&\\le/)
  await order("max_min_distrib_left", /Either b .* or c .* smaller/)
  const ring = await load(mathlib + "/Algebra/Order/Ring/Basic")
  for (const name of ["Even.pow_le_pow_of_nonpos", "Even.pow_lt_pow_of_nonpos"])
    await ring(name, /Negating reverses.*exponent is even/s)
  await ring("Odd.pow_nonpos_iff", /odd.*cannot be zero.*negative/s)
  await ring("add_pow_le", /induction.*At zero.*At one.*step/s)
  await ring("Even.add_pow_le", /square bound.*preserves order.*commutes/s)
  const convex = await load(mathlib + "/Analysis/Convex/Extrema")
  await convex("IsMinOn.of_isLocalMinOn_of_convexOn_Icc")
  await convex("IsMinOn.of_isLocalMinOn_of_convexOn", /entire segment.*neighborhood.*global/s)
  await convex("IsMinOn.of_isLocalMin_of_convex_univ", /whole space.*global minimizer/s)
  const bounds = await load(mathlib + "/Order/Bounds/Basic")
  for (const name of ["upperBounds_empty", "not_bddAbove_iff", "isLeast_union_iff"])
    await bounds(name)
  const atoms = await load(mathlib + "/Order/Atoms")
  for (const name of ["IsAtom.disjoint_of_ne", "bot_covBy_iff", "IsAtom.le_sSup"]) await atoms(name)
  await atoms("IsAtom.ne_bot_iff_eq", /mutually exclusive/)
  const antichain = await load(mathlib + "/Order/Antichain")
  await antichain("eq'", /distinct.*could not relate/)
  await antichain("isAntichain_preimage_subtypeVal", /distinct/)
})

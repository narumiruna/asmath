import { readFileSync } from "node:fs"

function fixture(
  module: string,
  version: number,
  text: string,
  name: string,
  expect: string,
  expectedOp?: "max" | "min" | { comparisonVia: 2 | 3 | null },
  expectedMap?: "monotone" | "antitone" | "monotoneOn",
) {
  const identifier = name.slice(name.lastIndexOf(".") + 1)
  const prefix = text.slice(0, text.indexOf(identifier))
  const line = prefix.split("\n").length - 1
  const character = prefix.length - prefix.lastIndexOf("\n") - 1
  const selection = {
    start: { line, character },
    end: { line, character: character + identifier.length },
  }
  return { module, version, text, name, selection, expect, expectedOp, expectedMap }
}

export function cases() {
  const source = readFileSync(new URL("./Minimum.lean", import.meta.url), "utf8")
  const [imports, bestPoints] = source.split("\n\n", 2)
  const minimum = (ns: string, h: string, proof: string) => `${imports}

namespace ${ns}

${bestPoints}

theorem minimumValue {X : Type*} {f : X → ℝ} {S : Set X} {x y : X}
    (hx : x ∈ bestPoints f S) (hy : y ∈ bestPoints f S) (${h} : f x = f y) : f x = f y := by
  exact ${proof}

end ${ns}
`
  const antisymmetry = minimum("AsMathProbe", "h", "le_antisymm (hx.2 hy.1) (hy.2 hx.1)")
  const given = minimum("AsMathProbe", "h", "h")
  const renamed = minimum("RenamedProbe", "heq", "heq")
  const unsupported = renamed.replace("y ∈ bestPoints f S", "y ∈ S")
  const invalid = unsupported.replace("exact heq", "exact hx")
  const bound = `${imports}

namespace Demo
private theorem /- 🐈 -/ bound (a b : Nat) (h : a ≤ b) : a ≤ b := h
end Demo
`
  const unfinished = bound
    .replace(
      "private theorem",
      `theorem gap : True := by sorry
theorem keep (a b : Nat) (h : a ≤ b) (_ : True) : a ≤ b := h
private theorem`,
    )
    .replace(":= h\nend Demo", ":= keep a b h gap\nend Demo")
  const diagonal = `${imports}

namespace Diagonal
@[to_dual smaller]
theorem larger {α : Type*} [LinearOrder α] : Std.IdempotentOp (α := α) max :=
  ⟨by simp⟩
end Diagonal
`
  const single = diagonal.replace("@[to_dual smaller]\n", "")
  const alternate = diagonal.replace("by simp", "fun x => max_eq_left (le_refl x)")
  const part = `${imports}

namespace Upper
theorem part {α : Type*} [LinearOrder α] (a b c : α) (h : max a b ≤ c) : a ≤ c :=
  le_trans (le_max_left ..) h
end Upper
`
  const dualPart = part.replace("theorem part", "@[to_dual dualPart]\ntheorem part")
  const projected = dualPart.replace("le_trans (le_max_left ..) h", "(max_le_iff.mp h).1")
  const component = (type: string, proof: string) => `${imports}

namespace Extremes
@[to_dual dualRight]
theorem fromRight {α : Type*} [LinearOrder α] {x y z : α} ${type} :=
  ${proof}
end Extremes
`
  const weak = component(": x ≤ z → x ≤ max y z", "le_sup_of_le_right")
  const strict = component("(h : x < z) : x < max y z", "h.trans_le (le_max_right y z)")
  const byReference = strict.replace("h.trans_le (le_max_right y z)", "lt_max_of_lt_right h")
  const monotone = (type: string, proof: string) => `${imports}

namespace Shift
@[to_dual lowerMin]
theorem raiseMax {α : Type*} [LinearOrder α] ${type} :=
  ${proof}
end Shift
`
  const fixed = monotone("{a b : α} (c : α) (h : a ≤ b) : max c a ≤ max c b", "sup_le_sup_left h c")
  const referenced = fixed.replace("sup_le_sup_left h c", "max_le_max_left c h")
  const both = monotone("{a b c d : α} : a ≤ c → b ≤ d → max a b ≤ max c d", "sup_le_sup")
  const distribution = `${imports}

namespace Distribute
@[to_dual dualLaw]
theorem maxOverMin {α : Type*} [LinearOrder α] (a b c : α) :
    max a (min b c) = min (max a b) (max a c) :=
  sup_inf_left a b c
end Distribute
`
  const cited = distribution.replace("sup_inf_left", "max_min_distrib_left")
  const comparison = (proof: string) => `${imports}

namespace Compare
theorem extremes {α : Type*} [LinearOrder α] {a b : α} : min a b ≤ max a b :=
  ${proof}
end Compare
`
  const viaLeft = comparison("le_trans (min_le_left a b) (le_max_left a b)")
  const viaRight = comparison("le_trans (min_le_right a b) (le_max_right a b)")
  const citedComparison = comparison("min_le_max")
  const split = `${imports}

namespace Choose
@[to_dual dualChoice]
theorem pickMin {α : Type*} [LinearOrder α] (a b : α) :
    min a b = a ∧ a ≤ b ∨ min a b = b ∧ b < a := by
  grind
end Choose
`
  const citedSplit = split.replace("grind", "exact min_cases a b")
  const swap = `${imports}

namespace Swap
@[to_dual dualSwap]
theorem swapMin {α : Type*} [LinearOrder α] (a b c : α) :
    min (min a b) c = min (min a c) b := by
  rw [min_assoc, min_comm b, ← min_assoc]
end Swap
`
  const citedSwap = swap.replace(
    "rw [min_assoc, min_comm b, ← min_assoc]",
    "exact min_right_comm a b c",
  )
  const map = (type: string, proof: string) => `${imports}

namespace Image
@[to_dual dualImage]
theorem sendMax {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    ${type} := by
  ${proof}
end Image
`
  const globalProof = "rcases le_total a b with h | h <;> simp [h, hf h]"
  const preserving = map("{a b : α} (hf : Monotone f) : f (max a b) = max (f a) (f b)", globalProof)
  const reversing = map("{a b : α} (hf : Antitone f) : f (max a b) = min (f a) (f b)", globalProof)
  const restricted = (proof: string) =>
    map(
      `{s : Set α} {a b : α} (hf : MonotoneOn f s) (ha : a ∈ s) (hb : b ∈ s) :
    f (max a b) = max (f a) (f b)`,
      proof,
    )
  const onSet = restricted(`rcases le_total a b with h | h <;>
    simp only [max_eq_right, max_eq_left, hf ha hb, hf hb ha, h]`)
  const citedMap = restricted("exact hf.map_max ha hb")
  const errorBound = (recast: boolean) => `import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Tolerance
theorem divide {n : ℕ} {A tol x : ℝ} (hn : 0 < n) (ht : 0 < tol)
    (h : x ≤ A / n) (hc : A / tol ≤ n) : x ≤ tol :=
  h.trans ((div_le_iff₀ (Nat.cast_pos.mpr ${recast ? "(lt_of_le_of_lt le_rfl hn)" : "hn"})).mpr
    ((div_le_iff₀' ht).mp hc))

theorem decay {k : ℕ} {B p ε y : ℝ} (hp : 0 < p) (hp' : p < 1) (hb : 0 < B) (hε : 0 < ε)
    (h : y ≤ p ^ k * B) (hc : Real.log (ε / B) / Real.log p ≤ k) : y ≤ ε := by
  refine h.trans ((le_div_iff₀ hb).mp ?_)
  exact (Real.pow_le_iff_le_log hp (div_pos hε hb)).mpr
    ((div_le_iff_of_neg (Real.log_neg hp ${recast ? "(lt_of_lt_of_le hp' le_rfl)" : "hp'"})).mp hc)
end Tolerance
`
  const disjoint = "Mathlib.Order.Disjoint"
  const minMax = "Mathlib.Order.MinMax"
  const original = "AsMathProbe.minimumValue"
  const edited = "RenamedProbe.minimumValue"
  const privateName = `_private.${minMax}.0.Demo.bound`
  return [
    fixture(disjoint, 1, antisymmetry, original, "antisymmetry"),
    fixture(disjoint, 2, given, original, "assumption"),
    fixture(disjoint, 3, renamed, edited, "assumption"),
    fixture(disjoint, 4, unsupported, edited, "unsupported"),
    fixture(disjoint, 5, invalid, edited, "invalid"),
    fixture(disjoint, 6, antisymmetry, original, "antisymmetry"),
    fixture(minMax, 6, given, original, "assumption"),
    fixture(minMax, 7, bound, privateName, "assumption"),
    fixture(minMax, 8, bound.replace(":= h", ":= sorry"), privateName, "incomplete"),
    fixture(minMax, 9, unfinished, privateName, "incomplete"),
    fixture(minMax, 10, unfinished.replace(":= keep a b h gap", ":= h"), privateName, "assumption"),
    fixture(minMax, 11, single, "Diagonal.larger", "self", "max"),
    fixture(minMax, 12, diagonal, "Diagonal.smaller", "self", "min"),
    fixture(minMax, 13, alternate, "Diagonal.smaller", "orderIdempotence", "min"),
    fixture(minMax, 14, diagonal, "Diagonal.smaller", "self", "min"),
    fixture(minMax, 15, part, "Upper.part", "transitivity", "max"),
    fixture(minMax, 16, dualPart, "Upper.dualPart", "transitivity", "min"),
    fixture(minMax, 17, projected, "Upper.dualPart", "orderBound", "min"),
    fixture(minMax, 18, dualPart, "Upper.dualPart", "transitivity", "min"),
    fixture(minMax, 19, weak, "Extremes.fromRight", "latticeBound", "max"),
    fixture(minMax, 20, weak, "Extremes.dualRight", "latticeBound", "min"),
    fixture(minMax, 21, strict, "Extremes.fromRight", "strictTransitivity", "max"),
    fixture(minMax, 22, strict, "Extremes.dualRight", "strictTransitivity", "min"),
    fixture(minMax, 23, byReference, "Extremes.dualRight", "extremumBound", "min"),
    fixture(minMax, 24, strict, "Extremes.dualRight", "strictTransitivity", "min"),
    fixture(minMax, 25, fixed, "Shift.raiseMax", "latticeMonotonicity", "max"),
    fixture(minMax, 26, fixed, "Shift.lowerMin", "latticeMonotonicity", "min"),
    fixture(minMax, 27, referenced, "Shift.lowerMin", "extremumMonotonicity", "min"),
    fixture(minMax, 28, fixed, "Shift.lowerMin", "latticeMonotonicity", "min"),
    fixture(minMax, 29, both, "Shift.raiseMax", "latticeMonotonicity", "max"),
    fixture(minMax, 30, both, "Shift.lowerMin", "latticeMonotonicity", "min"),
    fixture(minMax, 31, distribution, "Distribute.maxOverMin", "latticeDistribution", "max"),
    fixture(minMax, 32, distribution, "Distribute.dualLaw", "latticeDistribution", "min"),
    fixture(minMax, 33, cited, "Distribute.dualLaw", "extremumDistribution", "min"),
    fixture(minMax, 34, distribution, "Distribute.dualLaw", "latticeDistribution", "min"),
    fixture(minMax, 35, viaLeft, "Compare.extremes", "transitivity", { comparisonVia: 2 }),
    fixture(minMax, 36, viaRight, "Compare.extremes", "transitivity", { comparisonVia: 3 }),
    fixture(minMax, 37, citedComparison, "Compare.extremes", "extremumComparison", {
      comparisonVia: null,
    }),
    fixture(minMax, 38, split, "Choose.pickMin", "checkedSplit", "min"),
    fixture(minMax, 39, split, "Choose.dualChoice", "checkedSplit", "max"),
    fixture(minMax, 40, citedSplit, "Choose.dualChoice", "extremumCases", "max"),
    fixture(minMax, 41, split, "Choose.dualChoice", "checkedSplit", "max"),
    fixture(minMax, 42, swap, "Swap.swapMin", "rewrite", "min"),
    fixture(minMax, 43, swap, "Swap.dualSwap", "rewrite", "max"),
    fixture(minMax, 44, citedSwap, "Swap.dualSwap", "extremumRearrangement", "max"),
    fixture(minMax, 45, swap, "Swap.dualSwap", "rewrite", "max"),
    fixture(minMax, 46, preserving, "Image.sendMax", "mapCases", "max", "monotone"),
    fixture(minMax, 47, preserving, "Image.dualImage", "mapCases", "min", "monotone"),
    fixture(minMax, 48, reversing, "Image.sendMax", "mapCases", "max", "antitone"),
    fixture(minMax, 49, reversing, "Image.dualImage", "mapCases", "min", "antitone"),
    fixture(minMax, 50, onSet, "Image.sendMax", "mapCases", "max", "monotoneOn"),
    fixture(minMax, 51, onSet, "Image.dualImage", "mapCases", "min", "monotoneOn"),
    fixture(minMax, 52, citedMap, "Image.dualImage", "extremumMap", "min", "monotoneOn"),
    fixture(minMax, 53, onSet, "Image.dualImage", "mapCases", "min", "monotoneOn"),
    fixture(minMax, 54, errorBound(false), "Tolerance.divide", "transitivity"),
    fixture(minMax, 55, errorBound(true), "Tolerance.divide", "errorBound"),
    fixture(minMax, 56, errorBound(false), "Tolerance.divide", "transitivity"),
    fixture(minMax, 57, errorBound(false), "Tolerance.decay", "transitivity"),
    fixture(minMax, 58, errorBound(true), "Tolerance.decay", "errorBound"),
    fixture(minMax, 59, errorBound(false), "Tolerance.decay", "transitivity"),
  ]
}

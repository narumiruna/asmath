import { comparison, connected } from "./inference.ts"
import { formula, render } from "./math.ts"
import type { Block } from "./paper.ts"
import type { Trace } from "./trace.ts"

// The type of the whole application is a premise, not a justification for
// arbitrary simplification. Account for the projection and the remaining change.
export function simplification(t: Trace): Block[] | undefined {
  const { target, facts } = t.before
  const [term] = t.terms
  const { provenance } = t
  if (!provenance?.usingHover || !term || t.after.length || !/^simpa\s+using\s/.test(t.step.text))
    return
  const has = (name: string) => provenance.references?.some((ref) => ref.name === name)
  if (has("Eq.trans") && term === target) {
    const match = t.step.text.match(/\busing\s+\((\S+)\)\.trans\s+(\S+)$/)
    if (!match) return
    const x = facts.get(match[1])
    const y = facts.get(match[2])
    const a = x && comparison(x)
    const b = y && comparison(y)
    const end = comparison(target)
    if (!a || !b || end?.op !== "=" || !connected(end, [a, b])) return
    return [
      {
        paragraph: [
          "By transitivity, ",
          { math: render([...a.left, "=", ...a.right, "=", ...b.right]) },
          ".",
        ],
      },
    ]
  }
  if (has("Optimlib.HasRightExpansion.const") && has("Optimlib.HasRightExpansion.sub")) {
    const m = t.step.text.match(/\busing\s+\(const\s+\(0\s*:\s*([\p{L}\d_]+)\)\)\.sub\s+(\S+)$/u)
    const expansion = m && facts.get(m[2])?.match(/^HasRightExpansion (\S+) (\S+) (\S+) (\S+)$/)
    if (!m || !expansion) return
    const [, f, x, a, c] = expansion
    if (facts.get(f) !== `ℝ → ${m[1]}` || [x, a, c].some((v) => facts.get(v) !== m[1])) return
    const v = target.match(/^HasRightExpansion \(fun (\S+) => /)?.[1]
    if (
      !v ||
      target !== `HasRightExpansion (fun ${v} => -${f} ${v}) (-${x}) (-${a}) (-${c})` ||
      term !== `HasRightExpansion (fun ${v} => 0 - ${f} ${v}) (0 - ${x}) (0 - ${a}) (0 - ${c})`
    )
      return
    return [
      {
        paragraph: [
          "Subtract the right-hand expansion of ",
          { math: render([f]) },
          " from that of the zero function. All three coefficients of the zero function vanish. Subtracting coefficient by coefficient, we find that the coefficients of ",
          { math: `-${render([f])}` },
          " are ",
          { math: [x, a, c].map((v) => `-${render([v])}`).join(", ") },
          ", respectively.",
        ],
      },
    ]
  }
  if (has("Filter.Tendsto.mul_const") && has("tendsto_pow_atTop_nhds_zero_of_lt_one")) {
    const m = target.match(/^Tendsto \(fun (\S+) => (.+) \^ \1 \* (.+)\) atTop \(𝓝 0\)$/)
    const v = term.match(/^Tendsto \(fun (\S+) => /)?.[1]
    if (!m || !v) return
    const [, n, base, factor] = m
    if (
      term !== `Tendsto (fun ${v} => ${base} ^ ${v} * ${factor}) atTop (𝓝 (0 * ${factor}))` ||
      !provenance.premises?.includes(`0 < ${base}`) ||
      !provenance.premises.includes(`${base} < 1`)
    )
      return
    const q = formula(base)
    const k = formula(factor)
    if (!q || !k) return
    return [
      {
        paragraph: [
          "Since ",
          { math: `0 < ${q} < 1` },
          ", the geometric sequence ",
          { math: `(${q})^{${render([n])}}` },
          " tends to zero. Multiplication by the fixed factor ",
          { math: k },
          " preserves this limit.",
        ],
      },
    ]
  }
  if (has("hasFDerivAt_id") && has("HasFDerivAt.pow") && has("HasFDerivAt.fderiv")) {
    const match = target.match(/^fderiv ℝ \(fun (\S+) => \1 \^ (\d+)\) 0 = 0$/)
    const v = term.match(/^fderiv ℝ \(fun (\S+) => /)?.[1]
    if (!match || !v) return
    const n = match[2]
    if (
      !Number.isSafeInteger(+n) ||
      +n < 2 ||
      term !==
        `fderiv ℝ (fun ${v} => id ${v} ^ ${n}) 0 = (${n} • id 0 ^ (${n} - 1)) • ContinuousLinearMap.id ℝ ℝ`
    )
      return
    const x = render([match[1]])
    return [
      {
        paragraph: [
          "The identity has derivative one. By the power rule, the derivative of ",
          { math: `${x} \\mapsto ${x}^{${n}}` },
          " at zero multiplies each increment by ",
          { math: `${n}\\cdot 0^{${n}-1}=0` },
          ". It is therefore the zero linear map.",
        ],
      },
    ]
  }
}

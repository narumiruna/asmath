import { formula, relation } from "./math.ts"
import type { Goal, Trace } from "./trace.ts"

type Run = string | { math: string }
export type Block =
  { paragraph: Run[] } | { display: string } | { missing: number; character: number }
const raw = String.raw

// Keep prose separate from KaTeX input. All interpolations here are math.
class Passage {
  blocks: Block[] = []
  current?: Run[]

  say(strings: TemplateStringsArray, ...math: string[]) {
    if (!this.current) {
      this.current = []
      this.blocks.push({ paragraph: this.current })
    } else this.current.push(" ")
    strings.forEach((s, i) => {
      if (s) this.current!.push(s)
      if (i < math.length) this.current!.push({ math: math[i] })
    })
  }
  display(display: string) {
    this.blocks.push({ display })
    this.current = undefined
  }
  missing(t: Trace) {
    this.blocks.push({ missing: t.step.start.line + 1, character: t.step.start.character })
    this.current = undefined
  }
}

function math(s: string) {
  const rendered = formula(s.replace(/^¬([^=∧∨]+) = (.+)$/, "$1 ≠ $2"))
  if (!rendered) throw Error("Unsupported expression")
  return rendered
}
function changes(from: Goal, to: Goal) {
  return [...to.facts].filter(
    ([name, type]) => from.facts.get(name) !== type && !name.startsWith("inst✝"),
  )
}
function aligned(first: string, rows: string[]) {
  return raw`\begin{aligned}${first} &${rows.join(" \\\\ &")}\end{aligned}`
}

type Relation = NonNullable<ReturnType<typeof relation>>

function connected(end: Relation, links: Relation[]) {
  if (!links.length || links[0].left !== end.left || links.at(-1)!.right !== end.right) return
  if (links.some((b, i) => i > 0 && links[i - 1].right !== b.left)) return
  const allowed = ["\\le", "<"].includes(end.op)
    ? ["\\le", "<", "="]
    : ["\\ge", ">"].includes(end.op)
      ? ["\\ge", ">", "="]
      : [end.op]
  if (links.some((b) => !allowed.includes(b.op)) || !links.some((b) => b.op === end.op)) return
  return aligned(
    end.left,
    links.map((b) => `${b.op} ${b.right}`),
  )
}

// Join the actual premises of transitivity only when their middle terms
// agree and the endpoints match the enclosing judgment.
function chain(t: Trace) {
  if (!/\b(?:\w+_)?trans\b/.test(t.step.text)) return
  const known = t.step.text
    .split(/[\s()]+/)
    .map((s) => s.replace(/\.trans$/, ""))
    .flatMap((s) => t.before.facts.get(s.replace(/\.(le|ge)$/, "")) ?? [])
  const links = [...t.terms, ...known].map(relation).filter((r): r is Relation => !!r)
  const bound = /\bneg_le_of_abs_le\b/.test(t.step.text)
  const end = relation(bound ? (t.terms[0] ?? "") : t.before.target)
  if (!end) return
  for (const a of links) {
    if (a.left !== end.left || a.right === end.right) continue
    for (const b of links) {
      const display = connected(end, [a, b])
      if (display) return { bound, display }
    }
  }
}

function exact(p: Passage, t: Trace) {
  const body = t.step.text
    .slice(6)
    .trim()
    .replace(/^\(([\p{L}\d_']+)\)\./u, "$1.")
  const [head, arg] = body.split(/\s+/)
  const premise = t.before.facts.get(head)
  const argument = t.before.facts.get(arg)
  const factor = t.terms.find((s) => s.startsWith("0 < "))
  const target = math(t.before.target)
  const deduction = chain(t)
  if (deduction) {
    if (/\babs_real_inner_le_norm\b/.test(body) && /\bmul_le_mul\b/.test(body)) {
      p.say`By the Cauchy–Schwarz inequality and the bounds on the two nonnegative norms, we have`
    } else p.say`Combining the two relations gives`
    p.display(deduction.display)
    if (deduction.bound) p.say`It follows that ${target}.`
  } else if (/^(?:Iff\.)?rfl$/.test(body)) p.say`The two sides agree by definition.`
  else if (t.before.facts.has(body)) p.say`The hypotheses give ${target}.`
  else if (premise && argument && body === `${head} ${arg}` && relation(premise)?.op === "\\to") {
    p.say`From ${math(premise)} and ${math(argument)}, we obtain ${target}.`
  } else if (
    body.endsWith(".symm") &&
    (t.before.facts.has(body.slice(0, -5)) || (body.startsWith("(") && t.terms.length))
  ) {
    const original = t.before.facts.get(body.slice(0, -5)) ?? t.terms[0]
    const eq = relation(original)
    if (!eq || !["=", "\\iff"].includes(eq.op)) return p.missing(t)
    p.say`We obtain the result by reversing the two sides of ${math(original)}.`
  } else if (/^(?:Nat\.|Int\.|Real\.)?(?:add|mul)_comm$/.test(head)) {
    p.say`By commutativity, ${target}.`
  } else if (/^le_of_mul_le_mul_(left|right)$/.test(head) && factor && argument) {
    p.say`Since ${math(factor)}, we can cancel this positive factor on both sides to obtain ${target}.`
  } else if (
    body.includes("and_congr_right") &&
    body.includes("norm_eq_iInf_iff_real_inner_le_zero")
  ) {
    p.say`For a point in the cone, the variational characterization of a nearest point in a convex set gives`
    p.display(target)
  } else if (body.endsWith(".choose_eq_iff") && t.terms[0]?.startsWith("∃!")) {
    p.say`By uniqueness, the chosen element is the only one that satisfies the stated conditions.`
  } else if (
    body.startsWith("isClosed_le ") &&
    body.includes("WithLp.continuous_snd") &&
    body.includes("WithLp.continuous_fst")
  ) {
    p.say`Both coordinate maps and the norm are continuous. Thus the two sides of the inequality are continuous functions, so the set where the first is at most the second is closed.`
  } else if (/^\(secondOrderCone .+\)\.convex$/.test(body)) {
    p.say`This set is the second-order cone, which is convex.`
  } else if (body.startsWith("⟨ProperCone.mem_innerDual.mpr ") && body.includes(".ge.trans ")) {
    const [member, zero] = t.before.target.split(" ∧ ")
    const facts = [...t.before.facts.values()]
    if (
      !zero?.endsWith(" = 0") ||
      !facts.includes(zero) ||
      !member.includes(" ∈ ProperCone.innerDual ")
    )
      return p.missing(t)
    const bound = facts.find((s) => s.startsWith("∀ ") && s.includes(`, ${zero.slice(0, -4)} ≤ `))
    if (!bound) return p.missing(t)
    p.say`Hence ${math(zero)}. Substituting into the hypothesis gives ${math(bound.replace(`, ${zero.slice(0, -4)} ≤ `, ", 0 ≤ "))}, which means ${math(member)}.`
  } else if (/^\S+\.(1|2|left|right)$/.test(body) && t.before.facts.has(body.split(".")[0])) {
    const h = t.before.facts.get(body.split(".")[0])!
    p.say`From ${math(h)} we obtain ${target}.`
  } else if (
    /^⟨[^⟨⟩]+⟩$/.test(body) &&
    body
      .slice(1, -1)
      .split(",")
      .every((x) => t.before.facts.has(x.trim()))
  ) {
    p.say`Together these facts give ${target}.`
  } else p.missing(t)
}

function introduce(p: Passage, t: Trace) {
  const fresh = changes(t.before, t.after[0])
  const branch = t.before.branch.split(".").at(-1)
  if (branch === "mpr" || branch === "mp") {
    p.current = undefined
    if (branch === "mpr") p.say`We now prove the converse.`
    else p.say`We first prove the forward implication.`
  }
  for (const [name, type] of fresh) {
    if (fresh.some(([, h]) => h.startsWith(`${name} ∈ `))) continue
    if (type.startsWith("∀")) p.say`Suppose that ${math(type)}.`
    else if (
      /^(?:WithLp |EuclideanSpace |ℝ$|ℕ$|ℤ$|Nat$|Real$)/.test(type) ||
      t.before.facts.get(type)?.startsWith("Type")
    ) {
      p.say`Take any ${math(name) + " \\in " + math(type)}.`
    } else if (fresh.some(([x]) => type.startsWith(`${x} ∈ `))) {
      const point = type.match(/^([\p{L}\d_']+) ∈ secondOrderCone /u)?.[1]
      const member = point ? type.replace(point, `${point} = (${point}.fst, ${point}.snd)`) : type
      p.say`Take any ${math(member)}.`
    } else p.say`Assume ${math(type)}.`
  }
  if (!fresh.length) p.missing(t)
}

function dualBySymmetry(p: Passage, t: Trace, next?: Trace) {
  if (
    !t.step.text.includes("ProperCone.mem_innerDual") ||
    !next?.step.text.includes("real_inner_comm") ||
    next.after.length ||
    next.before.target !== t.rewrites.at(-1)
  )
    return false
  const start = relation(t.before.target)
  const result = next.before.target
    .replace(/\s+/g, " ")
    .match(
      /^\(∀ ⦃([^ :]+) : [^⦄]+⦄, \1 ∈ ↑\((.+)\) → 0 ≤ ⟪\1, ([^, ]+)⟫\) ↔ ∀ ([^ ]+) ∈ \2, 0 ≤ ⟪\3, \4⟫$/,
    )
  if (!result || start?.op !== "\\iff") return false
  const [, , set, x, y] = result
  const condition = (a: string, b: string) => math(`∀ ${y} ∈ ${set}, 0 ≤ ⟪${a}, ${b}⟫`)
  p.say`The definition of the dual cone, symmetry of the real inner product and the pointwise characterization of the cone give the following equivalences:`
  p.display(
    aligned(
      start.left,
      [condition(y, x), condition(x, y), start.right].map((s) => `\\iff ${s}`),
    ),
  )
  return true
}

function rewrite(p: Passage, t: Trace) {
  const to = t.after[0]
  if (/\]\s+at\b/.test(t.step.text)) {
    if (!to) {
      const name = t.step.text.match(/\]\s+at\s+(\S+)$/)?.[1]
      const initial = name && t.before.facts.get(name)
      if (!initial || !relation(initial) || t.rewrites.at(-1) !== t.before.target)
        return p.missing(t)
      p.say`Rewriting the preceding relation gives`
      p.display(
        aligned(
          math(initial),
          t.rewrites.map((s) => `\\iff ${math(s)}`),
        ),
      )
      return
    }
    const facts = changes(t.before, to)
    if (!facts.length) return p.missing(t)
    for (const [, fact] of facts) p.say`Thus ${math(fact)}.`
    return
  }
  const start = relation(t.before.target)
  const steps = t.rewrites.map(relation)
  if (
    start &&
    ["\\iff", "="].includes(start.op) &&
    steps.length &&
    steps.every((s) => s && s.op === start.op && s.right === start.right)
  ) {
    const sides = [start.left, ...steps.map((s) => s!.left)].filter(
      (x, i, all) => !i || all[i - 1] !== x,
    )
    if (sides.length === 1) return p.missing(t)
    if (!to && sides.at(-1) !== start.right) sides.push(start.right)
    if (
      t.step.text.includes("coneProjection_sub_eq_iff") &&
      t.step.text.includes("innerDual_secondOrderCone")
    ) {
      p.say`Apply the projection criterion for closed convex cones, then use the self-duality of the second-order cone:`
    } else if (/^rw\s*\[mem_secondOrderCone\]$/.test(t.step.text) && start.op === "\\iff") {
      const point = t.before.target.match(/^([\p{L}\d_']+) ∈ /u)?.[1]
      if (point) p.say`Write ${math(`${point} = (${point}.fst, ${point}.snd)`)}.`
      p.say`By the definition of the second-order cone, ${sides[0]} is equivalent to ${steps[0]!.left}.`
      return
    } else p.say`Successive substitutions give`
    p.display(
      aligned(
        sides[0],
        sides.slice(1).map((s) => `${start.op} ${s}`),
      ),
    )
  } else if (
    start &&
    !to &&
    ["\\iff", "="].includes(start.op) &&
    steps.length &&
    steps.every((s) => s && s.op === start.op)
  ) {
    // Rewrites can affect both sides. Read the right-hand changes in reverse.
    const sides = [
      start.left,
      ...steps.map((s) => s!.left),
      ...steps.map((s) => s!.right).reverse(),
      start.right,
    ].filter((x, i, all) => !i || all[i - 1] !== x)
    if (sides.length < 2) return p.missing(t)
    p.say`Substituting on both sides gives`
    p.display(
      aligned(
        sides[0],
        sides.slice(1).map((s) => `${start.op} ${s}`),
      ),
    )
  } else if (to) {
    p.say`After substitution, it suffices to prove`
    p.display(math(to.target))
  } else if (steps.at(-1) && steps.at(-1)?.left === steps.at(-1)?.right) {
    p.say`After substitution, both sides equal ${steps.at(-1)!.left}.`
  } else p.missing(t)
}

// Read the expanded right side at the comma after the inner product rewrite.
function productEstimate(p: Passage, t: Trace, next?: Trace) {
  if (!t.step.text.includes("WithLp.prod_inner_apply") || !next?.step.text.startsWith("exact "))
    return false
  const orig = relation(t.before.target)
  const expanded = t.rewrites
    .map(relation)
    .find(
      (r) =>
        r?.left === "0" && r.op === "\\le" && r.right.includes(" + ") && r.right.includes("\\cdot"),
    )
  if (
    orig?.left !== "0" ||
    orig.op !== "\\le" ||
    !expanded ||
    !chain(next)?.bound ||
    t.after[0]?.target !== next.before.target
  )
    return false
  exact(p, next)
  p.say`Expanding the inner product on the product space gives`
  p.display(aligned(orig.right, [`= ${expanded.right}`, "\\ge 0"]))
  return true
}

function have(p: Passage, t: Trace) {
  if (/:=\s*by$/.test(t.step.text)) {
    p.say`We first show that ${math(t.after[0].target)}.`
    return
  }
  const facts = changes(t.before, t.after[0])
  if (facts.length !== 1) return p.missing(t)
  const fact = facts[0][1]
  const member = t.terms.find((s) => /^[^∀]+ ∈ /.test(s))
  if (!member || !fact.includes("⟪") || !fact.includes(member.split(" ∈ ")[0])) {
    const body = t.step.text.slice(t.step.text.indexOf(":=") + 2).trim()
    if (body.includes("norm_eq_iInf_iff_real_inner_le_zero")) {
      p.say`The variational characterization of a nearest point gives ${math(fact)}.`
    } else if (
      body.startsWith("sub_nonpos.mpr ") &&
      t.terms[0] &&
      relation(t.terms[0])?.op === "\\le"
    ) {
      p.say`Rearranging ${math(t.terms[0])} gives ${math(fact)}.`
    } else if (body.startsWith("by ")) {
      finish(p, {
        ...t,
        step: { ...t.step, text: body.slice(3) },
        before: { ...t.before, target: fact },
      })
    } else {
      exact(p, {
        ...t,
        step: { ...t.step, text: `exact ${body}` },
        before: { ...t.before, target: fact },
      })
    }
    return
  }
  const witness = member.split(" ∈ ")[0]
  p.say`Taking ${math(member)} in the hypothesis gives`
  let expanded = ""
  const v = fact.match(/^0 ≤ ⟪([\p{L}\d_']+), /u)?.[1]
  if (
    v &&
    fact === `0 ≤ ⟪${v}, ${witness}⟫` &&
    t.before.facts.get(v)?.startsWith("WithLp 2 (ℝ × ")
  ) {
    const pair = witness.match(/^WithLp\.toLp 2 \(([^,]+), (.+)\)$/)
    if (pair && pair[2] === "0") {
      expanded = math(`${v}.fst` + (pair[1] === "1" ? "" : ` * (${pair[1]})`))
    } else if (pair && pair[2] === `-${v}.snd`) {
      const factor = pair[1] === `‖${v}.snd‖` ? pair[1] : `(${pair[1]})`
      expanded = math(`${v}.fst * ${factor} - ‖${v}.snd‖ ^ 2`)
    }
  }
  p.display(math(fact) + (expanded ? ` = ${expanded}` : ""))
}

function finish(p: Passage, t: Trace) {
  const target = math(t.before.target)
  const tactic = t.step.text.split(/\s+/)[0]
  if (tactic === "exact") exact(p, t)
  else if (tactic === "rfl") p.say`The two sides agree by definition.`
  else if (tactic === "assumption") p.say`This is precisely the hypothesis ${target}.`
  else if (tactic === "ring" || tactic === "ring_nf")
    p.say`Expanding and collecting like terms gives ${target}.`
  else if (tactic === "norm_num") p.say`Direct calculation gives ${target}.`
  else if (tactic === "linarith")
    p.say`A linear combination of the given relations yields ${target}.`
  else if (tactic === "abel" || tactic === "module")
    p.say`Collecting terms and combining coefficients gives ${target}.`
  else if (tactic === "trivial") p.say`The claim follows immediately.`
  else if (/^(?:d?simp|simpa)$/.test(tactic)) {
    if (t.step.text.includes("real_inner_comm") && relation(t.before.target)?.op === "\\iff")
      p.say`The two conditions are equivalent by symmetry of the real inner product.`
    else {
      const zero = [...t.before.facts.values()].find(
        (f) => f.endsWith(" = 0") && t.before.target.startsWith(`‖${f.slice(0, -4)}‖ ≤ `),
      )
      if (zero) p.say`Here ${math(`‖${zero.slice(0, -4)}‖ = 0`)}, so ${target}.`
      else if (t.terms.length && t.terms[0] !== t.before.target)
        p.say`Simplifying ${math(t.terms[0])} gives ${target}.`
      else p.say`Simplifying gives ${target}.`
    }
  } else p.missing(t)
}

export function compose(trace: Trace[]): Block[] {
  const p = new Passage()
  const branches = new Map<string, { condition: string; split: Trace }>()
  for (let i = 0; i < trace.length; i++) {
    const t = trace[i]
    const next = trace[i + 1]
    const tactic = t.step.text.split(/\s+/)[0]
    const to = t.after[0]
    try {
      const branch = branches.get(t.before.branch)
      if (branch) {
        branches.delete(t.before.branch)
        p.current = undefined
        p.say`Suppose ${math(branch.condition)}.`
      }
      if (t.step.text.includes("<;>")) p.missing(t)
      else if (tactic === "calc") {
        const end = relation(t.before.target)
        const rows = t.terms.map(relation)
        const display = end && rows.every((r): r is Relation => !!r) && connected(end, rows)
        if (!display) p.missing(t)
        else {
          p.say`We have`
          p.display(display)
        }
      } else if (tactic === "by_cases" && t.after.length === 2) {
        for (const g of t.after) {
          const fact = changes(t.before, g).at(-1)
          if (!fact || !g.branch) p.missing(t)
          else branches.set(g.branch, { condition: fact[1], split: t })
        }
      } else if (tactic === "constructor" && t.after.length === 2) {
        const labels = t.after.map((g) => g.branch.split(".").at(-1)).join(",")
        if (labels === "left,right") p.say`We prove the two claims separately.`
        else if (labels !== "mp,mpr") p.missing(t)
      } else if (/^r?intros?$/.test(tactic) && to) introduce(p, t)
      else if (tactic === "have" && to) have(p, t)
      else if (
        tactic === "obtain" &&
        to &&
        t.step.text.includes("exists_norm_eq_iInf_of_complete_convex")
      ) {
        const facts = changes(t.before, to)
        if (facts.length !== 3) p.missing(t)
        else {
          p.say`The cone is nonempty, closed and convex. By the nearest point theorem, there exists ${math(facts[1][1])} such that`
          p.display(math(facts[2][1]))
        }
      } else if (
        tactic === "obtain" &&
        to &&
        t.step.text.includes("coneProjection_eq_iff_inner_le_zero")
      ) {
        const facts = changes(t.before, to)
        if (facts.length !== 2) p.missing(t)
        else {
          p.say`By the variational characterization of the projection, ${math(facts[0][1])} and`
          p.display(math(facts[1][1]))
        }
      } else if (tactic === "specialize" && to && changes(t.before, to).length === 1) {
        p.say`Substitution gives ${math(changes(t.before, to)[0][1])}.`
      } else if (
        tactic === "refine" &&
        t.before.target.startsWith("∃!") &&
        to?.target.startsWith("∀") &&
        /^refine ⟨.+, \?_⟩$/.test(t.step.text)
      ) {
        p.say`It remains to prove uniqueness.`
      } else if (
        tactic === "refine" &&
        t.step.text.includes("and_congr_right") &&
        to &&
        changes(t.before, to).length === 1
      ) {
        p.say`Both sides require ${math(changes(t.before, to)[0][1])}. Assume this condition and consider the remaining claims.`
      } else if (tactic === "rw" || tactic === "rwa") {
        if (productEstimate(p, t, next) || dualBySymmetry(p, t, next)) i++
        else rewrite(p, t)
      } else if (
        tactic === "apply" &&
        to &&
        t.step.text.includes("le_of_mul_le_mul_left") &&
        next?.step.text.startsWith("simpa ") &&
        !next.after.length &&
        to.target === next.before.target
      ) {
        const positive = t.terms.find((s) => s.startsWith("0 < "))
        if (!positive) {
          p.missing(t)
          continue
        }
        p.say`Rearranging gives ${math(to.target)}. Since ${math(positive)}, we can cancel the positive factor to obtain ${math(t.before.target)}.`
        i++
      } else if (
        tactic === "apply" &&
        to &&
        t.before.facts.has(t.step.text.slice(6)) &&
        t.after.length === 1
      ) {
        p.say`By ${math(t.before.facts.get(t.step.text.slice(6))!)}, it suffices to prove ${math(to.target)}.`
      } else if (/^apply le_antisymm\b/.test(t.step.text) && t.after.length === 2) {
        p.say`We prove the two inequalities separately.`
      } else if (/^apply (?:WithLp\.ofLp_injective|Prod\.ext)\b/.test(t.step.text)) {
        p.say`It suffices to compare the coordinates.`
      } else if (/^apply LipschitzWith\.of_dist_le_mul\b/.test(t.step.text)) {
        p.say`It suffices to prove the corresponding distance inequality.`
      } else if (/^apply (?:ProperCone|Set)\.ext\b/.test(t.step.text)) {
        p.say`It suffices to show that the two sets have the same elements.`
      } else if (
        !to ||
        (t.after.length === 1 &&
          to.target !== t.before.target &&
          ["exact", "rfl", "assumption"].includes(tactic))
      ) {
        finish(p, t)
      } else if (
        /^(?:simp|simp_rw|dsimp|change|unfold|norm_num|ring_nf)$/.test(tactic) &&
        to.target !== t.before.target
      ) {
        if (to.target.length > 55 || to.target.includes("↔")) {
          p.say`After simplification, it suffices to prove`
          p.display(math(to.target))
        } else p.say`After simplification, it suffices to prove ${math(to.target)}.`
      } else p.missing(t)
    } catch {
      p.missing(t)
    }
  }
  for (const { split } of branches.values()) p.missing(split)
  const first = trace[0]
  const last = trace.at(-1)
  if (last?.after.length) p.missing(last)
  if (
    first &&
    /\bmem_secondOrderCone\b/.test(first.step.text) &&
    trace.some((t) => t.before.branch === "mpr" && t.step.text.startsWith("by_cases ")) &&
    !p.blocks.some((b) => "missing" in b)
  ) {
    const start = relation(first.before.target)
    if (start?.op === "\\iff") {
      p.current = undefined
      p.say`In both cases, ${start.left}. This proves the converse.`
    }
  }
  return p.blocks
}

import { algebraArgument } from "./algebra.ts"
import { antichainArgument, standardAntichain } from "./antichain.ts"
import { atomArgument, standardAtom } from "./atoms.ts"
import { boundArgument } from "./bounds.ts"
import { convexMinimum } from "./convexity.ts"
import { matchesProof } from "./evidence.ts"
import { imageArgument } from "./image.ts"
import { finiteInduction } from "./induction.ts"
import {
  antisymmetry,
  type Comparison,
  comparison,
  constant,
  type Inference,
  reasoning,
  same,
  unvisited,
} from "./inference.ts"
import { infimumProof } from "./infimum.ts"
import { customOperator, formula, relation, render } from "./math.ts"
import { competingPoints, minimumArgument, squareMinimum, sublevelWitness } from "./minima.ts"
import { newtonArgument } from "./newton.ts"
import { orderCases } from "./order.ts"
import rules from "./paper.json" with { type: "json" }
import { powerArgument } from "./powers.ts"
import { simplification } from "./simplification.ts"
import type { Declaration } from "./source.ts"
import { substitution } from "./substitution.ts"
import { supportArgument } from "./support.ts"
import type { Goal, Trace } from "./trace.ts"

type Run = string | { math: string }
export type Block =
  { paragraph: Run[] } | { display: string } | { missing: number; character: number }
const raw = String.raw

function lookup(table: Record<string, string>, key: string) {
  return Object.hasOwn(table, key) ? table[key] : undefined
}

// Keep prose separate from KaTeX input. All interpolations here are math.
class Passage {
  blocks: Block[] = []
  current?: Run[]

  template(text: string, target: string) {
    const parts = text.split("{target}")
    if (parts.length === 1) this.say(parts)
    else this.say(parts, target)
  }
  say(strings: readonly string[], ...math: string[]) {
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
    const last = this.blocks.at(-1)
    if (
      last &&
      "missing" in last &&
      last.missing === t.step.start.line + 1 &&
      last.character === t.step.start.character
    )
      return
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

function show(r: Comparison) {
  return render([...r.left, r.op, ...r.right])
}

function calculation(proof: Inference) {
  return aligned(
    render(proof.conclusion.left),
    proof.premises.map((b) => render([b.op, ...b.right])),
  )
}

function chain(t: Trace) {
  const proof = reasoning(t)
  if (proof?.rule === "transitivity")
    return {
      bound: /\bneg_le_of_abs_le\b/.test(t.step.text),
      display: calculation(proof),
    }
}

function swapped(t: Trace, head: string) {
  const eq = comparison(t.before.target)
  if (!eq || eq.op !== "=" || eq.left.length !== 3 || eq.right.length !== 3) return false
  const op = head.endsWith("add_comm") ? "+" : "*"
  const [x, sign, y] = eq.left
  return sign === op && same(eq.right, [y, op, x])
}

function orderBound(p: Passage, t: Trace, head: string, target: string) {
  if (!constant(t, head)) return false
  const [a, b, ...rest] = t.before.target.split(" → ")
  if (head === "sup_le_sup" && rest.length === 1) {
    const x = comparison(a)
    const y = comparison(b)
    const end = comparison(rest[0])
    if (
      x?.op !== "≤" ||
      y?.op !== "≤" ||
      end?.op !== "≤" ||
      !same(end.left, ["max", ...x.left, ...y.left]) ||
      !same(end.right, ["max", ...x.right, ...y.right])
    )
      return false
    p.say`If ${show(x)} and ${show(y)}, then ${render(x.left)} and ${render(y.left)} are both bounded above by ${render(end.right)}. Their maximum therefore satisfies ${show(end)}.`
    return true
  }
  if ((head === "le_sup_of_le_left" || head === "le_sup_of_le_right") && b && !rest.length) {
    const bound = comparison(a)
    const goal = comparison(b)
    const index = head.endsWith("_left") ? 1 : 2
    if (
      bound?.op !== "≤" ||
      goal?.op !== "≤" ||
      !same(bound.left, goal.left) ||
      goal.right[0] !== "max" ||
      goal.right.length !== 3 ||
      !same(bound.right, [goal.right[index]])
    )
      return false
    p.say`Suppose that ${show(bound)}. Since the maximum is at least ${render(bound.right)}, transitivity gives`
    p.display(
      aligned(render(bound.left), ["\\le " + render(bound.right), "\\le " + render(goal.right)]),
    )
    return true
  }
  const end = comparison(t.before.target)
  if (!end) return false
  if (head === "iInf₂_le" && end.op === "≤") {
    const [, x, h] = t.step.text.trim().split(/\s+/).slice(1)
    const premise = t.before.facts.get(h)
    const [value, f, s] = end.left
    if (
      typeof value !== "string" ||
      typeof f !== "string" ||
      typeof s !== "string" ||
      end.left.length !== 3 ||
      !x ||
      premise !== x + " ∈ " + s ||
      !same(end.right, ["↑", { open: "(", args: [f, x] }])
    )
      return false
    p.say`Since ${math(premise)}, the value at ${math(x)} is among the values over which the infimum is taken. Hence`
    p.display(
      math(value) + "(" + math(f) + ", " + math(s) + ") \\le " + math(f) + "(" + math(x) + ").",
    )
    return true
  }
  if (
    (head === "sup_inf_left" || head === "sup_inf_right") &&
    end.op === "=" &&
    end.left[0] === "max" &&
    end.right[0] === "min" &&
    [...t.before.facts.values()].some((x) => x.startsWith("LinearOrder "))
  ) {
    const inner = end.left[head.endsWith("_left") ? 2 : 1]
    if (
      typeof inner !== "object" ||
      inner.open !== "(" ||
      inner.args[0] !== "min" ||
      inner.args.length !== 3
    )
      return false
    const [, x, y] = inner.args
    const fixed = end.left[head.endsWith("_left") ? 1 : 2]
    if (end.left.length !== 3) return false
    const maxima = [x, y].map((arg) => ({
      open: "(",
      args: head.endsWith("_left") ? ["max", fixed, arg] : ["max", arg, fixed],
    }))
    if (!same(end.right, ["min", ...maxima])) return false
    p.say`Either ${render([x, "≤", y])} or ${render([y, "≤", x])}.`
    p.template(rules.order.distribute, target)
    return true
  }
  if (
    (head === "sup_le_sup_left" || head === "sup_le_sup_right") &&
    end.op === "≤" &&
    end.left[0] === "max" &&
    end.right[0] === "max"
  ) {
    const index = head.endsWith("_left") ? 2 : 1
    const premise = t.before.facts.get(t.step.text.split(/\s+/)[2])
    const bound = premise && comparison(premise)
    if (
      !bound ||
      bound.op !== "≤" ||
      end.left.length !== 3 ||
      end.right.length !== 3 ||
      !same([end.left[index]], bound.left) ||
      !same([end.right[index]], bound.right) ||
      !same([end.left[3 - index]], [end.right[3 - index]])
    )
      return false
    p.say`Taking the maximum with ${render([end.left[3 - index]])} preserves ${show(bound)}, so ${target}.`
    return true
  }
  return false
}

function oppositeBounds(p: Passage, proof: Inference, d?: Declaration) {
  const pair = d && competingPoints(d, proof)
  const [a, b] = proof.premises
  if (pair) {
    const { f, x, y, s } = pair
    const value = (x: string) => math(f) + "(" + math(x) + ")"
    p.say`Since ${math(x)} minimizes ${math(f)} over ${math(s)} and ${math(y + " ∈ " + s)},`
    p.display(value(x) + " \\le " + value(y) + ".")
    p.say`Similarly, ${math(y)} is a minimizer and ${math(x + " ∈ " + s)}, so`
    p.display(value(y) + " \\le " + value(x) + ".")
    p.template(rules.order.antisymmetry, value(x) + " = " + value(y))
  } else {
    p.say`We have ${show(a)} and ${show(b)}.`
    p.template(rules.order.antisymmetry, show(proof.conclusion))
  }
}

function dataType(t: Trace, type: string) {
  const local = t.before.facts.get(type)
  if (local) return /^Type(?:\s|$)/.test(local)
  return /^(?:ℝ|ℕ|ℤ|ℚ|ℂ|Nat|Int|Real|Rat|Bool)$/.test(type)
}

function reverseOrderFact(p: Passage, t: Trace, d: Declaration) {
  if (!matchesProof(d, [t]) || d.conclusion !== t.before.target || t.terms.length !== 1)
    return false
  const { facts, target } = t.before
  const names = t.provenance?.references?.map((r) => r.name).join(" ")
  const atom = d.body.match(/^\((\S+)\.ne_iff_eq_bot (\S+)\)\.not_right\.symm$/)
  const endpoints = target.match(/^(\S+) ≠ ⊥ ↔ \1 = (\S+)$/)
  if (atom && endpoints && names === "IsAtom.ne_iff_eq_bot Iff.not_right Iff.symm") {
    const [, b, a] = endpoints
    if (
      !standardAtom(d, facts) ||
      facts.get(atom[1]) !== `IsAtom ${a}` ||
      facts.get(atom[2]) !== `${b} ≤ ${a}` ||
      t.terms[0] !== `${b} ≠ ${a} ↔ ${b} = ⊥`
    )
      return false
    p.say`Since ${math(`${b} ≤ ${a}`)} and ${math(a)} is an atom, ${math(b)} is either the least element or ${math(a)} itself. These alternatives are mutually exclusive because an atom is not the least element.`
    return true
  }
  const pair = d.body.match(/^\((\S+)\.eq (\S+) (\S+) (\S+)\)\.symm$/)
  const eq = target.match(/^(\S+) = (\S+)$/)
  if (pair && eq && names === "IsAntichain.eq Eq.symm") {
    const [, a, b] = eq
    const property = facts.get(pair[1])?.match(/^IsAntichain (\S+) (\S+)$/)
    if (!property || !standardAntichain(d, facts)) return false
    const [, r, s] = property
    if (
      facts.get(pair[2]) !== `${b} ∈ ${s}` ||
      facts.get(pair[3]) !== `${a} ∈ ${s}` ||
      facts.get(pair[4]) !== `${r} ${b} ${a}` ||
      t.terms[0] !== `${b} = ${a}`
    )
      return false
    p.say`The points ${math(a)} and ${math(b)} both belong to the antichain ${math(s)}. If they were distinct, ${math(r)} could not relate ${math(b)} to ${math(a)}, contrary to the hypothesis. Hence ${math(target)}.`
    return true
  }
  return false
}

function exact(p: Passage, t: Trace, d?: Declaration) {
  const body = t.step.text
    .slice(6)
    .trim()
    .replace(/^\(([\p{L}\d_']+)\)\./u, "$1.")
  const [head, arg] = body.split(/\s+/)
  const premise = t.before.facts.get(head)
  const argument = t.before.facts.get(arg)
  const factor = t.terms.find((s) => s.startsWith("0 < "))
  const target = math(t.before.target)
  const anti = antisymmetry(t)
  const deduction = chain(t)
  const template = lookup(rules.exact, head.replace(/^(?:Nat|Int|Real)\./, ""))
  if (anti) {
    oppositeBounds(p, anti, d)
  } else if (deduction) {
    if (/\babs_real_inner_le_norm\b/.test(body) && /\bmul_le_mul\b/.test(body)) {
      p.say`By the Cauchy–Schwarz inequality and the bounds on the two nonnegative norms, we have`
    } else p.say`Combining the two relations gives`
    p.display(deduction.display)
    if (deduction.bound) p.say`It follows that ${target}.`
  } else if (t.before.facts.has(body)) p.say`The hypotheses give ${target}.`
  else if (/^(?:Iff\.)?rfl$/.test(body)) p.template(rules.finish.rfl, target)
  else if (premise && argument && body === `${head} ${arg}` && relation(premise)?.op === "\\to") {
    const [domain, claim, ...rest] = premise.split(" → ")
    if (domain !== argument || claim !== t.before.target || rest.length) return p.missing(t)
    if (dataType(t, argument))
      p.say`Applying the hypothesis to ${math(arg + " ∈ " + argument)} gives ${target}.`
    else p.say`From ${math(premise)} and ${math(argument)}, we obtain ${target}.`
  } else if (
    body.endsWith(".symm") &&
    (t.before.facts.has(body.slice(0, -5)) || (body.startsWith("(") && t.terms.length))
  ) {
    if (d && reverseOrderFact(p, t, d)) return
    const local = body.slice(0, -5).replace(/^\(([^()\s]+)\)$/, "$1")
    const original = t.before.facts.get(local)
    const eq = original && comparison(original)
    const goal = comparison(t.before.target)
    if (
      !eq ||
      !goal ||
      !["=", "↔"].includes(eq.op) ||
      eq.op !== goal.op ||
      !same(eq.left, goal.right) ||
      !same(eq.right, goal.left)
    )
      return p.missing(t)
    p.say`We obtain the result by reversing the two sides of ${math(original)}.`
  } else if (premise) {
    // Lean may print a function with a propositional codomain as a universal quantifier.
    const forall = premise.match(/^∀ \(\S+ : (.+)\), (.+)$/)
    if (
      !arg ||
      !argument ||
      body !== `${head} ${arg}` ||
      !forall ||
      !dataType(t, argument) ||
      forall[1] !== argument ||
      forall[2] !== t.before.target
    )
      return p.missing(t)
    p.say`Applying the hypothesis to ${math(arg + " ∈ " + argument)} gives ${target}.`
  } else if (template !== undefined && constant(t, head) && swapped(t, head)) {
    p.template(template, target)
  } else if (orderBound(p, t, head, target)) {
    return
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
  // The projection or reindexing itself needs justification; a list of
  // intermediate equalities alone does not explain why it applies.
  if (/\)\.(?:unique|gap_eq)\b|\biInf_image\b/.test(t.step.text)) return p.missing(t)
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
    steps.every((s) => s && s.op === start.op && same(s.rightTerms, start.rightTerms))
  ) {
    const terms = [start.leftTerms, ...steps.flatMap((s) => (s ? [s.leftTerms] : []))].filter(
      (x, i, all) => !i || !same(all[i - 1], x),
    )
    if (terms.length === 1) return p.missing(t)
    if (!to && !same(terms[terms.length - 1], start.rightTerms)) terms.push(start.rightTerms)
    const sides = terms.map(render)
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
    } else if (!to && (terms.length < 3 || !same(steps.at(-1)!.leftTerms, start.rightTerms)))
      return p.missing(t)
    else p.say`Successive substitutions give`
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
    steps.length > 1 &&
    steps.every((s) => s && s.op === start.op)
  ) {
    // Rewrites can affect both sides. Read the right-hand changes in reverse.
    const sides = [
      start.leftTerms,
      ...steps.flatMap((s) => (s ? [s.leftTerms] : [])),
      ...steps.flatMap((s) => (s ? [s.rightTerms] : [])).reverse(),
      start.rightTerms,
    ]
      .filter((x, i, all) => !i || !same(all[i - 1], x))
      .map(render)
    if (sides.length < 3) return p.missing(t)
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
  } else {
    const last = steps.at(-1)
    if (
      start &&
      !["=", "\\iff"].includes(start.op) &&
      last &&
      same(last.leftTerms, last.rightTerms)
    )
      p.say`After substitution, both sides equal ${last.left}.`
    else p.missing(t)
  }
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
  const slope = fact.match(/^(\S+) \((\S+) - (\S+)\) ≤ slope \((\S+) ∘ ⇑\(lineMap \3 \2\)\) 0 1$/)
  if (
    slope &&
    t.terms.some(
      (x) =>
        x.startsWith("ConvexOn ℝ ") &&
        x.endsWith(`(${slope[4]} ∘ ⇑(lineMap ${slope[3]} ${slope[2]}))`),
    ) &&
    t.terms.includes(
      `HasDerivAt (${slope[4]} ∘ ⇑(lineMap ${slope[3]} ${slope[2]})) (${slope[1]} (${slope[2]} - ${slope[3]})) 0`,
    )
  ) {
    const [, derivative, y, x, f] = slope
    p.say`Restrict ${math(f)} to the segment from ${math(x)} to ${math(y)}. By convexity its derivative at the left endpoint cannot exceed the slope of the chord. By the chain rule this gives`
    p.display(
      raw`${math(derivative)}(${math(y)} - ${math(x)}) \le ${math(f)}(${math(y)}) - ${math(f)}(${math(x)}).`,
    )
    return
  }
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

function finish(p: Passage, t: Trace, d?: Declaration) {
  const target = math(t.before.target)
  const tactic = t.step.text.split(/\s+/)[0]
  const template = lookup(rules.finish, tactic)
  if (tactic === "exact") exact(p, t, d)
  else if (template !== undefined) p.template(template, target)
  else if (t.provenance?.usingHover) {
    const explanation = simplification(t)
    if (!explanation) p.missing(t)
    else {
      p.current = undefined
      p.blocks.push(...explanation)
    }
  } else if (/^(?:d?simp|simpa)$/.test(tactic)) {
    if (t.step.text.includes(".neg_pow")) return p.missing(t)
    const zero = [...t.before.facts.values()].find(
      (f) => f.endsWith(" = 0") && t.before.target.startsWith(`‖${f.slice(0, -4)}‖ ≤ `),
    )
    if (zero) p.say`Here ${math(`‖${zero.slice(0, -4)}‖ = 0`)}, so ${target}.`
    else if (t.terms[0]?.includes(" ≤ slope ") && t.step.text.includes("slope_def_field"))
      p.say`Rearranging gives ${target}.`
    else if (t.terms.length && t.terms[0] !== t.before.target)
      p.say`Simplifying ${math(t.terms[0])} gives ${target}.`
    else p.missing(t)
  } else p.missing(t)
}

export function compose(trace: Trace[], d?: Declaration): Block[] {
  const p = new Passage()
  try {
    if (d) {
      if (customOperator(d) && trace.length) {
        p.missing(trace[0])
        return p.blocks
      }
      const powers = powerArgument(trace, d)
      if (powers) return powers
      if (matchesProof(d, trace)) {
        const argument =
          algebraArgument(trace, d) ??
          imageArgument(trace, d) ??
          newtonArgument(trace, d) ??
          convexMinimum(trace, d) ??
          supportArgument(trace, d) ??
          minimumArgument(trace, d)
        if (argument) return argument
        if (trace.length === 1) {
          const [t] = trace
          const proof =
            substitution(t, d) ??
            boundArgument(t, d) ??
            atomArgument(t, d) ??
            antichainArgument(t, d)
          if (proof) return proof
        }
      }
    }
    const cases = d && (orderCases(trace, d) ?? finiteInduction(trace, d))
    if (cases) return cases
    const infimum = d && infimumProof(d, trace)
    if (infimum?.kind === "empty") {
      p.say`There are no values of ${math(infimum.f)} to bound on the empty set. Every extended real number is therefore a lower bound. The greatest of these bounds is ${"+\\infty"}, so this is the infimum.`
      return p.blocks
    }
    if (infimum) {
      const { f, s, x, value } = infimum
      const bound = `${math(value)}(${math(f)}, ${math(s)})`
      const fx = `${math(f)}(${math(x)})`
      if (infimum.kind === "lower") {
        const a = math(infimum.a)
        p.say`Suppose ${a + " \\le " + bound}. For every ${math(`${x} ∈ ${s}`)}, the infimum is at most ${fx}. Thus`
        p.display(`${a} \\le ${bound} \\le ${fx}.`)
        p.say`Conversely, if ${a + " \\le " + fx} for every ${math(`${x} ∈ ${s}`)}, then ${a} is a lower bound. The infimum is the greatest lower bound in the extended real line, so ${a + " \\le " + bound}.`
      } else {
        const y = ["y", "z", "w", "u", "v"].find((name) => ![x, s, f, value].includes(name))!
        const fy = `${math(f)}(${math(y)})`
        const feasible = math(`${x} ∈ ${s}`)
        const other = math(`${y} ∈ ${s}`)
        p.say`A minimizer must be feasible. Suppose ${feasible} and ${math(x)} minimizes ${math(f)}. Then ${fx + " \\le " + fy} for every ${other}. The inclusion of the reals into the extended reals preserves order, so ${fx} is a lower bound. Feasibility gives the reverse inequality:`
        p.display(`${fx} \\le ${bound} \\le ${fx}.`)
        p.say`Conversely, suppose ${feasible} and ${bound + " = " + fx}. For each ${other}, the infimum is at most ${fy}. Thus ${fx + " \\le " + fy} in the extended reals and hence in the reals. This is precisely minimality on ${math(s)}.`
      }
      return p.blocks
    }
    const square = d && squareMinimum(d, trace)
    if (square) {
      const y = math(square.y)
      const f = math(square.f)
      p.say`For every ${math(square.y + " ∈ ℝ")}, the square ${y + "^{2}"} is nonnegative. Thus`
      p.display(raw`${f}(0) = 0 \le ${y}^{2} = ${f}(${y}).`)
      p.say`Hence zero is a global minimizer of ${f}.`
      return p.blocks
    }
    const witness = sublevelWitness(trace)
    if (witness) {
      const f = math(witness.f)
      const s = math(witness.s)
      const c = math(witness.c)
      const x = math(witness.x)
      const y = math(witness.y)
      const fx = f + "(" + x + ")"
      const fy = f + "(" + y + ")"
      p.say`The sublevel set at height ${c} in ${s} is nonempty and compact. Since ${f} is lower semicontinuous there, it attains its minimum on this set at some ${x}. In particular, ${math(witness.x + " ∈ " + witness.s)} and ${fx + " \\le " + c}.`
      p.current = undefined
      p.say`Take any ${math(witness.y + " ∈ " + witness.s)}. If ${fy + " \\le " + c}, then ${y} lies in the same sublevel set, so minimality gives ${fx + " \\le " + fy}. If instead ${c + " \\le " + fy}, then`
      p.display(fx + " \\le " + c + " \\le " + fy + ".")
      p.say`In either case ${fx + " \\le " + fy}, so ${x} minimizes ${f} over ${s}.`
      return p.blocks
    }
  } catch {
    // A formula outside the supported fragment is handled step by step below.
  }
  const branches = new Map<string, { condition: string; split: Trace }>()
  for (let i = 0; i < trace.length; i++) {
    const t = trace[i]
    const next = trace[i + 1]
    const tactic = t.step.text.split(/\s+/)[0]
    const to = t.after[0]
    try {
      const anti = tactic === "apply" && antisymmetry(t)
      const branch = branches.get(t.before.branch)
      if (branch) {
        branches.delete(t.before.branch)
        p.current = undefined
        p.say`Suppose ${math(branch.condition)}.`
      }
      if (t.step.text.includes("<;>")) p.missing(t)
      else if (tactic === "calc") {
        const proof = reasoning(t)
        if (!proof) p.missing(t)
        else {
          p.say`We have`
          p.display(calculation(proof))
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
      } else if (tactic === "obtain" && to) {
        const fact = t.step.text.split(/:=\s*/)[1]
        const source = t.before.facts.get(fact)
        const member = changes(t.before, to).find(([, type]) => type.includes(" ∈ "))
        if (member && source === member[1].split(" ∈ ")[1] + ".Nonempty") {
          p.say`By nonemptiness, choose ${math(member[1])}.`
        } else p.missing(t)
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
      } else if (tactic === "refine" && to && /\.trans_eq\s+\?_$/s.test(t.step.text)) {
        const proof = reasoning(t)
        if (proof?.rule !== "substitution") p.missing(t)
        else {
          const [bound] = proof.premises
          if (t.terms[0].includes("gradient ") && t.terms[0].includes(" ^ 2"))
            p.say`The quadratic descent bound at the proposed point gives`
          else p.say`We start with the bound`
          p.display(show(bound))
          p.say`It remains to simplify the right-hand side.`
        }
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
      } else if (anti) {
        const proof = anti
        if (t.after.length === 2)
          p.say`By antisymmetry it suffices to show ${show(proof.premises[0])} and ${show(proof.premises[1])}.`
        else if (!to) oppositeBounds(p, proof, d)
        else p.missing(t)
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
        finish(p, t, d)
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
  const pending = unvisited(trace)
  if (pending) p.missing(pending)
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

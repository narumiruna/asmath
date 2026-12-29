import { firstApplication, samePosition, symbol } from "./evidence.ts"
import { comparison, same } from "./inference.ts"
import { type Part, parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import type { Declaration } from "./source.ts"
import type { Trace } from "./trace.ts"

// Lean can print a coercion to a function as (P i) u where the source says
// P i u. Only remove parentheses around a left-associated name application.
function applications(xs: Part[]): Part[] {
  const out: Part[] = []
  for (const [i, x] of xs.entries()) {
    if (typeof x === "string") {
      out.push(x)
      continue
    }
    const args = applications(x.args)
    if (
      x.open === "(" &&
      (!i || ["+", "=>", "↦"].includes(String(xs[i - 1]))) &&
      args.length > 1 &&
      [...args, xs[i + 1]].every(
        (a) => typeof a === "string" && /^[\p{L}_][\p{L}\p{N}_']*$/u.test(a),
      )
    )
      out.push(...args)
    else out.push({ open: x.open, args })
  }
  return out
}

function input(xs: Part[], value: Part[]) {
  // An image has an unparenthesized right operand. Otherwise insist on
  // application to a single final argument, not replacement under a binder.
  if (xs[1] === "'" && xs[2] === "'" && same(xs.slice(3), value)) return xs.slice(0, 3)
  if (same(xs.slice(-1), value)) return xs.slice(0, -1)
}

export function substitution(t: Trace, d: Declaration): Block[] | undefined {
  const app = firstApplication(t)
  if (
    !app ||
    t.provenance?.kind !== "tactic" ||
    t.provenance.target !== "goal" ||
    t.after.length ||
    t.rewrites.length !== 1
  )
    return
  const match = t.step.text.match(/^rw\s*\[\s*(←\s*)?([^\]]+?)\s*\]$/)
  if (!match || match[2] !== app.text) return
  const [head, ...args] = app.text.split(/\s+/)
  const { facts } = t.before
  const ref = t.provenance.references?.find((r) => samePosition(r.start, app.start))
  if (facts.has(head)) {
    if (args.length || facts.get(head) !== app.type) return
  } else if (!ref || ref.text !== head || args.some((x) => !facts.has(x))) return
  const fact = comparison(app.type)
  const goal = comparison(t.before.target)
  const end = comparison(t.rewrites[0])
  if (!fact || !goal || !end || fact.op !== "=" || goal.op !== "=" || end.op !== "=") return
  if (!same(applications(parts(t.before.target)), applications(parts(d.conclusion ?? "")))) return
  if (!same(end.left, goal.right) || !same(end.right, goal.right) || same(goal.left, goal.right))
    return
  const [a, b] = match[1] ? [fact.right, fact.left] : [fact.left, fact.right]
  const fn = input(goal.left, a)
  const other = input(goal.right, b)
  if (!fn?.length || !other || !same(fn, other)) return
  const image = fn[1] === "'" && fn[2] === "'"
  if (
    !(image ? fn.slice(0, 1) : fn).every(
      (x) => typeof x === "string" && /^[\p{L}_][\p{L}\p{N}_'.]*$/u.test(x),
    )
  )
    return
  const conditions = args.flatMap((name) => {
    const type = facts.get(name)!
    return /^(?:∀ .*?, )?0 ≤ /.test(type) ? [{ math: render(parts(type)) }] : []
  })
  const blocks: Block[] = [
    {
      paragraph:
        conditions.length === 1
          ? ["Under the hypothesis ", conditions[0], ", the preceding equality applies:"]
          : [
              facts.has(head)
                ? "By hypothesis,"
                : "Apply the established equality with the given parameters:",
            ],
    },
    { display: `${render(a)} = ${render(b)}.` },
  ]
  const [operator, f] = fn.map(String)
  if (image) {
    blocks.push({
      paragraph: [
        "Taking the image under ",
        { math: render([operator]) },
        " on both sides gives exactly the same set of values.",
      ],
    })
  } else if (fn.length === 2 && symbol(t, operator, "Optimlib.optimalValue")) {
    blocks.push({
      paragraph: [
        "The two feasible sets therefore give the same values of ",
        { math: render([f]) },
        ". Their infima agree, whether or not they are attained.",
      ],
    })
  } else if (fn.length === 2 && symbol(t, operator, "Optimlib.minimizers")) {
    blocks.push({
      paragraph: [
        "Both feasibility and the comparison of ",
        { math: render([f]) },
        " with its value at every feasible point are unchanged. Thus the same points minimize it in either set.",
      ],
    })
  } else {
    blocks.push({
      paragraph: ["Applying ", { math: render(fn) }, " to equal arguments gives equal results."],
    })
  }
  return blocks
}

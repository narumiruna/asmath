import { firstApplication, samePosition, symbol } from "./evidence.ts"
import { comparison, same } from "./inference.ts"
import { type Part, parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { ambiguousName, type Declaration, resolveName } from "./source.ts"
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
  if (xs[1] === "''") return same(xs.slice(2), value) ? xs.slice(0, 2) : undefined
  if (same(xs.slice(-1), value)) return xs.slice(0, -1)
}

// The two sides of a checked equality have the same type. At least one
// must be identifiable as a set in the domain of the function.
function setsInDomain(t: Trace, d: Declaration, domain: string, sets: Part[][]) {
  if (t.before.facts.has("Set") || resolveName(d, "Set") || ambiguousName(d, "Set")) return false
  return sets.some(([head, ...args]) => {
    if (typeof head !== "string") return false
    const type = `Set ${domain}`
    if (t.before.facts.has(head)) return !args.length && t.before.facts.get(head) === type
    const set = resolveName(d, head)
    return (
      set?.kind === "def" &&
      set.conclusion === type &&
      symbol(t, head, [set.namespace, set.name].filter(Boolean).join("."))
    )
  })
}

// An unsaved file can define its own Optimlib.optimalValue or minimizers.
function optimization(t: Trace, d: Declaration, fn: Part[], sets: Part[][]) {
  if (fn.length !== 2) return
  const [op, f] = fn.map(String)
  const domain = t.before.facts.get(f)?.match(/^(\S+) → ℝ$/)?.[1]
  if (!domain || t.provenance?.symbols?.filter((r) => r.text === op).length !== 2) return
  const name = ["Optimlib.optimalValue", "Optimlib.minimizers"].find((n) => symbol(t, op, n))
  if (!name || [op, `_root_.${name}`].some((n) => resolveName(d, n) || ambiguousName(d, n))) return
  return setsInDomain(t, d, domain, sets) ? name : undefined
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
  const image = fn[1] === "''"
  if (
    !(image ? fn.slice(0, 1) : fn).every(
      (x, i) =>
        typeof x === "string" &&
        (/^[\p{L}_][\p{L}\p{N}_'.]*$/u.test(x) || (i > 0 && /^'.+'$/u.test(x))),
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
  const operation = optimization(t, d, fn, [a, b])
  if (image) {
    const domain = facts.get(operator)?.match(/^(\S+) → /)?.[1]
    if (!domain || !setsInDomain(t, d, domain, [a, b])) return
    blocks.push({
      paragraph: [
        "Taking the image under ",
        { math: render([operator]) },
        " on both sides gives exactly the same set of values.",
      ],
    })
  } else if (operation === "Optimlib.optimalValue") {
    blocks.push({
      paragraph: [
        "The two feasible sets therefore give the same values of ",
        { math: render([f]) },
        ". Their infima agree, whether or not they are attained.",
      ],
    })
  } else if (operation === "Optimlib.minimizers") {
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

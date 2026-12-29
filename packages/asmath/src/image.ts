import { type Binding, declaration } from "./declarations.ts"
import { matchesProof, samePosition, symbol } from "./evidence.ts"
import { sameGoal } from "./inference.ts"
import { parts, render } from "./math.ts"
import type { Block } from "./paper.ts"
import { type Declaration, resolveName } from "./source.ts"
import type { Trace } from "./trace.ts"

const flat = (s = "") => s.replace(/\s+/g, " ").trim()
const name = (s: string) => /^[\p{L}][\p{L}\p{N}_']*$/u.test(s)

// Restrict the first equality to a preceding result in the same scope, with
// the same parameters. The instantiated type alone does not identify which
// hypotheses were supplied, or distinguish swapped arguments of the same type.
function projection(t: Trace, d: Declaration, inf: boolean) {
  const { facts } = t.before
  const app = t.provenance?.application
  const refs = t.provenance?.references
  if (!app || refs?.length !== (inf ? 3 : 2)) return
  const [head, ...args] = app.text.split(" ")
  const prior = resolveName(d, head)
  if (!prior || prior.context !== d.context || !["lemma", "theorem"].includes(prior.kind)) return
  const qualified = [prior.namespace, prior.name].filter(Boolean).join(".")
  const rules = inf
    ? [qualified, "Optimlib.optimalValue", "iInf_image"]
    : [qualified, "Set.image_image"]
  const items = [app.text, ...refs.slice(1).map((r) => r.text)]
  if (t.step.text !== `rw [${items.join(", ")}]` || refs[0].text !== head) return
  let offset = 4
  const at = (n: number) => ({ line: t.step.start.line, character: t.step.start.character + n })
  if (!samePosition(app.start, at(offset)) || !samePosition(app.end, at(offset + app.text.length)))
    return
  for (const [i, ref] of refs.entries()) {
    if (
      ref.name !== rules[i] ||
      (i > 0 && resolveName(d, ref.text)) ||
      !(ref.name === ref.text || ref.name.endsWith(`.${ref.text}`)) ||
      facts.has(ref.text.split(".")[0]) ||
      !samePosition(ref.start, at(offset)) ||
      !samePosition(ref.end, at(offset + ref.text.length))
    )
      return
    offset += items[i].length + 2
  }
  const eq = flat(app.type)
  const sets = eq.match(/^(.+) = Prod\.fst '' (.+)$/)
  if (!sets || flat(prior.conclusion) !== eq || facts.has("Prod") || resolveName(d, "Prod.fst"))
    return
  const [, domain, pairs] = sets
  let bindings: Binding[] | undefined
  try {
    bindings = declaration(prior)?.bindings
  } catch {
    return
  }
  if (!bindings || bindings.some((b) => b.name && !b.notation && !facts.has(b.name))) return
  const expected = bindings.flatMap((b) => (b.explicit ? [b.name] : []))
  if (expected.join(" ") !== args.join(" ")) return
  const h = args.at(-1)
  const condition =
    h && facts.get(h)?.match(/^∀ \((\S+) : (\S+)\) \((\S+) : (\S+)\), 0 ≤ \((\S+) \1\)\.ofLp \3$/)
  if (!condition) return
  const [, i, I, j, J, r] = condition
  const premise = `(${h} : ∀ ${i} ${j}, 0 ≤ ${r} ${i} ${j})`
  const vector = facts.get(r)?.split(" → ")[1]
  if (
    ![i, I, j, J, r].every(name) ||
    i === j ||
    facts.has(i) ||
    facts.has(j) ||
    !facts.get(I)?.startsWith("Type") ||
    !facts.get(J)?.startsWith("Type") ||
    !vector ||
    facts.get(r) !== `${I} → ${vector}` ||
    !d.context.some((s) => flat(s) === `local notation "${vector}" => EuclideanSpace ℝ ${J}`) ||
    flat(prior.signature) !== `${premise} : ${eq}`
  )
    return
  for (const set of [domain, pairs]) {
    const names: string[] = set.match(/[\p{L}][\p{L}\p{N}_']*/gu) ?? []
    if (!names.includes(r) || !/^[\p{L}\p{N}_' ()=>]+$/u.test(set)) return
    const binder = set.match(/\(fun (\S+) => /)?.[1]
    if (binder && facts.has(binder)) return
    for (const x of names) {
      if (bindings.some((b) => b.name === x) || x === binder || x === "fun") continue
      const def = resolveName(d, x)
      if (!def || !symbol(t, x, [def.namespace, def.name].filter(Boolean).join("."))) return
    }
  }
  return { domain, pairs, premise, i, I, r, vector, op: refs[1].text }
}

export function imageArgument(trace: Trace[], d: Declaration): Block[] | undefined {
  const [t, close] = trace
  if (
    !t?.provenance?.application?.type.includes("Prod.fst ''") ||
    trace.length > 2 ||
    !matchesProof(d, trace) ||
    trace.some(
      (s) =>
        s.before.branch ||
        s.provenance?.kind !== "tactic" ||
        s.provenance.target !== "goal" ||
        s.provenance.branches?.length,
    )
  )
    return
  const inf = !!close
  const info = projection(t, d, inf)
  if (!info) return
  const { domain, pairs, premise, i, I, r, op } = info
  const { facts } = t.before
  const target = flat(t.before.target)
  const f = target.split(" ")[inf ? 1 : 0]
  const p = target.match(/ = (?:\S+ )?\(fun (\S+) => /)?.[1]
  const fresh = (x?: string): x is string => !!x && name(x) && !facts.has(x)
  if (
    !fresh(p) ||
    !f ||
    !name(f) ||
    facts.get(f) !== `${info.vector} → ℝ` ||
    flat(d.signature) !== `${premise} (${f} : ${facts.get(f)}) : ${target}` ||
    flat(d.conclusion) !== target
  )
    return
  const apply = (fn: string, set: string) => (inf ? `${op} ${fn} (${set})` : `${fn} '' ${set}`)
  const composed = (x: string) => `(fun ${x} => ${f} ${x}.1)`
  const right = ` = ${apply(composed(p), pairs)}`
  const image = `Prod.fst '' ${pairs}`
  const [first, second, third] = t.rewrites.map(flat)
  if (
    target !== apply(f, domain) + right ||
    first !== apply(f, image) + right ||
    t.rewrites.length !== (inf ? 3 : 2)
  )
    return
  // Each new binder must occur in its own objective, not just in the domain.
  if (close) {
    const x = second.match(/^⨅ (\S+) ∈ /)?.[1]
    const y = third.match(/^⨅ (\S+) ∈ /)?.[1]
    if (
      !symbol(t, op, "Optimlib.optimalValue") ||
      t.provenance.symbols?.filter((ref) => ref.text === op).length !== 2 ||
      !fresh(x) ||
      !fresh(y) ||
      second !== `⨅ ${x} ∈ ${image}, ↑(${f} ${x})${right}` ||
      third !== `⨅ ${y} ∈ ${pairs}, ↑(${f} ${y}.1)${right}` ||
      close.step.text !== "rfl" ||
      t.after.length !== 1 ||
      !sameGoal({ ...t.before, target: t.rewrites[2] }, t.after[0]) ||
      !sameGoal(t.after[0], close.before)
    )
      return
  } else {
    const x = second.match(/^\(fun (\S+) => /)?.[1]
    if (!fresh(x) || second !== apply(composed(x), pairs) + right) return
  }
  const math = (s: string) => ({ math: render(parts(s)) })
  const blocks: Block[] = [
    {
      paragraph: [
        "For each ",
        math(`${i} ∈ ${I}`),
        ", every coordinate of ",
        math(`${r} ${i}`),
        " is nonnegative. Thus the projection identity applies: ",
        math(domain.replace("(fun ", "(")),
        " consists exactly of the first coordinates of pairs in ",
        math(pairs),
        ".",
      ],
    },
    {
      paragraph: [
        "Composing ",
        math(f),
        " with this projection gives ",
        math(`${p} => ${f} ${p}.1`),
        ". Each pair thus gives a value on the original domain. Conversely, every point of that domain lifts to such a pair, so the two images coincide.",
      ],
    },
  ]
  if (inf)
    blocks.push({
      paragraph: [
        "The two families therefore have the same lower bounds in the extended reals. Their infima agree, even if the domains are empty or no minimum is attained.",
      ],
    })
  return blocks
}

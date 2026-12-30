import {
  type Declaration,
  literal,
  mathOperators,
  nameKey,
  notationOperators,
  usedAliases,
} from "./source.ts"

const tex = String.raw
const symbols = new Map(
  Object.entries({
    ℝ: "\\mathbb{R}",
    "ℝ≥0": "\\mathbb{R}_{\\ge 0}",
    "ℝ≥0∞": "[0,+\\infty]",
    NNReal: "\\mathbb{R}_{\\ge 0}",
    ENNReal: "[0,+\\infty]",
    ℕ: "\\mathbb{N}",
    ℤ: "\\mathbb{Z}",
    ℚ: "\\mathbb{Q}",
    ℂ: "\\mathbb{C}",
    Real: "\\mathbb{R}",
    Nat: "\\mathbb{N}",
    Int: "\\mathbb{Z}",
    Rat: "\\mathbb{Q}",
    Complex: "\\mathbb{C}",
    "∀": "\\forall",
    forall: "\\forall",
    "∃": "\\exists",
    "∃!": "\\exists!",
    "¬": "\\neg",
    "∈": "\\in",
    "∉": "\\notin",
    "∧": "\\land",
    "∨": "\\lor",
    "↔": "\\iff",
    "<->": "\\iff",
    "→": "\\to",
    "→L[ℝ]": tex`\xrightarrow{\text{cont. linear}/\mathbb{R}}`,
    "→L[ℂ]": tex`\xrightarrow{\text{cont. linear}/\mathbb{C}}`,
    "->": "\\to",
    "⇒": "\\Rightarrow",
    "=>": "\\mapsto",
    "↦": "\\mapsto",
    "≤": "\\le",
    "<=": "\\le",
    "≥": "\\ge",
    ">=": "\\ge",
    "≠": "\\ne",
    "!=": "\\ne",
    "×": "\\times",
    "•": "\\cdot",
    "*": "\\cdot",
    "∩": "\\cap",
    "⋃": "\\bigcup",
    "⋂": "\\bigcap",
    "∪": "\\cup",
    "∅": "\\emptyset",
    "⊆": "\\subseteq",
    "⊂": "\\subset",
    "⊇": "\\supseteq",
    "∞": "\\infty",
    "∑": "\\sum",
    "∏": "\\prod",
    "⊤": "\\top",
    "⊥": "\\bot",
    "⊢": "\\vdash",
    "|": "\\mid",
    "‖": "\\Vert",
    "↑": "\\uparrow",
    "↓": "\\downarrow",
    "↓∩": "\\downarrow \\cap",
    "²": "^{2}",
    "³": "^{3}",
    "⁻¹": "^{-1}",
    "∫": "\\int",
    "∣": "\\mid",
    "∥": "\\parallel",
    "≃": "\\simeq",
    "≃o": tex`\simeq_{\mathrm{ord}}`,
    "⊕": "\\oplus",
    "∘": "\\circ",
    "⟶": "\\longrightarrow",
    "∇": "\\nabla",
    "Real.exp": "\\exp",
    "Real.log": "\\log",
    "Real.sin": "\\sin",
    "Real.cos": "\\cos",
    π: "\\pi",
    "⊔": "\\sqcup",
    "⊓": "\\sqcap",
    "\\": "\\setminus",
    "∂": "\\partial",
    "⋯": "\\cdots",
    𝓝: "\\mathcal{N}",
    𝓟: "\\mathcal{P}",
    "∝": "\\propto",
    "≈": "\\approx",
  }),
)

// Delimiters keep applications, binders and nested logical operators distinct.
type Group = { open: string; args: Part[] }
export type Part = string | Group
const pairs = new Map(
  Object.entries({
    "(": ")",
    "[": "]",
    "{": "}",
    "⟨": "⟩",
    "⟪": "⟫",
    "⦃": "⦄",
    "⌈": "⌉",
    "⌊": "⌋",
  }),
)
const delimiters = new Map(
  Object.entries({
    "(": ["(", ")"],
    "⦃": ["(", ")"],
    "[": ["[", "]"],
    "{": ["\\{", "\\}"],
    "⟨": ["\\langle", "\\rangle"],
    "⟪": ["\\langle", "\\rangle"],
    "⌈": ["\\lceil", "\\rceil"],
    "⌊": ["\\lfloor", "\\rfloor"],
  }),
)
// Keep literals and contiguous operators intact before discarding whitespace.
const termToken = new RegExp(
  [
    literal.source,
    /''|↓∩|→L\[[ℝℂ]\]|≃o(?![\p{L}\p{M}\d_'])|ℝ≥0∞?|[\p{L}_][\p{L}\p{M}\d_'.₀-₉]*|\d+(?:\.\d+)?|<->|->|<=|>=|!=|=>|:=|∃!|⁻¹|\S/u
      .source,
  ].join("|"),
  "gu",
)

export function parts(source: string) {
  const stack: Group[] = [{ open: "", args: [] }]
  const tokens = source.replace(/❰([\w.]+)❱/g, "$1").match(termToken) ?? []
  for (const token of tokens) {
    const top = stack.at(-1)!
    if (pairs.get(top.open) === token) stack.pop()
    else if (pairs.has(token)) {
      if (stack.length > 80) throw Error("Expression too deep")
      const group: Group = { open: token, args: [] }
      top.args.push(group)
      stack.push(group)
    } else top.args.push(token)
  }
  if (stack.length !== 1) throw Error("Incomplete expression")
  return stack[0].args
}

// Quoting an ordinary variable need not change its appearance. A spelling
// such as «forall», however, must not be rendered as a mathematical symbol.
export function displayName(spelling: string) {
  const key = nameKey(spelling)
  return symbols.has(key) ? spelling : key
}

function identifier(s: string): string {
  const symbol = symbols.get(s)
  if (symbol) return symbol
  if (/^(?:[a-zA-Zα-ωΑ-Ω]'*|\d+(?:\.\d+)?|[=+\-/,;:<>!]|:=)$/.test(s)) return s
  const coord = s.match(/^(.+?)(?:\.ofLp)?\.(fst|snd|1|2)$/)
  if (coord) return `{${identifier(coord[1])}}_{${["fst", "1"].includes(coord[2]) ? 1 : 2}}`
  const sub = s.match(/^([a-zA-Zα-ωΑ-Ω])(?:_(\d+|[a-z])|([₀-₉]+))$/)
  if (sub)
    return `${sub[1]}_{${sub[2] ?? sub[3].replace(/[₀-₉]/g, (c) => String(c.charCodeAt(0) - 8320))}}`
  const name = s.startsWith("«") && s.endsWith("»") ? s.slice(1, -1) : s
  const safe = name.replace(/[\\{}_%$#&~^]/g, (c) => (c === "\\" ? "\\textbackslash{}" : `\\${c}`))
  return `\\text{${safe}}`
}

export function hasSpecialSymbol(name: string) {
  return symbols.has(name)
}

// Reading slots are already delimited by Lean. Render only simple operands,
// without the spelling-based function rewrites in the general formula renderer.
export function readingOperand(xs: Part[]): string | undefined {
  const out: string[] = []
  let operand = true
  for (const x of xs) {
    if (typeof x !== "string") {
      if (x.open !== (operand ? "(" : "[")) return
      const inner = readingOperand(x.args)
      if (!inner) return
      const pair = delimiters.get(x.open)
      if (!pair) return
      out.push(tex`\left${pair[0]} ${inner} \right${pair[1]}`)
      operand = false
      continue
    }
    if (operand) {
      if (symbols.has(x) || !/^(?:\d+|[\p{L}_][\p{L}\p{M}\d_'₀-₉]*)$/u.test(x)) return
    } else if (!["+", "-", "*", "/", "∩", "∪"].includes(x)) return
    out.push(identifier(x))
    operand = !operand
  }
  if (!operand) return out.join(" ")
}

function arg(p: Part, ungroup = false): string {
  if (typeof p === "string") return identifier(p)
  if (ungroup && p.open === "(") {
    const colon = p.args.indexOf(":")
    return render(colon < 0 ? p.args : p.args.slice(0, colon))
  }
  const [left, right] = delimiters.get(p.open)!
  return tex`\left${left} ${render(p.args)} \right${right}`
}

const boundary = new Set("= ≠ ∈ ∉ ⊆ ⊂ ⊇ ∩ ∪ \\ + - ∧ ∨ → ↔ => ↦ , := |".split(" "))

function operand(x: Part) {
  if (typeof x === "object") return x.open === "("
  return (
    /^[\p{L}_][\p{L}\p{M}\d_'.₀-₉]*$/u.test(x) && !/^(if|then|else|fun|match|with|let|by)$/.test(x)
  )
}

// A set argument may itself be an application, e.g. Metric.closedBall 0 r.
// Do not guess precedence for ungrouped chains, postfixes or unknown operators.
function setApplication(xs: Part[], i: number) {
  if (i && !boundary.has(String(xs[i - 1]))) return
  const left = xs[i]
  if (!operand(left)) return
  const start = i + 2
  let end = start
  while (end < xs.length && !boundary.has(String(xs[end]))) {
    const x = xs[end]
    if (!operand(x) && !(typeof x === "object" ? x.open === "{" : /^(?:\d+|∅)$/.test(x))) return
    end++
  }
  if (end === start) return
  const f = xs[i + 1] === "↓∩" ? tex`\mathrm{incl}_{${arg(left)}}^{-1}` : arg(left)
  return { text: tex`${f}\left[${render(xs.slice(start, end))}\right]`, end }
}

export function render(xs: Part[]): string {
  const out: string[] = []
  for (let i = 0; i < xs.length; i++) {
    const x = xs[i]
    const y = xs[i + 1]
    const z = xs[i + 2]
    if (y === "''" || y === "↓∩") {
      const app = setApplication(xs, i)
      if (app) {
        out.push(app.text)
        i = app.end - 1
        continue
      }
    }
    if (
      x === "fun" &&
      typeof y === "string" &&
      operand(y) &&
      (z === "=>" || z === "↦") &&
      xs[i + 3]
    )
      continue
    if (
      x === "∀" &&
      typeof y === "object" &&
      y.open === "⦃" &&
      z === "," &&
      y.args[0] === xs[i + 3] &&
      xs[i + 4] === "∈"
    ) {
      const set = i + (xs[i + 5] === "↑" ? 6 : 5)
      if (xs[set + 1] === "→") {
        out.push("\\forall", arg(y.args[0]), "\\in", arg(xs[set], true), ",")
        i = set + 1
        continue
      }
    }
    if (x === "^" && y) {
      if (["⁻¹", "²", "³"].includes(String(xs[i - 1])) && out.length >= 2) {
        const power = out.pop()
        out.push(tex`\left(${out.pop()}${power}\right)`)
      }
      // Postfix powers bind to the exponent: a ^ (b - c)⁻¹.
      if (typeof z === "string" && ["⁻¹", "²", "³"].includes(z)) {
        out.push(`^{${arg(y)}${identifier(z)}}`)
        i += 2
      } else {
        out.push(`^{${arg(y, true)}}`)
        i++
      }
    } else if ((x === "Real.sqrt" || x === "√") && y) {
      out.push(tex`\sqrt{${arg(y, true)}}`)
      i++
    } else if (
      (x === "⨅" || x === "⨆" || x === "∑" || x === "∏" || x === "⋃" || x === "⋂") &&
      xs.indexOf(",", i) > i
    ) {
      const end = xs.indexOf(",", i)
      const op = x === "⨅" ? "\\inf" : x === "⨆" ? "\\sup" : identifier(x)
      out.push(`${op}_{${render(xs.slice(i + 1, end)).replace(" : ", " \\in ")}}`)
      i = end
    } else if (x === "WithLp" && y === "2" && typeof z === "object" && z.args.includes("×")) {
      out.push(render(z.args).replace("\\times", "\\times_{2}"))
      i += 2
    } else if (
      x === "EuclideanSpace" &&
      y &&
      typeof z === "object" &&
      z.args[0] === "Fin" &&
      z.args[1]
    ) {
      out.push(`${arg(y)}^{${arg(z.args[1])}}`)
      i += 2
    } else if (x === "secondOrderCone" && y) {
      out.push(`K_{${arg(y, true)}}`)
      i++
    } else if ((x === "complementaritySet" || x === "socComplementaritySet") && y) {
      out.push(tex`\Omega_{${arg(y, true)}}`)
      i++
    } else if (x === "coneProjection" && y && z) {
      out.push(tex`\Pi_{${arg(y, true)}}\!\left(${arg(z, true)}\right)`)
      i += 2
    } else if (x === "∈" && y === "↑" && z) {
      out.push("\\in", arg(z, true))
      i += 2
    } else if (x === "ProperCone.innerDual" && y) {
      i += y === "↑" && z ? 2 : 1
      out.push(`{${arg(xs[i], true)}}^{*}`)
    } else if (x === "WithLp.toLp" && y === "2" && z) {
      out.push(arg(z))
      i += 2
    } else if (x === "." && (y === "fst" || y === "snd" || y === "1" || y === "2") && out.length) {
      out.push(`{${out.pop()}}_{${y === "fst" || y === "1" ? 1 : 2}}`)
      i++
    } else if (x === "|" && xs.indexOf("|", i + 1) > i) {
      const end = xs.indexOf("|", i + 1)
      out.push(tex`\left\lvert ${render(xs.slice(i + 1, end))} \right\rvert`)
      i = end
    } else if (x === "‖") {
      const end = xs.indexOf("‖", i + 1)
      if (end < 0) throw Error("Incomplete norm")
      out.push(tex`\left\lVert ${render(xs.slice(i + 1, end))} \right\rVert`)
      i = end
    } else out.push(arg(x))
  }
  return out.join(" ")
}

function statement(xs: Part[]) {
  const iff = xs.indexOf("↔")
  const rhs = xs.slice(iff + 1)
  if (
    iff > 0 &&
    rhs.includes("∧") &&
    !rhs.some((x) => ["∨", "∀", "∃", "∃!", "↔", "→", "->", "<->"].includes(String(x)))
  ) {
    const rows: string[] = []
    let start = 0
    for (let i = 0; i <= rhs.length; i++) {
      if (i === rhs.length || rhs[i] === "∧") {
        rows.push(render(rhs.slice(start, i)))
        start = i + 1
      }
    }
    return tex`${render(xs.slice(0, iff))} \iff \begin{cases}${rows.join(" \\\\ ")}\end{cases}`
  }
  return render(xs)
}

/** Split only a top-level relation, never a relation inside a binder or parentheses. */
export function relation(input: string) {
  try {
    const xs = parts(input)
    const i = xs.findIndex((x) => x === "↔" || x === "→")
    const j =
      i >= 0
        ? i
        : xs.findIndex(
            (x) => typeof x === "string" && ["=", "≤", "≥", "<", ">", "∈", "≠"].includes(x),
          )
    if (
      j <= 0 ||
      j === xs.length - 1 ||
      xs.slice(0, j).some((x) => ["∀", "∃", "∃!", "¬", "fun"].includes(String(x)))
    )
      return null
    if (i < 0 && xs.some((x) => x === "∧" || x === "∨")) return null
    return {
      leftTerms: xs.slice(0, j),
      rightTerms: xs.slice(j + 1),
      left: render(xs.slice(0, j)),
      op: identifier(xs[j] as string),
      right: render(xs.slice(j + 1)),
    }
  } catch {
    return null
  }
}

export function formula(input: string): string | null {
  try {
    return statement(parts(input)) || null
  } catch {
    return null
  }
}

// Lean's hover includes the elaborator's section parameters and type classes.
// Keep explicit source annotations in the conclusion: Lean often elides them.
function binders(d: Declaration, header: Part[], hover?: string | null) {
  const sig = hover?.match(/^```lean\s+[^\s{]+(?:\{[^}]*\})?\s+([\s\S]*?)\n```/)
  if (sig && d.name) {
    const checked = parts(sig[1])
    const colon = checked.indexOf(":")
    if (colon >= 0) return checked.slice(0, colon)
  }
  const vars = d.context.filter((x) => x.startsWith("variable")).flatMap((x) => parts(x).slice(1))
  return [...vars, ...header]
}

function contextOf(binders: Part[]) {
  const assumptions: string[] = []
  const params: string[] = []
  const classes = new Set(
    binders.flatMap((b) => (typeof b !== "string" && b.open === "[" ? [b.args.join(" ")] : [])),
  )
  const domains = new Set(["ℕ", "ℤ", "ℝ", "ℂ", "ℚ", "Nat", "Real", "Int", "Rat", "Complex"])
  for (const b of binders) {
    if (typeof b === "string") continue
    const i = b.args.indexOf(":")
    if (b.open === "[") {
      const [c, a, v] = b.args
      if (c === "InnerProductSpace" && v && a === "ℝ") {
        const kind = classes.has("CompleteSpace " + v) ? "Hilbert space" : "inner product space"
        assumptions.push(arg(v) + " \\text{ be a real " + kind + "}")
      } else if (
        (c === "NormedAddCommGroup" || c === "CompleteSpace") &&
        classes.has("InnerProductSpace ℝ " + a)
      ) {
      } else if (c === "NormedSpace" && v && a === "ℝ")
        assumptions.push(arg(v) + " \\text{ be a real normed space}")
      else if (c === "NormedAddCommGroup" && a && classes.has("NormedSpace ℝ " + a)) continue
      else assumptions.push(render(b.args))
    } else if (i >= 0) {
      const names = b.args
        .slice(0, i)
        .map((p) => arg(p))
        .join(", ")
      const type = b.args.slice(i + 1)
      if (type[0] === "Type") {
        for (const n of b.args.slice(0, i)) domains.add(String(n))
      }
      if (b.open === "(") params.push(names)
      if (type[0] === "Type" && [...classes].some((c) => c.endsWith(" " + names))) continue
      if (type[0] === "ProperCone" && type[1] === "ℝ" && type[2]) {
        assumptions.push(
          names + " \\subseteq " + arg(type[2]) + " \\text{ be a closed convex cone}",
        )
      } else {
        const member =
          type[0] === "WithLp" ||
          type[0] === "EuclideanSpace" ||
          (type.length === 1 && domains.has(String(type[0])))
        assumptions.push(
          names +
            (member ? " \\in " : " : ") +
            (type[0] === "Type" ? "\\mathrm{Type}" : render(type)),
        )
      }
    }
  }
  return { assumptions, params }
}

// These operators have domain-specific renderings. A locally defined
// notation can have the same operands but a different meaning.
export function customOperator(d: Declaration, hover?: string | null) {
  const operators = new Set(d.context.flatMap(notationOperators))
  if (!operators.size) return false
  const conflict = (s: string) => mathOperators(s).some((op) => operators.has(op))
  return (
    conflict(d.code) ||
    (!!hover && conflict(hover)) ||
    d.context.some((s) => /^variables?\s/.test(s) && conflict(s)) ||
    [...usedAliases(d, hover).rules.values()].some(conflict)
  )
}

export function typeset(d: Declaration, hover?: string | null) {
  const assumptions: string[] = []
  // The legacy renderer cannot disambiguate names or recover a hidden alias target.
  const aliases = usedAliases(d, hover)
  if (aliases.collision || customOperator(d, hover)) return { assumptions, display: null }
  const definition = ["def", "def_wanted", "abbrev"].includes(d.kind)
  try {
    const lets: string[] = []
    const withoutLets = (s: string) =>
      s.replace(/^[ \t]*let\s+(.+?:=.+)\n/gm, (_, eq) => {
        lets.push(render(parts(eq)))
        return ""
      })
    const signature = parts(withoutLets(d.signature.replace(/^:\s*let\s+/, ":\nlet ")))
    const colon = d.kind === "expr" ? -1 : signature.indexOf(":")
    const header = colon < 0 ? (definition ? signature : []) : signature.slice(0, colon)
    const ctx = contextOf(binders(d, header, hover))
    const params = ctx.params
    assumptions.push(...ctx.assumptions)
    for (const [name, value] of aliases.rules)
      assumptions.push(`${identifier(name)} := ${render(parts(value))}`)
    const target = colon < 0 && d.kind !== "expr" ? [] : signature.slice(colon + 1)
    let display = statement(target)
    if (definition) {
      const rhs = /^by\b/.test(d.body)
        ? ""
        : withoutLets(d.body.match(/^carrier\s*:=\s*(.*)/)?.[1] ?? d.body)
      const lhs =
        d.name === "secondOrderCone" ||
        d.name === "complementaritySet" ||
        d.name === "coneProjection"
          ? render([d.name, ...params])
          : `${identifier(d.name)}${params.length ? `(${params.join(", ")})` : ""}`
      display = rhs ? `${lhs} := ${render(parts(rhs))}` : `${lhs} : ${display}`
    }
    assumptions.push(...lets)
    return { assumptions, display: display || null }
  } catch {
    return { assumptions, display: null }
  }
}

export type ReadingPart =
  | string
  | { kind: "slot"; name: string }
  | { kind: "interval"; left: "[" | "("; right: "]" | ")"; lo: string; hi: string }
  | { kind: "set"; left: string; right: string; op: "∩" | "∪" }

function formula(text: string, slot: (name: string) => boolean): ReadingPart | undefined {
  // Keep every non-space character so unsupported syntax cannot disappear.
  const tokens = text.match(/[^ ,()[\]∩∪]+|[^ ]/gu) ?? []
  if (tokens.length === 1 && slot(tokens[0])) return { kind: "slot", name: tokens[0] }
  if (tokens.length === 3) {
    const [left, op, right] = tokens
    if ((op === "∩" || op === "∪") && slot(left) && slot(right))
      return { kind: "set", left, right, op }
  }
  if (tokens.length === 5) {
    const [left, lo, comma, hi, right] = tokens
    if (
      (left === "[" || left === "(") &&
      (right === "]" || right === ")") &&
      comma === "," &&
      slot(lo) &&
      slot(hi)
    )
      return { kind: "interval", left, right, lo, hi }
  }
}

/** Parse a trimmed docstring using only the declaration's explicit parameter names. */
export function parseReading(
  doc: string,
  parameters: readonly string[],
): ReadingPart[] | undefined {
  const lines = doc.split(/\r?\n/)
  const line = lines.pop()?.trimStart()
  if (!line?.startsWith("Prose: ") || lines.at(-1)?.trim()) return
  if (lines.some((earlier) => earlier.trimStart().startsWith("Prose:"))) return

  const names = new Set(parameters)
  if (!names.size || names.size !== parameters.length) return
  const used = new Set<string>()
  function slot(name: string) {
    if (!names.has(name) || name === "_" || !/^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u.test(name))
      return false
    used.add(name)
    return true
  }

  const body = line.replace(/^Prose: +/, "")
  if (body.includes("Prose:") || /^(?:-|\d+[.)]) /.test(body)) return

  const parts: ReadingPart[] = []
  // Captures alternate with plain text. Stray delimiters fail the text check.
  const spans = body.split(/\$`([^`]*)`/)
  for (const [i, text] of spans.entries()) {
    if (i % 2 === 0) {
      if (!/^[\p{L}\p{M}\p{N}\p{Pd} ,.;:!?'"“”‘’…()]*$/u.test(text)) return
      if (text) parts.push(text)
    } else {
      const part = formula(text, slot)
      if (!part) return
      parts.push(part)
    }
  }
  return used.size === names.size ? parts : undefined
}

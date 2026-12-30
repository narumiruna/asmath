import assert from "node:assert/strict"
import test from "node:test"
import { parseSource } from "../src/source.ts"

test("a same-line docstring has its own UTF-16 range, separate from the command", () => {
  const prefix = 'def msg := "🐈"\r\n  '
  const raw = "/-- Prose: $`k` is a digit 🐾. -/"
  const code = "def IsDigit (k : Nat) : Prop := k ≤ 9"
  const source = `${raw}  ${code}`
  const [msg, digit] = parseSource(`${prefix}${source}\r\n#check IsDigit 1`)
  assert.equal(msg.code, 'def msg := "🐈"')
  assert.deepEqual(digit.docstring, {
    raw,
    start: prefix.length,
    end: prefix.length + raw.length,
    source,
  })
  assert.equal(digit.doc, "")
  assert.equal(digit.code, code)
  assert.deepEqual(digit.position, { line: 1, character: 2 + raw.length + 2 + 4 })
  assert.deepEqual(digit.end, { line: 1, character: 2 + source.length })
})

test("a multiline docstring ending on the theorem line preserves proof source and positions", () => {
  for (const nl of ["\n", "\r\n"]) {
    const raw = ["/--", "A 🐈.", "More text.", "", "  Prose: malformed", "-/"].join(nl)
    const code = `@[simp] theorem yes : True := by${nl}  skip; trivial`
    const source = `${raw} ${code}`
    const [d] = parseSource(source)
    assert.deepEqual(d.docstring, { raw, start: 0, end: raw.length, source })
    assert.equal(d.doc, `A 🐈.${nl}More text.`)
    assert.equal(d.code, code)
    assert.deepEqual(d.position, { line: 5, character: 19 })
    assert.deepEqual(d.conclusionStart, { line: 5, character: 25 })
    assert.deepEqual(d.bodyStart, { line: 5, character: 33 })
    assert.equal(d.body, `by${nl}  skip; trivial`)
    assert.deepEqual(d.steps, [
      { text: "skip", start: { line: 6, character: 2 }, end: { line: 6, character: 6 } },
      { text: "trivial", start: { line: 6, character: 8 }, end: { line: 6, character: 15 } },
    ])
    assert.deepEqual(d.end, d.steps[1].end)
  }
})

test("ordinary comments between documentation and attributes do not replace the docstring", () => {
  const raw = "/-- Actual /- nested -/ documentation. -/"
  const between = " -- /-- Not this. -/\n/- outer /-- Not this either. -/ -/\n"
  const code = "  @[attr /-- Attribute doc. -/]\n  private abbrev Value := Nat"
  const source = raw + between + code
  const [d] = parseSource(`/- before -/ ${source}\n-- after`)
  assert.equal(d.name, "Value")
  assert.equal(d.doc, "Actual /- nested -/ documentation.")
  assert.equal(d.docstring?.raw, raw)
  assert.equal(d.docstring?.source, source)
  assert.equal(d.code, code)
})

test("candidate lines never reach fallback docs, even when malformed, repeated or misplaced", () => {
  const raw = `/-- Prose:no space
First line.
  Prose: $\`unknown\`
\tProse:
Prose: <invalid>
Last line. -/`
  const [d] = parseSource(`${raw}\ndef n := 1`)
  assert.equal(d.doc, "First line.\nLast line.")
  assert.equal(d.docstring?.raw, raw)
})

test("ordinary documentation keeps inline mentions, other labels and exact internal whitespace", () => {
  const doc = "An introduction to Prose: examples.\r\n\r\n  Read as: this.\r\nprose: that."
  const raw = `/-- ${doc} -/`
  const [d] = parseSource(`${raw}\r\ndef n := 1`)
  assert.equal(d.doc, doc)
  assert.equal(d.docstring?.raw, raw)
})

test("escaped and raw strings, quoted names and ordinary comments are not docstrings", () => {
  const code = String.raw`def escaped := "quoted \" /-- Prose: fake -/"
def raw := r#"/-- Prose: fake -/"#
def «/-- Prose: fake -/» := 1
-- /-- Prose: fake -/
/- /-- Prose: fake -/ -/
def plain := 2`
  const ds = parseSource(code)
  assert.deepEqual(
    ds.map((d) => d.name),
    ["escaped", "raw", "«/-- Prose: fake -/»", "plain"],
  )
  assert.equal(ds[0].body, String.raw`"quoted \" /-- Prose: fake -/"`)
  assert.equal(ds[1].body, 'r#"/-- Prose: fake -/"#')
  for (const d of ds) assert.equal(d.docstring, undefined)
})

test("ordinary comments on a declaration line remain in its original code", () => {
  const code = "  /- Prose: 🐈 -/ theorem keep : True := by trivial"
  const [d] = parseSource(code)
  assert.equal(d.docstring, undefined)
  assert.equal(d.doc, "")
  assert.equal(d.code, code)
  assert.deepEqual(d.position, { line: 0, character: code.indexOf("keep") })
  assert.deepEqual(d.steps[0].start, { line: 0, character: code.indexOf("trivial") })
})

test("orphan docstrings cannot cross a module doc, expression or unrelated command", () => {
  const raw = "/-- Prose: orphan -/"
  for (const other of ["/-! Module docs. -/", "#check Nat", "open Nat", "set_option pp.all true"]) {
    const ds = parseSource(`${raw}\n${other}\ndef plain := 1\n${raw}`)
    assert.equal(ds.at(-1)?.name, "plain")
    for (const d of ds) {
      assert.equal(d.doc, "")
      assert.equal(d.docstring, undefined)
    }
  }
  assert.deepEqual(parseSource(raw), [])
})

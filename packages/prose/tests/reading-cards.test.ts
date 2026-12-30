import assert from "node:assert/strict"
import test from "node:test"
import { renderCard, renderManuscript } from "@narumitw/prose/cards"
import katex from "katex"
import { typeset } from "../src/math.ts"
import { parseSource } from "../src/source.ts"
import { Element, installHeadlessDOM } from "../tools/headless.ts"

installHeadlessDOM()

const code = "def IsDigit (k : Nat) : Prop := InRange 0 9 k"
const doc = '<img src="x"> & \\broken{ordinary text}'

function definition(reading: string) {
  const source = `/-- ${doc}\r\n\r\nProse: ${reading}\r\n-/  ${code}`
  const [d] = parseSource(source)
  return { source, entry: { ...d, ...typeset(d), hasProof: false } }
}

test("fallback docs are literal text; valid and invalid metadata stay in Lean source", () => {
  const card = new Element("article")
  for (const reading of ["$`k` is a digit.", "<b>bad</b> $`unknown`", "\\broken{bad}"]) {
    const { source, entry } = definition(reading)
    renderCard(card, entry, 1)
    const paper = card.querySelector(".paper")
    assert.deepEqual(paper.querySelector("p").children, [doc])
    assert.doesNotMatch(paper.textContent, /Prose:|digit|bad|unknown/)
    assert.equal(paper.querySelector("img, b, code"), undefined)
    assert.equal(card.querySelector("details").querySelector("pre").textContent, source)
    assert.equal(entry.code, code)
  }
})

test("editing a reading refreshes the article and source but retains the original LaTeX", () => {
  const card = new Element("article")
  for (const [index, phrase] of ["is a digit", "is a decimal digit"].entries()) {
    const { source, entry } = definition(`$\`k\` ${phrase}.`)
    const paragraphs = [
      { paragraph: [{ math: "k" }, ` ${phrase} if and only if `, { math: "k \\in [0, 9]" }, "."] },
    ]
    assert.equal(renderCard(card, { ...entry, paragraphs }, 1), undefined)
    const paper = card.querySelector(".paper")
    assert.equal(paper.textContent, `$k$ ${phrase} if and only if $k \\in [0, 9]$.`)
    for (const span of paper.querySelectorAll("span")) {
      katex.renderToString(span.textContent.slice(1, -1), { strict: "error", trust: false })
    }
    assert.equal(card.querySelector(".manuscript"), undefined)
    const details = card.querySelector("details")
    assert.equal(details.querySelector("summary").textContent, "Lean source")
    assert.equal(details.querySelector("pre").textContent, source)
    const panel = card.querySelector(".latex-panel")
    if (index === 0) {
      details.open = true
      card.querySelector(".latex").onclick?.()
    }
    assert.equal(details.open, true)
    assert.equal(panel.hidden, false)
    assert.equal(panel.querySelector("pre").textContent, entry.display)
  }
})

const [theorem] = parseSource("theorem bound (k : Nat) (h : IsDigit k) : k ≤ 9 := by exact h.2")
const claim = { ...theorem, ...typeset(theorem), hasProof: true }
const paragraphs = [{ paragraph: ["Suppose that ", { math: "k" }, " is a decimal digit."] }]
const complete = { blocks: [{ paragraph: ["The upper bound follows."] }] }

test("completion follows the original statement, not the presence of reading paragraphs", () => {
  const card = new Element("article")
  for (const statementReady of [false, true]) {
    for (const body of [undefined, paragraphs]) {
      const entry = { ...claim, statementReady, paragraphs: body }
      const section = renderCard(card, entry, 1)
      renderManuscript(section, entry, complete)
      assert.equal(!!section.querySelector(".qed"), statementReady)
    }
  }
})

test("a reading cannot fill a proof gap or complete an absent, failed or sorry proof", () => {
  const card = new Element("article")
  const entry = { ...claim, statementReady: true, paragraphs }
  const section = renderCard(card, entry, 1)
  const { line, character } = theorem.steps[0].start
  renderManuscript(section, entry, { blocks: [{ missing: line + 1, character }] }, () => {})
  assert.match(section.querySelector(".gap").textContent, /argument at line 1/)
  assert.equal(section.querySelector(".qed"), undefined)
  for (const reason of [undefined, "The Lean proof query failed."]) {
    renderManuscript(section, entry, { blocks: [], reason })
    assert.ok(section.querySelector(".hint").textContent.includes(reason ?? "could not trace"))
    assert.equal(section.querySelector(".qed"), undefined)
  }

  const [sorry] = parseSource(theorem.code.replace("exact h.2", "sorry"))
  const incomplete = { ...entry, ...sorry }
  const proof = renderCard(card, incomplete, 1)
  renderManuscript(proof, incomplete, { blocks: [], reason: "This proof is incomplete." })
  assert.equal(card.querySelector("details").querySelector("pre").textContent, sorry.code)
  assert.equal(proof.querySelector(".hint").textContent, "This proof is incomplete.")
  assert.equal(proof.querySelector(".qed"), undefined)
})

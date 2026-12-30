import assert from "node:assert/strict"
import test from "node:test"
import { proofHint, renderCard, renderManuscript } from "@narumitw/prose/cards"
import { Element, installHeadlessDOM } from "../tools/headless.ts"

installHeadlessDOM()

const legacy = {
  kind: "def",
  name: "projection",
  doc: "A source comment.",
  code: "def projection",
  signature: "secondOrderCone",
  assumptions: ["X", "Y"],
  display: "\\Pi_{K_{E}}",
  steps: [],
  position: { line: 2, character: 4 },
}
const paragraphs = [{ paragraph: ["Take ", { math: "x" }, " < y."] }, { display: "x < y" }]
const example = {
  ...legacy,
  kind: "example",
  paragraphs,
  steps: [{ start: { line: 5, character: 2 } }, { start: { line: 5, character: 9 } }],
}

test("new bodies replace legacy content, not the source, heading or LaTeX panel", () => {
  const card = new Element("article")
  renderCard(card, legacy, 1)
  const old = card.querySelector(".paper").textContent
  assert.match(old, /A source comment\.Let \$X\$ and \$Y\$\./)
  assert.match(old, /second-order cone.*metric projection/)
  assert.ok(old.endsWith(`$$${legacy.display}$$`))
  card.querySelector(".latex").onclick?.()
  card.querySelector("details").open = true
  for (const kind of ["def", "abbrev", "structure", "class"]) {
    assert.equal(renderCard(card, { ...legacy, kind, paragraphs }, 1), undefined)
    assert.equal(card.querySelector(".paper").textContent, "Take $x$ < y.$$x < y$$")
    assert.equal(card.querySelector(".latex-panel").hidden, false)
    assert.equal(
      card.querySelector(".latex-panel").querySelector("pre").textContent,
      legacy.display,
    )
    assert.equal(card.querySelector("details").open, true)
    assert.equal(card.querySelector(".line").textContent, "L3")
  }
  assert.equal(card.querySelector("h2").textContent, "Class 1")
})

test("checked proof obligations take precedence over a declaration's keyword", () => {
  const card = new Element("article")
  for (const kind of ["instance", "opaque", "def", "example"]) {
    assert.equal(renderCard(card, { ...legacy, kind, hasProof: false }, 1), undefined)
    const section = renderCard(card, { ...legacy, kind, hasProof: true }, 1)
    assert.ok(section)
    assert.equal(card.querySelector(".qed"), undefined)
    renderManuscript(section, legacy, { blocks: [], reason: "Unresolved field" })
    assert.equal(card.querySelector(".qed"), undefined)
  }
})

test("a legacy theorem or lemma needs a rendered statement as well as a valid proof", () => {
  const card = new Element("article")
  for (const kind of ["theorem", "lemma"]) {
    for (const display of [legacy.display, undefined]) {
      const entry = { ...legacy, kind, display }
      const section = renderCard(card, entry, 1)
      renderManuscript(section, entry, { blocks: paragraphs })
      assert.equal(!!section.querySelector(".qed"), !!display)
      assert.doesNotMatch(card.querySelector(".paper").textContent, /statement translation/i)
      if (!display)
        assert.equal(card.querySelector(".paper").querySelector("pre").textContent, entry.signature)
    }
  }
})

test("a fallback formula is not a translated statement for a new proof", () => {
  const card = new Element("article")
  const entry = { ...legacy, kind: "theorem", hasProof: true }
  const section = renderCard(card, entry, 1)
  renderManuscript(section, entry, { blocks: paragraphs })
  const body = card.querySelector(".paper")
  assert.equal(body.querySelector(".equation").textContent, `$$${entry.display}$$`)
  assert.match(body.textContent, /statement translation/i)
  assert.match(section.textContent, /Proof\.Take/)
  assert.equal(section.querySelector(".qed"), undefined)

  const translated = { ...entry, paragraphs }
  const proof = renderCard(card, translated, 1)
  renderManuscript(proof, translated, { blocks: paragraphs })
  assert.doesNotMatch(card.querySelector(".paper").textContent, /statement translation/i)
  assert.ok(proof.querySelector(".qed"))
})

test("declaration gaps never show the legacy statement, link to a tactic or allow QED", () => {
  const card = new Element("article")
  for (const blocks of [
    [],
    [paragraphs[0], { missing: 6, character: 9 }],
    [{ display: "\\broken" }],
  ]) {
    const entry = { ...example, paragraphs: blocks }
    const section = renderCard(card, entry, 1)
    renderManuscript(section, entry, { blocks: paragraphs })
    const body = card.querySelector(".paper")
    assert.doesNotMatch(body.textContent, /source comment|projection|Let |□/)
    assert.ok(body.querySelector(".gap, code"))
    assert.equal(body.querySelector("button"), undefined)
    if (blocks.length === 2) assert.match(body.textContent, /Take .*declaration at line 6/)
  }
})

test("an example has one proof; gaps and Steps navigate by line and column", () => {
  const card = new Element("article")
  const jumps: number[] = []
  const jump = (step: number) => jumps.push(step)
  const section = renderCard(card, example, 1, proofHint("checking"), jump)
  assert.match(section.textContent, /Checking/)
  const gap = { missing: 6, character: 9 }
  renderManuscript(section, example, { blocks: [gap, gap, paragraphs[0]] }, jump)
  assert.equal(section.querySelectorAll(".gap").length, 1)
  assert.doesNotMatch(section.textContent, /□/)
  card.querySelector(".show-steps").onclick?.()
  section.querySelector("button").onclick()
  assert.deepEqual(jumps, [0, 1])
  renderManuscript(section, example, { blocks: paragraphs }, jump)
  assert.equal(section.textContent, "Proof.Take $x$ < y.$$x < y$$□")
  renderManuscript(section, example, { blocks: [], reason: "Incomplete proof." }, jump)
  assert.equal(section.textContent, "Incomplete proof.")
  renderManuscript(section, example, { blocks: [] }, jump)
  assert.match(section.textContent, /could not trace/)
})

test("unchecked, unavailable and invalid proof states cannot appear complete", () => {
  assert.match(proofHint("preview", "Trust first."), /Unchecked.*Trust first/)
  assert.match(proofHint("unavailable"), /unavailable/)
  const section = renderCard(new Element("article"), example, 1)
  for (const block of [
    { paragraph: [] },
    { display: "" },
    { paragraph: [{ math: "\\broken" }] },
    { display: "{" },
  ]) {
    renderManuscript(section, example, { blocks: [block] })
    assert.ok(section.querySelector(".gap, code"))
    assert.doesNotMatch(section.textContent, /□/)
  }
  renderManuscript(section, example, { blocks: paragraphs, reason: "Incomplete." })
  assert.match(section.textContent, /Incomplete\.$/)
})

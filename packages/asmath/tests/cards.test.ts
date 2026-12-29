import assert from "node:assert/strict"
import test from "node:test"
import { proofHint, renderCard, renderManuscript } from "asmath/cards"
import katex, { type KatexOptions } from "katex"

// Record DOM writes without a browser dependency. Parse every formula with the real KaTeX options.
class Element {
  tag: string
  className = ""
  hidden = false
  open = false
  parentElement?: Element
  children: (string | Element)[] = []
  onclick?: () => void
  constructor(tag: string) {
    this.tag = tag
  }
  setAttribute(name: string, value: string) {
    Object.assign(this, { [name]: value })
  }
  append(...items: (string | Element)[]) {
    for (const item of items) if (item instanceof Element) item.parentElement = this
    this.children.push(...items)
  }
  replaceChildren(...items: (string | Element)[]) {
    this.children = []
    this.append(...items)
  }
  set textContent(value: string) {
    this.replaceChildren(value)
  }
  get textContent(): string {
    return this.children
      .map((item) => (typeof item === "string" ? item : item.textContent))
      .join("")
  }
  querySelectorAll(selector: string): Element[] {
    const matches = (node: Element, key: string) => {
      if (key === ".sources details") return node.tag === "details"
      if (key === ".latex-panel:not([hidden])")
        return node.className === "latex-panel" && !node.hidden
      return key === node.tag || key === `.${node.className}`
    }
    return this.children.flatMap((node) => {
      if (typeof node === "string") return []
      const found = selector.split(", ").some((key) => matches(node, key))
      return [...(found ? [node] : []), ...node.querySelectorAll(selector)]
    })
  }
  querySelector(selector: string) {
    return this.querySelectorAll(selector)[0]
  }
}
Object.assign(globalThis, {
  document: { createElement: (tag: string) => new Element(tag) },
  katex: {
    render(tex: string, node: Element, options: KatexOptions) {
      katex.renderToString(tex, options)
      node.textContent = options.displayMode ? `$$${tex}$$` : `$${tex}$`
    },
  },
})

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

test("a legacy theorem or lemma needs a rendered statement as well as a valid proof", () => {
  const card = new Element("article")
  for (const kind of ["theorem", "lemma"]) {
    for (const display of [legacy.display, undefined]) {
      const entry = { ...legacy, kind, display }
      const section = renderCard(card, entry, 1)
      renderManuscript(section, entry, { blocks: paragraphs })
      assert.equal(!!section.querySelector(".qed"), !!display)
      if (!display)
        assert.equal(card.querySelector(".paper").querySelector("pre").textContent, entry.signature)
    }
  }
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

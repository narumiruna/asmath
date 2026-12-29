import katex, { type KatexOptions } from "katex"

// Record DOM writes without a browser dependency. Parse every formula with the real KaTeX options.
export class Element {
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
export function installHeadlessDOM() {
  Object.assign(globalThis, {
    document: { createElement: (tag: string) => new Element(tag) },
    katex: {
      render(tex: string, node: Element, options: KatexOptions) {
        katex.renderToString(tex, options)
        node.textContent = options.displayMode ? `$$${tex}$$` : `$${tex}$`
      },
    },
  })
}

import { setImmediate } from "node:timers/promises"
import type { Message, Request } from "../src/protocol.ts"

// A 200px viewport with 100px cards. Both entry points use their real renderers.
class Element extends EventTarget {
  tag: string
  id = ""
  className = ""
  dataset = {}
  style = {}
  hidden = false
  disabled = false
  scrollTop = 0
  selectedIndex = 0
  private nodes: (Element | string)[] = []
  parentNode?: Element
  onclick?: () => void
  onchange?: () => void
  constructor(tag: string) {
    super()
    this.tag = tag
  }
  get children() {
    return this.nodes.filter((node) => typeof node !== "string")
  }
  get textContent(): string {
    return this.nodes.map((node) => (typeof node === "string" ? node : node.textContent)).join("")
  }
  set textContent(text: string) {
    this.replaceChildren(text)
  }
  append(...items: (Element | string)[]) {
    for (const item of items) if (typeof item !== "string") item.parentNode = this
    this.nodes.push(...items)
  }
  prepend(item: Element) {
    this.nodes.unshift(item)
  }
  add(item: Element) {
    this.append(item)
  }
  replaceChildren(...items: (Element | string)[]) {
    this.nodes = []
    this.append(...items)
  }
  replaceWith(item: Element) {
    const nodes = this.parentNode?.nodes
    if (nodes) nodes[nodes.indexOf(this)] = item
  }
  remove() {
    const nodes = this.parentNode?.nodes
    if (nodes) nodes.splice(nodes.indexOf(this), 1)
  }
  get childElementCount() {
    return this.children.length
  }
  get lastElementChild() {
    return this.children.at(-1)
  }
  get firstChild() {
    return this.children[0]
  }
  setAttribute(key: string, value: string) {
    Object.assign(this, { [key]: value })
  }
  removeAttribute(key: string) {
    Reflect.deleteProperty(this, key)
  }
  focus() {}
  closest() {
    return null
  }
  scrollIntoView() {}
  getBoundingClientRect() {
    if (this.tag !== "article") return { top: 0, bottom: 200 }
    let main = this.parentNode
    while (main && main.tag !== "main") main = main.parentNode
    const top = (this.parentNode?.children.indexOf(this) ?? 0) * 100 - (main?.scrollTop ?? 0)
    return { top, bottom: top + 100 }
  }
  querySelectorAll(selector: string): Element[] {
    return this.children.flatMap((child) => {
      const match =
        selector === child.tag ||
        selector === `#${child.id}` ||
        child.className.split(" ").includes(selector.slice(1))
      return [...(match ? [child] : []), ...child.querySelectorAll(selector)]
    })
  }
  querySelector(selector: string) {
    return this.querySelectorAll(selector)[0]
  }
}

type Query = Exclude<Request, { type: "ready" }> & { signal?: AbortSignal }
export async function preview(client: "browser" | "webview") {
  const root = new Element("root")
  const window = new EventTarget()
  const nodes = new Map<string, Element>()
  const get = (key: string) => {
    if (!nodes.has(key)) nodes.set(key, new Element(key))
    return nodes.get(key) as Element
  }
  const requests: Query[] = []
  let peakEntries = 0
  const replies = new Map<Query, (item: unknown) => void>()
  let events: { onmessage: (event: { data: string }) => void }
  Object.assign(globalThis, {
    HTMLElement: Element,
    Option: Element,
    window,
    ResizeObserver: class {
      observe() {}
      disconnect() {}
    },
    document: {
      createElement: (tag: string) => new Element(tag),
      createElementNS: (_ns: string, tag: string) => new Element(tag),
      getElementById: () => root,
      querySelector: get,
      querySelectorAll: () => [],
      addEventListener() {},
    },
    matchMedia: () => ({ matches: false }),
    acquireVsCodeApi: () => ({
      postMessage(query: Request) {
        if (query.type !== "ready") requests.push(query)
      },
    }),
    EventSource: class {
      onmessage = () => {}
      constructor() {
        events = this
      }
      addEventListener() {}
    },
    fetch: async (url: string, { signal }: { signal?: AbortSignal } = {}) => {
      if (url === "files") return { ok: true, json: () => [] }
      const [, version, slot, suffix] = url.split("/")
      const base = { revision: Number(version), index: Number(slot), signal }
      const query: Query =
        suffix === "paper"
          ? { ...base, type: "paper" }
          : suffix
            ? { ...base, type: "goals", step: Number(suffix) }
            : { ...base, type: "entry" }
      requests.push(query)
      const active = requests.filter((q) => q.type === "entry" && !q.signal?.aborted)
      peakEntries = Math.max(peakEntries, active.length)
      // Intentionally allow a reply after cancellation.
      const item = await new Promise((resolve) => replies.set(query, resolve))
      return { ok: item !== null, json: () => item }
    },
  })
  if (client === "browser") {
    get("main").append(get("#cards"), get("#proof"))
    await import("../../prose/web/app.js")
  } else await import("../src/webview/main.ts")
  const find = (key: string) => (client === "browser" ? get(key) : root.querySelector(key))
  function send(message: Message) {
    if (client === "browser")
      events.onmessage({
        data: JSON.stringify({ ...message, version: message.revision, watching: false }),
      })
    else window.dispatchEvent(new MessageEvent("message", { data: structuredClone(message) }))
  }
  return {
    main: find("main"),
    cards: find("#cards"),
    proof: find("#proof"),
    steps: client === "browser" ? get('button[data-mode="proof"]') : find("nav").children[1],
    picker: get("#declaration"),
    get peakEntries() {
      return peakEntries
    },
    requests,
    send,
    async reply(query: Query, item: unknown) {
      if (requests.includes(query)) requests.splice(requests.indexOf(query), 1)
      if (client === "browser") {
        replies.get(query)?.(item)
        replies.delete(query)
        await setImmediate()
      } else send({ ...query, [query.type]: item } as Message)
    },
  }
}

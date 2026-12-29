import { details, el, goalState, renderCard, renderManuscript, statement } from "asmath/cards"
import type { Message, Request, Snapshot } from "../protocol.ts"

declare function acquireVsCodeApi(): { postMessage(message: Request): void }

const host = acquireVsCodeApi()

type Entry = NonNullable<Extract<Message, { type: "entry" }>["entry"]>
type Slot = {
  card: HTMLElement
  entry?: Entry | null
  manuscript?: HTMLElement
  latexOpen: boolean
  lastStep?: number
}

function icon(path: string) {
  const ns = "http://www.w3.org/2000/svg"
  const svg = document.createElementNS(ns, "svg")
  const shape = document.createElementNS(ns, "path")
  shape.setAttribute("d", path)
  svg.setAttribute("viewBox", "0 0 24 24")
  svg.setAttribute("aria-hidden", "true")
  svg.append(shape)
  return svg
}

function button(label: string, click: () => void) {
  const control = document.createElement("button")
  control.textContent = label
  control.onclick = () => click()
  return control
}

const paper = button("Paper", openPaper)
paper.prepend(icon("M2 5q5-2 10 1 5-3 10-1v14q-5-2-10 1-5-3-10-1zM12 6v14"))
const steps = button("Proof Steps", () => {
  if (selection) return
  const current = slots[snapshot.cursor]
  const target =
    current?.entry?.steps.length || current?.manuscript
      ? current
      : (slots.find((s) => s.entry?.steps.length) ?? slots.find((s) => s.manuscript))
  if (target) openSteps(slots.indexOf(target))
})
steps.prepend(
  icon(
    "M6 8v8m2-10q8 0 8 6m-8 6q8 0 8-6M8 5a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0ZM8 19a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0ZM21 12a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0Z",
  ),
)
steps.disabled = true
const tabs = el("nav", "", "minimalist-tabs")
tabs.ariaLabel = "Preview mode"
tabs.append(paper, steps)
const status = el("span", "Connecting…", "minimalist-muted")
status.id = "live"
status.role = "status"
const toolbar = el("div", "", "toolbar row")
toolbar.append(tabs, status)

const main = document.createElement("main")
const page = el("section", "", "page")
const title = el("h1")
const count = el("span", "", "minimalist-muted")
count.id = "count"
const heading = el("div", "", "heading row")
heading.append(title, count)
const diagnostics = el("div")
diagnostics.id = "diagnostics"
const cards = document.createElement("div")
cards.id = "cards"
page.append(heading, diagnostics, cards)
const proof = el("section", "", "page")
proof.id = "proof"
main.append(page, proof)
document.getElementById("root")?.append(toolbar, main)

let snapshot: Snapshot
let invalidated = -1
let slots: Slot[] = []
type Selection = {
  index: number
  step: number
  offset: number
  trigger: Element | null
  goals: HTMLElement
}
let selection: Selection | undefined
const numbers = new Map<string, number>()
let requested = 0
let rendered = 0
let nextProof = 0
let pendingProofs = 0

function showMode() {
  paper.ariaPressed = String(!selection)
  steps.ariaPressed = String(!!selection)
  page.hidden = !!selection
  proof.hidden = !selection
}

function openPaper(restoreFocus = true) {
  if (!selection) return
  const { index, offset, trigger } = selection
  selection = undefined
  proof.replaceChildren()
  showMode()
  main.scrollTop += slots[index].card.getBoundingClientRect().top - offset
  if (restoreFocus && trigger instanceof HTMLElement && trigger.isConnected)
    trigger.focus({ preventScroll: true })
}

function lineButton(index: number, line: number, step?: number) {
  const { revision } = snapshot
  const jump = button(`L${line + 1}`, () => {
    if (revision !== snapshot.revision || !jump.isConnected) return
    const request = { type: "reveal", revision, index } as const
    host.postMessage(step === undefined ? request : { ...request, step })
  })
  jump.className = "line"
  jump.title = `Go to source line ${line + 1}`
  jump.append(icon("M6 18 18 6m-10 0h10v10"))
  return jump
}

function openSteps(index: number, step = slots[index].lastStep ?? 0) {
  const { card, entry } = slots[index]
  if (!entry || selection || snapshot.status !== "checked") return
  const goals = document.createElement("div")
  goals.setAttribute("aria-live", "polite")
  selection = {
    index,
    step: -1,
    offset: card.getBoundingClientRect().top,
    trigger: document.activeElement,
    goals,
  }
  const stepCount = el("span", "", "minimalist-muted")
  const controls = document.createElement("div")
  const head = el("div", "", "heading row")
  head.append(el("h1", entry.name || snapshot.labels[index]), stepCount)
  const back = button("← Back to Paper", openPaper)
  back.className = "back"
  proof.replaceChildren(head, controls, goals, back)
  showMode()
  main.scrollTop = 0
  if (!entry.steps.length) {
    head.append(lineButton(index, entry.position.line))
    goals.replaceChildren(
      statement(entry),
      el("p", "This declaration has no tactic proof to step through.", "hint"),
    )
    if (entry.body) goals.append(el("pre", entry.body))
    back.focus({ preventScroll: true })
    return
  }

  // Keep short proofs directly selectable without filling the page for long proofs.
  const compact = entry.steps.length <= 5 && entry.steps.every((s) => s.text.length <= 36)
  const tactic = el("pre")
  const picker = document.createElement("select")
  picker.ariaLabel = "Proof step"
  controls.className = compact ? "minimalist-tabs stepnav" : "stepnav"
  function choose(n: number) {
    if (selection?.goals !== goals || selection.step === n || !entry?.steps[n]) return
    selection.step = n
    slots[index].lastStep = n
    stepCount.textContent = `Step ${n + 1} of ${entry.steps.length}`
    if (compact) {
      for (const [i, tab] of Array.from(controls.children).entries())
        tab.ariaPressed = String(i === n)
    } else {
      picker.selectedIndex = n
      tactic.textContent = entry.steps[n].text
    }
    const before = el("div", "", "meta row")
    before.append(el("h2", "Before"), lineButton(index, entry.steps[n].start.line, n))
    goals.replaceChildren(before, el("p", "Reading goals from Lean…", "hint"))
    host.postMessage({ type: "goals", revision: snapshot.revision, index, step: n })
  }
  for (const [i, s] of entry.steps.entries()) {
    const label = `${i + 1} · ${s.text}`
    if (compact) controls.append(button(label, () => choose(i)))
    else picker.add(new Option(label))
  }
  if (!compact) {
    picker.onchange = () => choose(picker.selectedIndex)
    controls.append(picker, tactic)
  }
  choose(step)
  controls.querySelector<HTMLElement>("[aria-pressed=true], select")?.focus({ preventScroll: true })
}

function showGoals(message: Extract<Message, { type: "goals" }>) {
  if (selection?.index !== message.index || selection.step !== message.step) return
  const { goals } = selection
  if (!message.goals) {
    goals.lastElementChild?.replaceWith(el("p", "Could not load the goals.", "bad"))
    return
  }
  const before = goalState("Before", message.goals.before)
  const after = goalState("After", message.goals.after)
  before.firstChild.replaceWith(goals.querySelector(".meta"))
  after.firstChild.replaceWith(el("h2", "After"))
  goals.replaceChildren(before, after)
}

function describe(data: Snapshot) {
  const { labels, name, error } = data
  title.textContent = name.split(/[\\/]/).pop() || "Open a Lean file"
  title.title = name
  count.textContent = labels.length
    ? `${labels.length} declaration${labels.length === 1 ? "" : "s"}`
    : ""
  const errors = data.diagnostics.filter((d) => d.severity === 1).length
  const warnings = data.diagnostics.filter((d) => d.severity === 2).length
  const issue = errors ? "error" : "warning"
  const n = errors || warnings
  status.textContent = {
    idle: "Idle",
    preview: "Unchecked",
    checking: "Checking…",
    unavailable: "Lean unavailable",
    checked: n ? `${n} ${issue}${n === 1 ? "" : "s"}` : "Live",
  }[data.status]
  status.className =
    errors || error || data.status === "unavailable"
      ? "bad"
      : warnings
        ? "warn"
        : "minimalist-muted"
  diagnostics.replaceChildren()
  if (error) diagnostics.append(el("pre", error, "bad"))
  if (data.diagnostics.length) {
    const messages = details(
      `Lean messages (${data.diagnostics.length})`,
      data.diagnostics.map((d) => `L${d.line + 1}  ${d.message}`).join("\n\n"),
    )
    messages.className = status.className
    diagnostics.append(messages)
  }
  if (!labels.length && !error)
    diagnostics.append(
      el(
        "p",
        name
          ? "No declarations to preview."
          : "Select a .lean file in the workspace to preview it here.",
        "hint",
      ),
    )
}

function markCursor(index: number) {
  slots[snapshot.cursor]?.card.removeAttribute("aria-current")
  snapshot.cursor = index
  slots[index]?.card.setAttribute("aria-current", "true")
}

function update(data: Snapshot) {
  if (snapshot && data.revision <= snapshot.revision) return
  const same = snapshot?.name === data.name
  openPaper(false)
  const heights = same ? slots.map((s) => s.card.offsetHeight) : []
  slots = data.labels.map((label, index) => {
    const card = document.createElement("article")
    card.ariaLabel = label
    card.append(el("code", label), el("p", "Reading declaration…", "hint"))
    // Reserve the old layout while replacing stale content and jump targets.
    if (heights[index]) card.style.minHeight = `${heights[index]}px`
    const latexOpen =
      same &&
      snapshot.labels[index] === label &&
      !!slots[index].card.querySelector(".latex-panel:not([hidden])")
    return { card, latexOpen }
  })
  snapshot = data
  main.removeAttribute("aria-busy")
  markCursor(data.cursor)
  describe(data)
  cards.replaceChildren(...slots.map((s) => s.card))
  if (!same) main.scrollTop = 0
  steps.disabled = true
  numbers.clear()
  requested = rendered = nextProof = pendingProofs = 0
  load()
}

function render(index: number) {
  const slot = slots[index]
  const { card, entry } = slot
  if (!entry) {
    card.replaceChildren(
      el("code", snapshot.labels[index]),
      el("p", "Could not load this declaration.", "bad"),
    )
  } else {
    const number = (numbers.get(entry.kind) ?? 0) + 1
    numbers.set(entry.kind, number)
    const hint = snapshot.status === "checked" ? "" : status.textContent
    slot.manuscript = renderCard(card, entry, number, hint, () => openSteps(index))
    card.querySelector(".sources")?.remove()
    card.querySelector(".meta code")?.remove()
    card.querySelector(".line")?.replaceWith(lineButton(index, entry.position.line))
    if (slot.latexOpen) card.querySelector<HTMLButtonElement>(".latex")?.click()
    const jump = card.querySelector<HTMLButtonElement>(".show-steps")
    if (jump) {
      jump.disabled = snapshot.status !== "checked"
      if (!jump.disabled) steps.disabled = false
    }
  }
  if (!slot.manuscript || snapshot.status !== "checked") card.style.minHeight = ""
}

// Bound both the out-of-order statement buffer and simultaneous Lean proof traces.
function load() {
  while (slots[rendered]?.entry !== undefined) render(rendered++)
  while (requested < slots.length && requested < rendered + 4) {
    host.postMessage({ type: "entry", revision: snapshot.revision, index: requested++ })
  }
  if (snapshot.status !== "checked") return
  while (nextProof < rendered && pendingProofs < 2) {
    const index = nextProof++
    if (!slots[index].manuscript) continue
    pendingProofs++
    host.postMessage({ type: "paper", revision: snapshot.revision, index })
  }
}

window.addEventListener("message", ({ data }: MessageEvent<Message>) => {
  if (!data || data.revision <= invalidated) return
  if (data.type === "invalidate") {
    if (snapshot && data.revision <= snapshot.revision) return
    invalidated = data.revision
    openPaper(false)
    main.setAttribute("aria-busy", "true")
    steps.disabled = true
    status.textContent = "Checking…"
    status.className = "minimalist-muted"
    return
  }
  if (data.type === "state") return update(data)
  if (data.revision !== snapshot?.revision) return
  if (data.type === "cursor") return markCursor(data.cursor)
  const slot = slots[data.index]
  if (!slot) return
  if (data.type === "goals") return showGoals(data)
  if (data.type === "entry") slot.entry = data.entry
  else if (data.type === "paper" && slot.manuscript) {
    pendingProofs--
    if (data.paper) {
      const { blocks, reason } = data.paper
      renderManuscript(slot.manuscript, slot.entry, { blocks, reason }, (step: number) =>
        openSteps(data.index, step),
      )
    } else slot.manuscript.replaceChildren(el("p", "Could not load this proof.", "bad"))
    slot.card.style.minHeight = ""
  }
  load()
})

showMode()
host.postMessage({ type: "ready" })

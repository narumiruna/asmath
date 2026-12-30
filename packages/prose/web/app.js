import {
  cardQueue,
  cardState,
  details,
  el,
  goalState,
  heading,
  proofHint,
  renderCard,
  renderManuscript,
  sources,
  statement,
} from "./cards.js"
import { setupFiles, showSelection } from "./files.js"

const $ = (selector) => document.querySelector(selector)
const main = $("main")
const cards = $("#cards")
const picker = $("#declaration")
const proof = $("#proof")
const declarations = new Map()
const entries = new Map()
let snapshot
let queue
let returnTo
let mode = "paper"
let step = 0
let stepRequest = 0
let reading = new AbortController()

function cancelReads() {
  stepRequest++
  queue?.stop()
  reading.abort()
  reading = new AbortController()
  entries.clear()
}
setupFiles(async (path) => {
  if (path || snapshot?.watching) cancelReads()
  const { signal } = reading
  const route = path ? `open/${encodeURIComponent(path)}` : "follow"
  const response = await fetch(route, { method: "POST" }).catch(() => null)
  if (!response?.ok) {
    if (!signal.aborted && snapshot) update(snapshot)
    throw Error("Could not change source")
  }
})
async function getEntry(index, suffix = "", signal = reading.signal) {
  const url = `entry/${snapshot.version}/${index}${suffix}`
  const response = await fetch(url, { signal })
  if (!response.ok) throw Error("Preview changed")
  return response.json()
}
function loadCards(changed) {
  const { signal } = reading
  const { labels, status } = snapshot
  const hint = proofHint(status, snapshot.checkHint)
  while (cards.childElementCount > labels.length) cards.lastElementChild.remove()
  // Keep layout and disclosure choices, never the previous version's content or links.
  const heights = changed ? [...cards.children].map((card) => card.offsetHeight) : []
  const slots = labels.map((label, index) => {
    const card = cards.children[index] || el("article")
    const same = card.dataset.label === label
    const expanded = changed && same ? cardState(card) : undefined
    if (changed || !same) {
      card.dataset.label = label
      if (heights[index]) card.style.minHeight = `${heights[index]}px`
      card.replaceChildren(el("code", label), el("p", "Reading declaration…", "hint"))
    }
    if (!card.parentNode) cards.append(card)
    return { card, expanded }
  })

  function render(index, entry, number) {
    const { card, expanded } = slots[index]
    entries.set(index, entry)
    if (!entry) {
      card.style.minHeight = ""
      card.replaceChildren(
        el("code", labels[index]),
        el("p", "Could not load this declaration.", "bad"),
      )
      return
    }
    const jump = (n) => openSteps(index, n)
    const section = renderCard(card, entry, number, hint, jump, expanded)
    if (!section || status !== "checked") card.style.minHeight = ""
    slots[index].section = section
    return section
  }
  function request(type, index) {
    const controller = type === "entry" ? new AbortController() : undefined
    void read(type, index, controller?.signal ?? signal)
    return controller
  }
  async function read(type, index, active) {
    const item = await getEntry(index, type === "entry" ? "" : "/paper", active).catch(() => null)
    // An interrupted entry may already have a new request for this same index.
    if (active.aborted) return
    if (type === "entry") {
      queue.entry(index, item)
      if (!proof.hidden && picker.selectedIndex === index) void loadSteps()
      return
    }
    if (!queue.paper(index)) return
    const { card, section } = slots[index]
    if (item) renderManuscript(section, entries.get(index), item, (n) => openSteps(index, n))
    else section.replaceChildren(el("p", "Could not load this proof.", "bad"))
    card.style.minHeight = ""
  }
  const cursor = proof.hidden ? undefined : picker.selectedIndex
  queue = cardQueue(main, cards, { ...snapshot, cursor }, request, render)
}

const reasons = new Map(
  Object.entries({
    constructor: "Apply a constructor and prove each resulting goal.",
    rfl: "Both sides are equal by definition.",
    simp: "Simplify the goal or hypotheses.",
    simpa: "Simplify the goal and match it against the given proof.",
    dsimp: "Simplify by unfolding definitions.",
    by_cases: "Consider the cases where the proposition holds and where it does not.",
    by_contra: "Assume the negation and derive a contradiction.",
    refine: "Supply a partial proof and solve the remaining goals.",
    have: "Establish an intermediate result.",
    obtain: "Extract a witness or the parts of a hypothesis.",
    induction: "Prove the result by induction.",
    cases: "Consider each case separately.",
    ring: "Normalize the polynomial expressions.",
    linarith: "Combine the linear equalities and inequalities.",
    norm_num: "Evaluate the numerical expressions.",
    sorry: "This step is incomplete.",
    admit: "This step is incomplete.",
  }),
)
const references = new Map(
  Object.entries({
    coneProjection_sub_eq_iff: "the projection criterion for closed convex cones",
    innerDual_secondOrderCone: "self-duality of the second-order cone",
    mem_secondOrderCone: "the definition of the second-order cone",
    coneProjection_eq_iff: "the definition of a nearest point",
    coneProjection_eq_iff_inner_le_zero: "the variational characterization of projection",
    "ProperCone.ext": "extensionality of cones",
  }),
)
function explain(text) {
  const [tactic, ...args] = text.split(/\s+/)
  const rest = args.join(" ")
  if (["rw", "rwa", "simp_rw"].includes(tactic)) {
    const names = rest
      .match(/^\[(.*?)\]/)?.[1]
      .split(/,\s*/)
      .map((s) => references.get(s) || s)
    return `Rewrite the ${rest.includes(" at ") ? "hypothesis" : "goal"} using ${names?.join(", then ") || rest}.`
  }
  if (["intro", "intros", "rintro"].includes(tactic))
    return `Introduce ${rest || "variables and hypotheses"}.`
  if (tactic === "apply" && args[0])
    return `Apply ${references.get(args[0]) || args[0]} and prove its premises.`
  if (tactic === "exact") return "Use the given proof term to close the goal."
  return reasons.get(tactic)
}

function navigate(n) {
  step = n
  void loadSteps(true)
}
async function loadSteps(focus = false) {
  const id = ++stepRequest
  const index = picker.selectedIndex
  proof.replaceChildren(el("p", "Reading declaration…", "hint"))
  queue.focus(index)
  if (!entries.has(index)) return
  const entry = entries.get(index)
  if (!entry) {
    proof.replaceChildren(el("p", "Could not load this declaration.", "bad"))
    return
  }
  const view = el("div", "", "step-view")
  const backToPaper = el("button", "← Back to Paper", "back")
  backToPaper.onclick = openPaper
  proof.replaceChildren(heading(entry), view, sources(entry), backToPaper)
  step = Math.max(0, Math.min(step, entry.steps.length - 1))
  if (!entry.steps.length) {
    view.append(
      statement(entry),
      el("p", "This declaration has no tactic proof to step through.", "hint"),
    )
    if (entry.body) view.append(el("pre", entry.body))
    return
  }
  const controls = el("div", "", "steps")
  const back = el("button", "←")
  const next = el("button", "→")
  const choice = el("select")
  back.ariaLabel = "Previous step"
  next.ariaLabel = "Next step"
  choice.ariaLabel = "Proof step"
  for (const [i, s] of entry.steps.entries())
    choice.add(new Option(`${i + 1}/${entry.steps.length} · L${s.start.line + 1}  ${s.text}`, i))
  choice.selectedIndex = step
  choice.onchange = () => navigate(choice.selectedIndex)
  back.disabled = step === 0
  next.disabled = step === entry.steps.length - 1
  back.onclick = () => navigate(step - 1)
  next.onclick = () => navigate(step + 1)
  controls.append(back, choice, next)
  const s = entry.steps[step]
  view.append(controls, el("pre", s.text))
  if (focus) choice.focus({ preventScroll: true })
  const explanation = explain(s.text)
  if (explanation) view.append(el("p", explanation, "hint"))
  if (snapshot.status !== "checked") {
    view.append(el("p", proofHint(snapshot.status, snapshot.checkHint)))
    return
  }
  const loading = el("p", "Reading goals from Lean…")
  view.append(loading)
  try {
    const { before, after } = await getEntry(index, `/${step}`)
    if (id === stepRequest)
      loading.replaceWith(goalState("Before", before), goalState("After", after))
  } catch {
    if (id === stepRequest) loading.textContent = "Could not load the goals."
  }
}

function showMode() {
  for (const button of document.querySelectorAll("nav button")) {
    button.setAttribute("aria-pressed", button.dataset.mode === mode)
  }
  const empty = !snapshot?.labels.length
  $("#empty").hidden = !empty
  cards.hidden = empty || mode !== "paper"
  picker.hidden = proof.hidden = empty || mode !== "proof"
}
function remember() {
  if (snapshot?.watching) declarations.set(snapshot.name, picker.value)
}
function openSteps(index, n = 0) {
  const card = cards.children[index]
  if (card) {
    returnTo = {
      index,
      offset: card.getBoundingClientRect().top - main.getBoundingClientRect().top,
    }
    picker.selectedIndex = index
    remember()
  }
  mode = "proof"
  step = n
  showMode()
  main.scrollTop = 0
  if (!proof.hidden) {
    void loadSteps()
    picker.focus({ preventScroll: true })
  }
}
function openPaper() {
  if (mode === "paper") return
  const index = picker.selectedIndex
  mode = "paper"
  stepRequest++
  queue?.focus(undefined)
  showMode()
  const card = cards.children[index]
  if (!card) return
  if (!index && !returnTo) {
    main.scrollTop = 0
    return
  }
  const offset = index === returnTo?.index ? returnTo.offset : 16
  main.scrollTop += card.getBoundingClientRect().top - main.getBoundingClientRect().top - offset
}
$('button[data-mode="paper"]').onclick = openPaper
$('button[data-mode="proof"]').onclick = () => {
  if (mode === "proof") return
  const top = main.getBoundingClientRect().top
  const visible = [...cards.children].findIndex(
    (card) => card.getBoundingClientRect().bottom > top + 48,
  )
  openSteps(Math.max(0, visible))
}
picker.onchange = () => {
  step = 0
  remember()
  void loadSteps()
}

function update(data) {
  if (snapshot && data.version < snapshot.version) return
  cancelReads()
  if (!snapshot && data.followLabel) {
    for (const label of document.querySelectorAll("[data-follow-label]"))
      label.textContent = data.followLabel
  }
  const same = snapshot?.name === data.name && snapshot.watching === data.watching
  const changed = !same || snapshot.version !== data.version
  const previous = picker.selectedIndex
  const selected = same ? picker.value : data.watching && declarations.get(data.name)
  const added = same && data.labels.length > snapshot.labels.length
  snapshot = data
  if (changed) proof.replaceChildren()
  if (!same) {
    returnTo = undefined
    cards.replaceChildren()
    main.scrollTop = 0
    showSelection(data.watching ? data.name : null)
  }
  const waiting = !data.watching && data.status === "idle"
  $("#toolbar").hidden = waiting
  $("#empty h2").textContent = waiting ? "Choose a Lean file" : "No declarations to preview"
  for (const p of document.querySelectorAll("#empty p")) p.hidden = !waiting
  const split = data.name.lastIndexOf("/") + 1
  $("#path").replaceChildren(data.name.slice(0, split), el("strong", data.name.slice(split)))
  $("#path").title = data.name
  $("#count").textContent = data.labels.length
    ? `${data.labels.length} declaration${data.labels.length === 1 ? "" : "s"}`
    : ""
  const diagnostics = $("#diagnostics")
  const status = $("#status")
  const errors = data.diagnostics.filter((d) => d.severity === 1).length
  const warnings = data.diagnostics.filter((d) => d.severity === 2).length
  diagnostics.replaceChildren()
  status.className =
    errors || data.error ? "bad" : warnings ? "warn" : data.status === "checked" ? "ok" : ""
  const count = (n, noun) => `Lean · ${n} ${noun}${n === 1 ? "" : "s"}`
  status.textContent =
    {
      preview: "Preview only · Unchecked",
      checking: "Checking with Lean…",
      unavailable: "Check unavailable",
      checked: errors
        ? count(errors, "error")
        : warnings
          ? count(warnings, "warning")
          : "Lean · No errors",
    }[data.status] || ""
  if (data.error) diagnostics.append(el("pre", data.error, "bad"))
  if (data.diagnostics.length) {
    const list = details(
      `Lean messages (${data.diagnostics.length})`,
      data.diagnostics.map((d) => `L${d.line + 1}  ${d.message}`).join("\n\n"),
    )
    list.className = status.className
    diagnostics.append(list)
  }
  picker.replaceChildren(...data.labels.map((name) => new Option(name, name)))
  if (added && data.status === "preview") picker.selectedIndex = data.labels.length - 1
  else if (same && data.labels[previous] === selected) picker.selectedIndex = previous
  else if (selected && data.labels.includes(selected)) picker.value = selected
  if (!same || selected !== picker.value) step = 0
  showMode()
  loadCards(changed)
  if (!proof.hidden) void loadSteps()
}
const events = new EventSource("events")
const live = $("#live")
events.onmessage = (event) => {
  live.className = "online"
  live.textContent = "Live"
  update(JSON.parse(event.data))
}
events.onerror = () => {
  live.className = ""
  live.textContent = "Reconnecting…"
}
events.addEventListener("stop", () => {
  events.close()
  cancelReads()
  live.className = ""
  live.textContent = "Stopped"
})

const kinds = new Map(
  Object.entries({
    theorem: "Theorem",
    lemma: "Lemma",
    def: "Definition",
    abbrev: "Abbreviation",
    structure: "Structure",
    class: "Class",
    example: "Example",
    axiom: "Axiom",
    expr: "Expression",
    def_wanted: "Definition needed",
    proof_wanted: "Proof needed",
  }),
)

export function el(tag, text, cls) {
  const node = document.createElement(tag)
  if (text) node.textContent = text
  if (cls) node.className = cls
  return node
}
export function math(tex, display = false) {
  const node = el(display ? "div" : "span", "", display ? "equation" : "")
  try {
    if (!tex?.trim()) throw Error("Empty formula")
    katex.render(tex, node, {
      displayMode: display,
      throwOnError: true,
      trust: false,
      strict: "ignore",
      maxSize: 20,
    })
  } catch {
    node.replaceChildren(el("code", tex?.trim() || "Formula unavailable."))
  }
  return node
}
export function details(title, text) {
  const node = el("details")
  node.append(el("summary", title), el("pre", text))
  return node
}

export function goalState(label, goals) {
  const box = el("section", "", "state")
  box.append(el("h3", label))
  if (!goals) box.append(el("p", "Lean returned no goal information at this position."))
  else if (!goals.length) box.append(el("p", "No goals remain in this branch."))
  else {
    for (const goal of goals)
      box.append(goal.display ? math(goal.display, true) : el("pre", goal.target))
    box.append(details("Hypotheses and full goals", goals.map((goal) => goal.raw).join("\n\n")))
  }
  return box
}

export function statement(entry) {
  return entry.display ? math(entry.display, true) : el("pre", entry.signature || entry.code)
}
function paperBody(entry) {
  const view = el("div", "", "paper")
  if (entry.paragraphs) {
    if (entry.paragraphs.length) renderBlocks(view, entry.paragraphs, entry)
    else view.append(el("p", "The declaration text is unavailable.", "gap"))
    return view
  }
  if (entry.doc) view.append(el("p", entry.doc))
  if (entry.assumptions.length) {
    const intro = el("p", "Let ")
    entry.assumptions.forEach((a, i, all) => {
      if (i) intro.append(i === all.length - 1 ? " and " : ", ")
      intro.append(math(a))
    })
    intro.append(".")
    view.append(intro)
  }
  if (entry.display?.includes("K_{") && entry.signature.includes("secondOrderCone")) {
    const note = el("p", "Define the second-order cone by ")
    note.append(math("K_{E} = \\{(t,u)\\in\\mathbb R\\times E\\mid \\lVert u\\rVert\\le t\\}"), ".")
    view.append(note)
  }
  if (entry.display?.includes("\\Pi_{")) {
    const note = el("p", "Let ")
    note.append(math("\\Pi_{K}"), " denote the metric projection onto ", math("K"), ".")
    view.append(note)
  }
  view.append(statement(entry))
  return view
}

export function heading(entry, number) {
  const title = el("div", "", "meta row")
  const kind = kinds.get(entry.kind) || entry.kind
  title.append(
    el("h2", number ? `${kind} ${number}` : kind),
    el("span", `L${entry.position.line + 1}`, "line"),
  )
  if (entry.name) title.append(el("code", entry.name))
  return title
}

export function sources(entry) {
  const group = el("div", "", "sources")
  group.append(details("Lean source", entry.code))
  if (entry.hover) group.append(details("Inferred type", entry.hover))
  return group
}

function latexPanel(tex) {
  const panel = el("div", "", "latex-panel")
  const copy = el("button", "Copy LaTeX", "minimalist-primary")
  const raw = el("pre", tex)
  copy.onclick = async () => {
    try {
      await navigator.clipboard.writeText(tex)
      copy.textContent = "Copied"
    } catch {
      window.getSelection()?.selectAllChildren(raw)
      copy.textContent = "Select and copy manually"
    }
  }
  panel.append(raw, copy)
  return panel
}

export function proofHint(status, checkHint = "Check this snippet only if you trust it.") {
  if (status === "preview") return `Unchecked. ${checkHint}`
  if (status === "checking") return "Checking the proof with Lean…"
  if (status === "unavailable") return "Lean is unavailable. The proof has not been checked."
  return ""
}

export function cardState(card) {
  return {
    latex: !!card.querySelector(".latex-panel:not([hidden])"),
    sources: [...card.querySelectorAll(".sources details")].map((node) => node.open),
  }
}

export function renderCard(card, entry, number, hint, showSteps, expanded = cardState(card)) {
  const title = heading(entry, number)
  const actions = el("div", "", "actions row")
  const body = paperBody(entry)
  const source = sources(entry)
  for (const [i, d] of source.querySelectorAll("details").entries()) {
    d.open = !!expanded.sources[i]
  }
  title.append(actions)
  if (entry.display) {
    const button = el("button", "LaTeX", "latex")
    const panel = latexPanel(entry.display)
    panel.hidden = !expanded.latex
    button.setAttribute("aria-expanded", String(!panel.hidden))
    button.onclick = () => {
      panel.hidden = !panel.hidden
      button.setAttribute("aria-expanded", String(!panel.hidden))
    }
    actions.append(button)
    card.replaceChildren(title, panel, body, source)
  } else {
    card.replaceChildren(title, body, source)
  }
  const hasProof = ["theorem", "lemma", "example"].includes(entry.kind)
  if (hasProof || entry.steps.length) {
    const jump = el("button", "Steps →", "show-steps")
    jump.onclick = () => showSteps(0)
    actions.append(jump)
  }
  if (!hasProof) return
  const section = el("section", "", "manuscript")
  section.append(el("p", hint || "Reading the proof from Lean…", "hint"))
  body.append(section)
  return section
}

function renderBlocks(view, blocks, entry, showSteps) {
  let gap = false
  for (const block of blocks) {
    if (block.paragraph?.some((run) => typeof run !== "string" || run.trim())) {
      const line = el("p")
      for (const run of block.paragraph) line.append(typeof run === "string" ? run : math(run.math))
      view.append(line)
    } else if ("display" in block) view.append(math(block.display, true))
    else {
      if (gap && showSteps) continue
      const subject = showSteps ? "argument" : "declaration"
      const line = block.missing ?? entry.position.line + 1
      const message = el("p", `The preview cannot explain the ${subject} at line ${line}.`, "gap")
      if (showSteps) {
        const index = entry.steps.findIndex(
          (s) => s.start.line + 1 === block.missing && s.start.character === block.character,
        )
        if (index >= 0) {
          const jump = el("button", "View step →")
          jump.onclick = () => showSteps(index)
          message.append(jump)
        }
      }
      view.append(message)
    }
    gap = !!block.missing
  }
}

export function renderManuscript(section, entry, { blocks, reason }, showSteps) {
  if (!blocks.length) {
    const hint =
      reason || "The preview could not trace this proof. See Proof Steps or the Lean source."
    section.replaceChildren(el("p", hint, "hint"))
    return
  }
  section.replaceChildren(el("b", "Proof."))
  renderBlocks(section, blocks, entry, showSteps)
  // Check the whole paper body, including the declaration, for gaps or fallback markup.
  if (reason) section.append(el("p", reason, "hint"))
  else if (!(section.parentElement ?? section).querySelector(".gap, code, pre")) {
    section.append(el("span", "□", "qed"))
  }
}

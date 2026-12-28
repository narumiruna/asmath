const $ = (selector) => document.querySelector(selector)
const sidebar = $("#browser")
const tree = $("#tree")
const toggle = $("#files")
const follow = $("#follow")
const refresh = $("#refresh")
const error = $("#files-error")
const narrow = matchMedia("(max-width: 760px)")
const files = new Map()
let selected
let request = 0

function showFiles(show, focus = false) {
  const overlay = show && narrow.matches
  sidebar.hidden = !show
  $("#shade").hidden = !overlay
  $("main").inert = overlay
  toggle.setAttribute("aria-expanded", String(show))
  if (focus) (show ? $("#close") : toggle).focus({ preventScroll: true })
  if (show) highlight()
}
toggle.onclick = () => showFiles(sidebar.hidden, true)
$("#shade").onclick = $("#close").onclick = () => showFiles(false, true)
document.addEventListener("keydown", (event) => {
  if (
    event.key === "Escape" &&
    !sidebar.hidden &&
    (narrow.matches || sidebar.contains(event.target))
  ) {
    showFiles(false, true)
  }
})
$("nav").addEventListener("click", () => {
  if (narrow.matches) showFiles(false)
})
narrow.onchange = () => showFiles(!narrow.matches)
showFiles(!narrow.matches)

function folder(entries, prefix, expanded) {
  const list = document.createElement("ul")
  for (const { name, children } of entries) {
    const path = prefix + name
    const item = document.createElement("li")
    if (children) {
      const group = document.createElement("details")
      group.dataset.folder = path
      group.open = expanded.has(path)
      const heading = document.createElement("summary")
      heading.append(toggle.querySelector("svg").cloneNode(true), name)
      group.append(heading, folder(children, path + "/", expanded))
      item.append(group)
    } else {
      const button = document.createElement("button")
      button.className = "minimalist-choice"
      button.setAttribute("aria-pressed", "false")
      button.title = path
      const label = document.createElement("span")
      for (const word of name.split(/(?<=[a-z])(?=[A-Z])|(?=\.lean$)/)) {
        if (label.hasChildNodes()) label.append(document.createElement("wbr"))
        label.append(word)
      }
      button.append($('[data-mode="paper"] svg').cloneNode(true), label)
      files.set(path, button)
      item.append(button)
    }
    list.append(item)
  }
  return list
}

function highlight() {
  const current = sidebar.querySelector("[aria-current]")
  current?.removeAttribute("aria-current")
  current?.setAttribute("aria-pressed", "false")
  const button = selected ? files.get(selected) : follow
  if (!button) return
  button.setAttribute("aria-current", "page")
  button.setAttribute("aria-pressed", "true")
  for (let group = button.closest("details"); group; group = group.parentElement.closest("details"))
    group.open = true
  button.scrollIntoView({ block: "nearest" })
}

async function loadFiles() {
  if (refresh.disabled) return
  refresh.disabled = true
  error.textContent = ""
  try {
    const response = await fetch("files")
    if (!response.ok) throw Error()
    const entries = await response.json()
    const expanded = new Set(
      [...tree.querySelectorAll("details[open]")].map((el) => el.dataset.folder),
    )
    files.clear()
    tree.replaceChildren(entries.length ? folder(entries, "", expanded) : "No Lean files found.")
    highlight()
  } catch {
    if (!files.size) tree.replaceChildren()
    error.textContent = "Could not list files. Try refreshing Files."
  } finally {
    refresh.disabled = false
  }
}
export function setupFiles(open) {
  refresh.onclick = loadFiles
  void loadFiles()
  sidebar.addEventListener("click", async (event) => {
    const button = event.target.closest(".minimalist-choice")
    if (!button) return
    const path = button === follow ? null : button.title
    const id = ++request
    error.textContent = ""
    try {
      await open(path)
      if (id === request && narrow.matches) showFiles(false, true)
    } catch {
      if (id === request)
        error.textContent = path
          ? "Could not open this file. Try refreshing Files."
          : "Could not follow the source. Check the connection."
    }
  })
}

export function showSelection(path) {
  if (path === selected) return
  selected = path
  highlight()
  if (path && !files.has(path)) void loadFiles()
}

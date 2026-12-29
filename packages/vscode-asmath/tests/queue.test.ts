import assert from "node:assert/strict"
import test from "node:test"
import type { Snapshot } from "../src/protocol.ts"
import { preview } from "./queueDom.ts"

const state: Snapshot = {
  type: "state",
  revision: 1,
  status: "checking",
  name: "A.lean",
  diagnostics: [],
  error: "",
  labels: Array.from({ length: 24 }, (_, i) => `example${i}`),
  numbers: Array.from({ length: 24 }, (_, i) => Math.floor(i / 2) + 1),
  cursor: 17,
  changedIndex: 18,
}
const entry = {
  kind: "theorem",
  hasProof: true,
  position: { line: 4 },
  code: "example : True := by trivial",
  display: "\\top",
  paragraphs: [{ paragraph: ["Updated statement."] }],
  steps: [{ text: "trivial", start: { line: 4, character: 20 } }],
}
const paper = { blocks: [{ paragraph: ["Updated proof."] }] }
const value = {
  kind: "example",
  hasProof: false,
  position: { line: 0 },
  code: "example : Nat := 7",
  signature: "example : Nat",
  assumptions: [],
  display: "\\mathbb{N}",
  body: "7",
  steps: [],
}

for (const client of ["browser", "webview"] as const) {
  test(`${client}: edits, cursor and viewport take priority without waiting for earlier replies`, async (t) => {
    const view = await preview(client)
    const { main, cards, requests, send, reply, proof, steps, picker } = view
    const webview = client === "webview"
    const pending = (type: string) => requests.filter((q) => q.type === type).map((q) => q.index)
    const query = (type: string, index: number) => {
      const request = requests.find((q) => q.type === type && q.index === index)
      assert.ok(request, `${type} ${index} is pending`)
      return request
    }
    send(state)
    assert.deepEqual(pending("entry"), webview ? [17, 18, 0, 1] : [18, 0, 1, 2])
    main.scrollTop = 1200
    main.dispatchEvent(new Event("scroll"))
    await reply(query("entry", 18), entry)
    assert.equal(pending("entry").at(-1), 12)
    assert.deepEqual(pending("paper"), [])
    assert.match(cards.children[18].textContent, /Theorem 10.*Updated statement/)
    const stale = requests.splice(0)
    send({ ...state, revision: webview ? 2 : 1, status: "checked" })
    assert.equal(main.scrollTop, 1200)
    assert.deepEqual(pending("entry"), webview ? [17, 18, 12, 13] : [18, 12, 13, 0])
    if (webview) {
      send({ type: "cursor", revision: 2, cursor: 15 })
      assert.deepEqual(pending("entry"), [17, 18, 12, 13])
    }
    await reply(query("entry", 12), entry)
    await reply(query("entry", 13), entry)
    assert.deepEqual(pending("paper"), [12])
    const target = webview ? 15 : 18
    await reply(query("entry", target), entry)
    assert.deepEqual(pending("paper"), [12, target])
    await reply(query("paper", target), paper)
    const card = cards.children[target]
    assert.match(card.textContent, /Updated proof\.□/)
    assert.equal(pending("entry").length, 4)
    assert.equal(cards.children[1].querySelector("h2"), undefined)
    card.querySelector(".latex").onclick?.()
    const panel = card.querySelector(".latex-panel")
    assert.equal(panel.hidden, false)
    let copied = ""
    Object.defineProperty(navigator, "clipboard", {
      configurable: true,
      value: {
        writeText: async (tex: string) => {
          copied = tex
        },
      },
    })
    await panel.querySelector("button").onclick?.()
    assert.equal(copied, entry.display)
    card.querySelector(".show-steps").onclick?.()
    assert.equal(proof.hidden, false)
    await reply(query("goals", target), { before: [], after: [] })
    assert.match(proof.textContent, /No goals remain/)
    proof.querySelector(".back").onclick?.()
    assert.equal(proof.hidden, true)
    assert.equal(main.scrollTop, 1200)
    await reply(query("paper", 12), { blocks: [], reason: "Incomplete." })
    assert.match(cards.children[12].textContent, /Incomplete\./)
    assert.doesNotMatch(cards.children[12].textContent, /□/)
    if (webview) send({ type: "invalidate", revision: 3 })
    stale.push(...requests.splice(0))
    send({ ...state, revision: 4, status: "checked", changedIndex: 13 })
    assert.doesNotMatch(cards.textContent, /Updated proof|□/)
    await reply(query("entry", 13), entry)
    const current = query("paper", 13)
    for (const q of stale) await reply(q, q.type === "entry" ? null : paper)
    assert.doesNotMatch(cards.textContent, /Could not|Updated proof|□/)
    await reply(current, paper)
    assert.match(cards.children[13].textContent, /Updated proof\.□/)
    const late = requests.splice(0)
    send({ ...state, name: "B.lean", revision: 5, labels: ["x", "y"], numbers: undefined })
    assert.equal(main.scrollTop, 0)
    await reply(query("entry", 1), entry)
    await reply(query("entry", 0), entry)
    assert.equal(cards.children[1].querySelector("h2").textContent, "Theorem 2")
    for (const q of late) await reply(q, null)
    assert.doesNotMatch(cards.textContent, /Could not|Updated proof|□/)
    assert.deepEqual(requests, [])

    await t.test("Steps shows the body of a data example without requesting a proof", async () => {
      send({ ...state, revision: 6, status: "checked", labels: ["example"], cursor: 0 })
      await reply(query("entry", 0), value)
      const card = cards.children[0]
      assert.equal(card.querySelector(".manuscript"), undefined)
      if (webview) assert.equal(card.querySelector(".sources"), undefined)
      for (const button of [card.querySelector(".show-steps"), steps]) {
        assert.ok(button && !button.disabled)
        button.onclick?.()
        assert.equal(proof.hidden, false)
        assert.equal(proof.querySelector("pre").textContent, value.body)
        proof.querySelector(".back").onclick?.()
        assert.equal(proof.hidden, true)
      }
      assert.deepEqual(requests, [])
    })

    if (webview) return
    await t.test("explicit navigation interrupts and requeues a background read", async () => {
      send({
        ...state,
        revision: 7,
        status: "checked",
        labels: state.labels.slice(0, 20),
        changedIndex: undefined,
      })
      assert.deepEqual(pending("entry"), [0, 1, 2, 3])
      steps.onclick?.()
      picker.selectedIndex = 15
      picker.onchange?.()
      const selected = query("entry", 15)
      const interrupted = requests.find((q) => q.signal?.aborted)
      assert.ok(interrupted && interrupted.index >= 2)
      assert.equal(requests.filter((q) => q.signal?.aborted).length, 1)
      await reply(selected, value)
      assert.equal(proof.querySelector("pre").textContent, value.body)

      // Select the requeued card while its cancelled fetch can still reply.
      picker.selectedIndex = interrupted.index
      picker.onchange?.()
      const retry = requests.find((q) => q.index === interrupted.index && !q.signal?.aborted)
      assert.ok(retry)
      await reply(interrupted, null)
      assert.match(proof.textContent, /Reading declaration/)
      assert.match(cards.children[retry.index].textContent, /Reading declaration/)
      await reply(retry, { ...value, code: "example : Nat := 42", body: "42" })
      for (let i = 0; requests.length && i < cards.children.length; i++)
        await reply(requests[0], value)
      assert.deepEqual(requests, [])
      assert.equal(cards.querySelectorAll("h2").length, 20)
      assert.equal(proof.querySelector("pre").textContent, "42")
      assert.equal(view.peakEntries, 4)
    })
  })
}

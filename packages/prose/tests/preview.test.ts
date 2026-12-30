import assert from "node:assert/strict"
import test from "node:test"
import { createPreview } from "@narumitw/prose"

test("the public preview API serves unchecked snippets without a host", async (t) => {
  const preview = createPreview(process.cwd())
  t.after(() => preview.close())
  preview.update({ name: "Example", code: "theorem identity : 1 = 1 := by rfl" })
  const url = await preview.open()
  assert.ok(url)
  assert.match(await (await fetch(url)).text(), /<title>Prose<\/title>/)
  const events = await fetch(`${url}events`, { signal: AbortSignal.timeout(5000) })
  assert.ok(events.body)
  const reader = events.body.pipeThrough(new TextDecoderStream()).getReader()
  let frame = ""
  while (!frame.includes("\n\n")) {
    const { done, value } = await reader.read()
    assert.ok(!done)
    frame += value
  }
  await reader.cancel()
  const state = JSON.parse(frame.slice("data: ".length))
  assert.equal(state.status, "preview")
  assert.deepEqual(state.labels, ["identity"])
  const entry = await (await fetch(`${url}entry/${state.version}/0`)).json()
  assert.equal(entry.display, "1 = 1")
})

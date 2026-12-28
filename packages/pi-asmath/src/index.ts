import type {
  ExtensionAPI,
  ExtensionContext,
  MessageUpdateEvent,
} from "@earendil-works/pi-coding-agent"
import { createPreview, leanBlock, type PreviewSource } from "asmath"

const followLabel = "Follow Pi"
type Message = MessageUpdateEvent["message"]

function snippet(message: Message): PreviewSource | undefined {
  if (message.role !== "assistant") return
  for (const block of message.content.toReversed()) {
    if (block.type === "text") {
      const code = leanBlock(block.text)
      if (code !== undefined) return { name: "Pi · Lean", code }
    }
    if (block.type === "toolCall" && block.name === "write") {
      const { path, content } = block.arguments
      if (typeof path === "string" && path.endsWith(".lean") && typeof content === "string") {
        return { name: path, code: content }
      }
    }
  }
}

function branchSource(ctx: ExtensionContext): PreviewSource {
  for (const entry of ctx.sessionManager.getBranch().toReversed()) {
    if (entry.type !== "message") continue
    const source = snippet(entry.message)
    if (source) return source
  }
  return { name: "Pi · Lean", code: "" }
}

export default function (pi: ExtensionAPI) {
  let preview: ReturnType<typeof createPreview> | undefined
  let pending: NodeJS.Timeout | undefined
  let latest: Message | undefined

  function resetStream() {
    clearTimeout(pending)
    pending = undefined
    latest = undefined
  }
  function stop() {
    resetStream()
    preview?.close()
    preview = undefined
  }
  pi.on("session_shutdown", stop)

  pi.registerCommand("asmath", {
    description:
      "Preview Lean locally: browse Files or follow Pi. Optional: <file.lean>, check, stop.",
    async handler(args, ctx) {
      const input = args.trim()
      if (input === "stop") {
        stop()
        ctx.ui.setStatus("asmath", undefined)
        ctx.ui.notify("AsMath stopped.", "info")
        return
      }
      if (input === "check") {
        if (!preview?.check())
          ctx.ui.notify("Open a file or snippet with /asmath first.", "warning")
        return
      }
      try {
        preview ??= createPreview(ctx.cwd, {
          followLabel,
          checkHint: "Run /asmath check in Pi only if you trust this snippet.",
          initialSource: () => branchSource(ctx),
          onSelect: (name) => ctx.ui.setStatus("asmath", `π · ${name ?? followLabel}`),
        })
        const url = await preview.open(input ? input.replace(/^@/, "") : undefined)
        if (url)
          ctx.ui.notify(
            `AsMath · ${input ? "Lean checks on save" : "Browse Files or follow Pi"}\n${url}`,
            "info",
          )
      } catch (error) {
        ctx.ui.notify(`AsMath: ${error}`, "error")
      }
    },
  })

  pi.on("session_tree", (_event, ctx) => {
    if (!preview) return
    resetStream()
    preview.update(branchSource(ctx))
  })
  function onMessage({ message }: { message: Message }) {
    if (!preview || message.role !== "assistant") return
    latest = message
    pending ??= setTimeout(() => {
      pending = undefined
      const source = latest && snippet(latest)
      latest = undefined
      if (source) preview?.update(source)
    }, 80)
  }
  pi.on("message_update", onMessage)
  pi.on("message_end", onMessage)
  pi.on("tool_result", (event) => {
    if (!preview || event.isError || !["edit", "write"].includes(event.toolName)) return
    const path = event.input.path
    if (typeof path !== "string" || !path.endsWith(".lean")) return
    resetStream()
    // Ignore non-project files and failed reads in follow mode.
    void preview.updateFile(path).catch(() => {})
  })
}

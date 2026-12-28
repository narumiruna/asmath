import type { ExtensionAPI, ExtensionContext, MessageUpdateEvent } from "@earendil-works/pi-coding-agent";
import { readFile } from "node:fs/promises";
import { projectFile, watchProjectFile } from "./project.ts";
import { leanBlock } from "./source.ts";
import type { PreviewSource, startPreview } from "./preview.ts";

type Message = MessageUpdateEvent["message"];
function snippet(message: Message) {
  if (message.role !== "assistant") return;
  for (const block of [...message.content].reverse()) {
    if (block.type === "text") {
      const code = leanBlock(block.text);
      if (code !== undefined) return { name: "Pi · Lean", code };
    }
    if (block.type === "toolCall" && block.name === "write") {
      const { path, content } = block.arguments;
      if (typeof path === "string" && path.endsWith(".lean") && typeof content === "string") {
        return { name: path, code: content };
      }
    }
  }
}

function branchSource(ctx: ExtensionContext): PreviewSource {
  for (const entry of ctx.sessionManager.getBranch().toReversed()) {
    if (entry.type !== "message") continue;
    const block = snippet(entry.message);
    if (block) return block;
  }
  return { name: "Pi · Lean", code: "" };
}

export default function (pi: ExtensionAPI) {
  let preview: Awaited<ReturnType<typeof startPreview>> | undefined;
  let unpin: (() => void) | undefined;
  let pending: NodeJS.Timeout | undefined;
  let latest: Message | undefined;
  let followed: PreviewSource | undefined;
  let generation = 0, selection = 0;

  function resetStream() {
    generation++;
    clearTimeout(pending);
    pending = undefined;
    latest = undefined;
  }
  function stop() {
    selection++;
    resetStream();
    unpin?.();
    unpin = undefined;
    followed = undefined;
    preview?.close();
    preview = undefined;
  }
  pi.on("session_shutdown", stop);

  // Remember Pi's latest source even while the reader has a file pinned.
  function updatePi(source: PreviewSource) {
    followed = source;
    if (!unpin) preview?.show(source);
  }
  pi.on("session_tree", (_event, ctx) => {
    if (!preview) return;
    resetStream();
    updatePi(branchSource(ctx));
  });

  async function select(ctx: ExtensionContext, input?: string, fromTree = false) {
    const id = ++selection;
    const file = input === undefined ? undefined : await projectFile(ctx.cwd, input, fromTree);
    if (id !== selection) return;
    if (!preview) {
      const server = await (await import("./preview.ts")).startPreview(ctx.cwd, path => select(ctx, path, true));
      if (id !== selection) return server.close();
      preview = server;
    }
    unpin?.();
    if (file) {
      const watcher = watchProjectFile(file, (code, error) => preview?.show({ ...file, code, error, watching: true }));
      unpin = watcher.stop;
      await watcher.ready;
      if (id !== selection) return;
    } else {
      unpin = undefined;
      followed ??= branchSource(ctx);
      preview.show(followed);
    }
    ctx.ui.setStatus("lean-preview", file ? `π · ${file.name}` : "π · Follow Pi");
    if (!fromTree) ctx.ui.notify(`Lean Preview · ${file ? "Lean checks on save" : "Browse Files or follow Pi"}\n${preview.url}`, "info");
  }

  pi.registerCommand("lean-preview", {
    description: "Preview Lean locally: browse Files or follow Pi. Optional: <file.lean>, check, stop.",
    async handler(args, ctx) {
      const input = args.trim();
      if (input === "stop") {
        stop();
        ctx.ui.setStatus("lean-preview", undefined);
        ctx.ui.notify("Lean Preview stopped.", "info");
        return;
      }
      if (input === "check") {
        if (!preview?.check()) ctx.ui.notify("Open a file or snippet with /lean-preview first.", "warning");
        return;
      }
      try {
        await select(ctx, input ? input.replace(/^@/, "") : undefined);
      } catch (error) {
        const reason = String(error);
        const help = /Cannot find (module|package)/.test(reason) ? "\nRun npm ci --ignore-scripts in the pi-lean-preview directory." : "";
        ctx.ui.notify(`Lean Preview: ${reason}${help}`, "error");
      }
    },
  });

  function onMessage({ message }: { message: Message }) {
    if (!preview || message.role !== "assistant") return;
    latest = message;
    pending ??= setTimeout(() => {
      pending = undefined;
      const block = latest && snippet(latest);
      latest = undefined;
      if (block) {
        generation++;
        updatePi(block);
      }
    }, 80);
  }
  pi.on("message_update", onMessage);
  pi.on("message_end", onMessage);
  pi.on("tool_result", (event, ctx) => {
    if (!preview || event.isError || !["edit", "write"].includes(event.toolName)) return;
    const input = event.input.path;
    if (typeof input !== "string" || !input.endsWith(".lean")) return;
    resetStream();
    const id = generation;
    void projectFile(ctx.cwd, input).then(async ({ path, name }) => {
      const code = await readFile(path, "utf8");
      if (generation === id) updatePi({ name, code, path });
    }).catch(() => {}); // Ignore non-project files and failed reads in follow mode.
  });
}

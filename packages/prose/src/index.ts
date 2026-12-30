import { readFile } from "node:fs/promises"
import type { PreviewSource } from "./document.ts"
import type { startServer } from "./preview.ts"
import { projectFile, watchProjectFile } from "./project.ts"

export type { PreviewSource } from "./document.ts"
export { leanBlock } from "./source.ts"

type PreviewOptions = {
  followLabel?: string
  checkHint?: string
  initialSource?: () => PreviewSource
  onSelect?: (name?: string) => void
}

/** Share one selection and watcher across the host and all browser tabs. */
export function createPreview(cwd: string, options: PreviewOptions = {}) {
  let server: Awaited<ReturnType<typeof startServer>> | undefined
  let unpin: (() => void) | undefined
  let followed: PreviewSource | undefined
  let selection = 0
  let revision = 0

  function update(source: PreviewSource) {
    revision++
    followed = source
    if (!unpin) server?.show(source)
  }

  async function updateFile(input: string) {
    const id = ++revision
    const file = await projectFile(cwd, input)
    const code = await readFile(file.path, "utf8")
    if (id === revision) update({ ...file, code })
  }

  async function select(input?: string, fromTree = false): Promise<string | undefined> {
    const id = ++selection
    const file = input === undefined ? undefined : await projectFile(cwd, input, fromTree)
    if (id !== selection) return
    if (!server) {
      const { startServer } = await import("./preview.ts")
      const next = await startServer(cwd, (path) => select(path, true), options)
      if (id !== selection) {
        next.close()
        return
      }
      server = next
    }
    unpin?.()
    if (file) {
      const watcher = watchProjectFile(file, (code, error) =>
        server?.show({ ...file, code, error, watching: true }),
      )
      unpin = watcher.stop
      await watcher.ready
      if (id !== selection) return
    } else {
      unpin = undefined
      followed ??= options.initialSource?.() ?? { name: "", code: "" }
      server.show(followed)
    }
    options.onSelect?.(file?.name)
    return server.url
  }

  return {
    open: (path?: string) => select(path),
    update,
    updateFile,
    check: () => server?.check() ?? false,
    close() {
      selection++
      revision++
      unpin?.()
      unpin = undefined
      followed = undefined
      server?.close()
      server = undefined
    },
  }
}

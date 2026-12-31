import { existsSync, realpathSync, unwatchFile, watchFile } from "node:fs"
import { readdir, readFile, realpath, stat } from "node:fs/promises"
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path"

type TreeEntry = { name: string; children?: TreeEntry[] }
type ProjectFile = { name: string; path: string }

function visible(name: string) {
  // biome-ignore lint/suspicious/noControlCharactersInRegex: Exclude ASCII control characters from displayed file names.
  return name && !name.startsWith(".") && name !== "node_modules" && !/[\x00-\x1f\x7f]/.test(name)
}

/** Only publish names. Reading a file and running Lean require an explicit selection. */
export async function projectTree(dir: string): Promise<TreeEntry[]> {
  const tree: TreeEntry[] = []
  for (const entry of await readdir(dir, { withFileTypes: true })) {
    const { name } = entry
    if (!visible(name)) continue
    if (entry.isDirectory()) {
      const children = await projectTree(join(dir, name)).catch(() => [])
      if (children.length) tree.push({ name, children })
    } else if (entry.isFile() && name.endsWith(".lean")) {
      tree.push({ name })
    }
  }
  return tree.sort(
    (a, b) => Number(!!b.children) - Number(!!a.children) || a.name.localeCompare(b.name),
  )
}

export function lakeProject(dir: string) {
  return existsSync(join(dir, "lakefile.lean")) || existsSync(join(dir, "lakefile.toml"))
}

export function projectRoot(path: string): string
export function projectRoot(path: string, workspace: string): string | undefined
export function projectRoot(path: string, workspace?: string) {
  const dir = dirname(path)
  let boundary: string | undefined
  function inside(folder: string) {
    if (!boundary) return true
    const rel = relative(boundary, folder)
    return rel !== ".." && !rel.startsWith(`..${sep}`) && !isAbsolute(rel)
  }
  // Preview checks may only consult projects inside their selected folder.
  // The CLI resolves the owning project first and uses it as that folder.
  if (workspace !== undefined) {
    try {
      boundary = realpathSync.native(workspace)
      if (!inside(dir) || realpathSync.native(dir) !== dir) return
    } catch {
      return
    }
  }
  let root = dir
  while (!lakeProject(root)) {
    if (root === boundary) return
    if (root === dirname(root)) return dir
    root = dirname(root)
  }
  const owner = resolve(root, "../../..")
  if (dirname(root) !== join(owner, ".lake", "packages")) return root
  if (!inside(owner)) return
  return lakeProject(owner) ? owner : root
}

export async function projectFile(
  cwd: string,
  input: string,
  fromTree = false,
): Promise<ProjectFile> {
  if (!input.endsWith(".lean")) throw Error("Specify a .lean file.")
  if (fromTree && (isAbsolute(input) || !input.split("/").every(visible)))
    throw Error("Invalid project path.")
  const path = await realpath(resolve(cwd, input))
  const name = relative(await realpath(cwd), path)
    .split(sep)
    .join("/")
  if (
    isAbsolute(name) ||
    name.startsWith("../") ||
    !name.endsWith(".lean") ||
    (fromTree && name !== input) ||
    !(await stat(path)).isFile()
  ) {
    throw Error("Choose a .lean file inside the project directory.")
  }
  return { path, name }
}

export function watchProjectFile(
  { path }: ProjectFile,
  show: (code: string, error?: string) => void,
) {
  let revision = 0
  async function update() {
    const id = ++revision
    try {
      // A save can replace the file or one of its parent directories.
      if ((await realpath(path)) !== path || !(await stat(path)).isFile())
        throw Error("File replaced")
      const code = await readFile(path, "utf8")
      if (id === revision) show(code)
    } catch {
      if (id === revision) show("", "Could not read this file. Check the path or refresh Files.")
    }
  }
  watchFile(path, { interval: 200 }, update)
  return {
    ready: update(),
    stop() {
      revision++
      unwatchFile(path, update)
    },
  }
}

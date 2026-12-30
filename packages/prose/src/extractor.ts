import { join } from "node:path"

export function extractorPath(root: string, platform = process.platform) {
  const name = platform === "win32" ? "prose-order.exe" : "prose-order"
  return join(root, ".lake", "build", "bin", name)
}

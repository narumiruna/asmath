import { join } from "node:path"

export function extractorPath(root: string, platform = process.platform) {
  const name = platform === "win32" ? "asmath-order.exe" : "asmath-order"
  return join(root, ".lake", "build", "bin", name)
}

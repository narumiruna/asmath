import * as vscode from "vscode"
import { createPreviewPanel } from "./previewPanel.ts"

export function activate(context: vscode.ExtensionContext) {
  const preview = createPreviewPanel(vscode, context.extensionUri)
  context.subscriptions.push(
    preview,
    vscode.commands.registerCommand("leanProse.openPreviewToSide", preview.open),
  )
}

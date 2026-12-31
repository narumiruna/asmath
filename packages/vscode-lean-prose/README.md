# Prose — Live Math Preview for Lean

Read the definitions, theorems and proofs in your Lean file beside the editor. Prose uses your local Lean server. It does not require Pi, a browser server or an AI service.

## Quick start

Use desktop VS Code 1.146 or later. Install Lean 4 and make sure `lean` is on the extension host's `PATH`. Open your Lean project root as a workspace folder. Build imported dependencies first.

**Only preview projects you trust.** Lean can execute code. Prose starts its own Lean server when you open a preview in a trusted workspace and checks edits even before you save.

1. Open a saved `.lean` file inside the workspace. For example:

   ```lean
   def E (x : Nat) := (x - 3) ^ 2

   theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
     constructor
     · exact h.2
     · exact h.1
   ```

2. Click the preview icon in the editor title bar or run **Prose: Open Preview to the Side**. If you join the editor groups, run the command again from the Lean file to restore the split.
3. Change `3` to `5` without saving. The mathematical statement in **Paper** updates first. The proof follows after Lean checks this revision.

## Reading a proof

For [author-defined readings](../../README.md#author-defined-readings), edit a `Prose:` docstring in the Lean editor. After the new buffer checks, Paper updates the definition and its supported uses. Click a line number to see the original source. Readings do not change proof status. The extension includes the [Lexicon](../../README.md#imported-readings) for compatible imports. Paper checks the current buffer, including unsaved edits, before using a phrase.

- **Paper** shows definitions, abbreviations, theorems, lemmas, examples, structures and classes in source order. It introduces the objects and conditions of a statement and reuses supported notation from earlier declarations. Use **LaTeX** to view the main formula source. Click a line number to return to the editor.
- **Proof Steps** shows the goals before and after the selected tactic. Use **Back to Paper** to return to your reading position.
- The preview loads the cursor's declaration, the edited declaration and visible cards first. Cards keep their source order and numbering while other statements and proofs load.
- Paper shows some inductive definitions by cases. After checking, a definition or instance that proves a proposition can have a **Proof** section. An example that produces data need not have one.
- The preview follows the most recent eligible Lean editor. An edit or file switch hides the previous proof immediately. Switching to a non-Lean tab keeps the preview open.
- Close the last tab for the source file to preview another visible Lean file or return to the empty page. Close the preview to stop its Lean server.

The English text is a rule-based rendering, not a second verification of the proof. Unrecognized syntax can fall back to a formula or Lean source. A Lean error, incomplete proof, unsupported step or unavailable server can leave a gap. Read the diagnostic, inspect the step or go to the source. Untitled documents, files outside the workspace and virtual workspaces are not supported.

## Install from source

With Node.js 26, npm, [just](https://just.systems/) and the VS Code `code` command on your `PATH`, run this from the repository root:

```sh
just vscode
```

This runs `npm ci` if the local packaging tool is missing, builds `packages/vscode-lean-prose/lean-prose.vsix`, then installs it in VS Code. Run it again to replace an existing installation, even at the same version.

## Build and test

From the repository root, use Node.js 26, npm and Lean 4:

```sh
npm ci
npm run build --workspace vscode-lean-prose
npm test --workspace vscode-lean-prose
npm run package --workspace vscode-lean-prose
```

Press F5 with **Run Prose** in the repository to open an Extension Development Host. Open a trusted Lean project in that window and try the example above.

The npm package command creates the VSIX without installing it. To install it manually, run **Extensions: Install from VSIX…** in VS Code and select `packages/vscode-lean-prose/lean-prose.vsix`.

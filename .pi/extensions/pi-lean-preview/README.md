# Pi Lean Preview

Read Lean declarations as typeset mathematics and inspect proof steps in a local browser. The preview uses KaTeX and the Lean language server. It makes no model calls and uses no LLM tokens. Asking Pi to generate code still uses tokens.

## Get started

You need Pi, Node.js 22.19 or later, and npm. To read proofs and inspect goals, you also need the project's Lean 4 toolchain and the compiled modules that the file imports.

From the Optimlib root, install the extension dependencies:

```sh
npm ci --ignore-scripts --prefix .pi/extensions/pi-lean-preview
```

In Pi, run `/reload` and approve the project extension if you trust it. Then enter:

```text
/lean-preview
```

Open the `http://127.0.0.1:…/…/` link in the Pi notification. No file path is required.

1. In **Files**, expand **Optimlib → Cone → SecondOrder** and select **SelfDuality.lean**. On a narrow screen, use the **Files** button to open the sidebar.
2. In **Paper**, scroll through both theorem cards. After Lean finishes checking, the first proof shows the Cauchy–Schwarz bound and both cases of the converse. The second proves equality with the positive dual.
3. On the first card, select **Steps →** and then `constructor` to see the goals for the two implications. Select **← Back to Paper** to resume reading.
4. Select **Complementarity.lean** in the same folder to switch files. Choose **Follow Pi** above the folders to return to the latest Lean code from Pi.

**Files** lists `.lean` files under Pi's working directory. It skips hidden files and folders (including `.lake`), `node_modules` and symbolic links. Use **Refresh files** after adding, moving or deleting files. The **Files** button hides or shows the sidebar.

Only the selected file is watched. Saving it updates the preview automatically. Pi replies do not replace the selected file. All tabs open on the same preview link share the selection.

## Commands

| Pi command | Action |
| --- | --- |
| `/lean-preview` | Start the local preview or switch back to **Follow Pi**. Browse files in the sidebar or follow the latest `lean` or `lean4` code block or `.lean` edit from Pi. Streaming previews do not run Lean. |
| `/lean-preview path.lean` | Watch a file inside the working directory. Lean checks the file when you open or save it. |
| `/lean-preview check` | Check the current version once. Lean reads chat snippets from memory. The extension does not add imports or hypotheses. |
| `/lean-preview stop` | Stop the local server, file watcher and Lean process. Exiting Pi or running `/reload` also stops the preview. |

**Open only files and check only snippets you trust.** Lean can execute code while processing a file. Keep the preview link private: it lets the reader browse and open project Lean files, and see the code shown by **Follow Pi**. The server provides KaTeX and its fonts locally.

## Reading the preview

**Paper** displays one card for each recognized declaration in source order. There is no declaration menu in this view. Statements appear first. After Lean checks the source, available proofs appear below their statements automatically.

- Select **LaTeX** to show the main formula on a card, then **Copy LaTeX** to copy it. Only wide display equations scroll horizontally.
- Expand **Lean source** for the original code or **Inferred type** for the type Lean reports, when available.
- Select **Steps →** on a proof to open **Proof Steps**. This view keeps the declaration and step menus. Each tactic shows the goals before and after it. Expand **Hypotheses and full goals** for Lean's output.
- Return to **Paper** to resume reading. If you select a different declaration in **Proof Steps**, the preview returns to that card instead.

The extension splits `by` proofs at lines and semicolons outside paired delimiters.

The interface and generated explanations are in English. Source text, declaration comments, identifiers and Lean diagnostics retain their original wording.

`trace.ts` reads branch hypotheses, intermediate rewrites and proof-term types from Lean. `paper.ts` uses rules to present supported calculations, rewrites, transitivity arguments, case splits and cone proofs. It summarizes automated tactics rather than reconstructing their internal search.

If the file has Lean errors, Paper withholds proofs for the file. A proof with `sorry` or `admit` is marked incomplete on its own card. When a passage is unsupported, the preview marks the gap and omits the final □. Use **View step** where available or expand **Lean source**.

The formatter is not a full Lean parser. Custom syntax, compound tactics, implicit types and incomplete snippets can produce inaccurate formatting or step boundaries. **Lean · No errors** refers to the source, not to the mathematical equivalence of the rendering or the validity of all axioms.

## Tests

From the Optimlib root, run:

```sh
npm test --prefix .pi/extensions/pi-lean-preview
```

The tests cover the local HTTP server, project file filtering, switching between files and **Follow Pi**, saved edits, multiple declarations and proofs in one file, KaTeX output and real `lean --server` queries. The Optimlib proof test skips if `Optimlib.Cone.SecondOrder.SelfDuality` is not built. To include it, first run `lake build Optimlib.Cone.SecondOrder.Complementarity`.

To use the extension in another project, copy this directory into that project's `.pi/extensions/`, install the dependencies and run `/reload`.

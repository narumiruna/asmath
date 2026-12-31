# Prose for Pi

Read Lean declarations as typeset mathematics and inspect proof steps in a local browser. The preview uses KaTeX and the Lean language server. It makes no model calls and uses no LLM tokens. Asking Pi to generate code still uses tokens.

## Get started

You need Pi, Node.js 22.19 or later, and npm. To read proofs and inspect goals, you also need the project's Lean 4 toolchain and the compiled modules that the file imports.

From the Prose repository root, install both workspaces:

```sh
npm ci
```

This repository's [Pi settings](../../.pi/settings.json) load `pi-lean-prose` after you trust the project. If Pi is already running, enter `/reload`.

To preview another Lean project, start Pi from that project's root with the path to this workspace:

```sh
pi -e /path/to/lean-prose/packages/pi-lean-prose
```

Keep both workspaces in the checkout. The extension imports [`@narumitw/prose`](../prose) by package name. In Pi, enter:

```text
/prose
```

Open the `http://127.0.0.1:…/…/` link in the Pi notification. No file path is required.

1. In **Files**, select a trusted `.lean` file. On a narrow screen, use the **Files** button to open the sidebar.
2. Read the statements in **Paper**. Available proofs appear after Lean finishes checking.
3. Select **Steps →** on a proof to inspect each tactic. Select **← Back to Paper** to resume reading.
4. Choose **Follow Pi** to return to the latest Lean code from Pi.

**Files** lists `.lean` files under Pi's working directory. It skips hidden files and folders (including `.lake`), `node_modules` and symbolic links. Use **Refresh files** after adding, moving or deleting files. The **Files** button hides or shows the sidebar.

Only the selected file is watched. Saving it updates the preview automatically. Pi replies do not replace the selected file. All tabs open on the same preview link share the selection.

## Commands

| Pi command         | Action                                                                                                                                                                                              |
| ------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `/prose`           | Start the local preview or switch back to **Follow Pi**. Browse files in the sidebar or follow the latest `lean` or `lean4` code block or `.lean` edit from Pi. Streaming previews do not run Lean. |
| `/prose path.lean` | Watch a file inside the working directory. Lean checks the file when you open or save it.                                                                                                           |
| `/prose check`     | Check the current version once. Lean reads chat snippets from memory. The extension does not add imports or hypotheses.                                                                             |
| `/prose stop`      | Stop the local server, file watcher and Lean process. Exiting Pi or running `/reload` also stops the preview.                                                                                       |

**Open only files and check only snippets you trust.** Lean can execute code while processing a file. Keep the preview link private: it lets the reader browse and open project Lean files, and see the code shown by **Follow Pi**. The server provides KaTeX and its fonts locally.

## Reading the preview

[Author-defined readings](../../README.md#author-defined-readings) apply after Lean checks the current file or snippet. A `Prose:` docstring never starts a check on its own. Use `/prose check` only for a snippet you trust. Checked files and snippets also use the [bundled Lexicon](../../README.md#imported-readings) for compatible imports. Unchecked snippets do not use it.

**Paper** reads definitions, abbreviations, theorems, lemmas, examples, structures and classes in source order. It shows the objects, assumptions and conclusion of each supported statement. Later cards can use notation from an earlier definition. Statements appear first, even in unchecked snippets. After Lean checks the source, supported proofs appear below their statements. A new edit clears the previous proofs.

- Select **LaTeX** to show the main formula on a card, then **Copy LaTeX** to copy it. Only wide display equations scroll horizontally.
- Expand **Lean source** for the original code or **Inferred type** for the type Lean reports, when available.
- Select **Steps →** on a proof to open **Proof Steps**. This view keeps the declaration and step menus. Each tactic shows the goals before and after it. Expand **Hypotheses and full goals** for Lean's output.
- Return to **Paper** to resume reading. If you select a different declaration in **Proof Steps**, the preview returns to that card instead.

Prose splits `by` proofs at tactic boundaries. Multiline arguments, balanced groups and calculation rows can belong to the same step.

The interface and generated explanations are in English. Source text, identifiers and Lean diagnostics retain their original wording. The formatter does not use comments as proof evidence.

[`trace.ts`](../prose/src/trace.ts) reads branch hypotheses, intermediate rewrites and proof-term types from Lean. [`paper.ts`](../prose/src/paper.ts) uses rules to present supported calculations, rewrites, transitivity arguments, case splits and cone proofs. It summarizes automated tactics rather than reconstructing their internal search.

If the file has Lean errors, Paper withholds proofs for the file. A proof with `sorry` or `admit` is marked incomplete on its own card. When a passage is unsupported, the preview marks the gap and omits the final □. Use **View step** where available or expand **Lean source**.

The formatter is not a full Lean parser. Custom syntax, compound tactics, implicit types and incomplete snippets can produce inaccurate formatting or step boundaries. **Lean · No errors** refers to the source, not to the mathematical equivalence of the rendering or the validity of all axioms.

## Tests

Run the Pi integration tests from the Prose root with `lean` on `PATH`:

```sh
npm test --workspace pi-lean-prose
```

The tests exercise the command and Pi events with a local preview server and a real Lean language server. They do not call a model. See the [workspace guide](../../README.md#workspaces) for the core and optional Optimlib tests.

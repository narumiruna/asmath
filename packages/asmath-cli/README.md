# AsMath CLI

Run `asmath Example.lean` to read one Lean file as an English mathematical article in your terminal.

## Quick start

Install Node.js 22.19 or later, npm and Lean 4. From the AsMath repository root, install the workspaces and link the command:

```sh
npm ci
npm link --workspace asmath-cli
```

Keep this checkout in place. The link points to its CLI, which imports the local [AsMath core](../asmath). Make sure the npm global bin directory and `lean` are on your `PATH`.

**Use only trusted files and projects.** Lean can execute code. Build the modules your file imports before running the command.

For a file named `Example.lean` containing `example : 1 = 1 := by rfl`, run:

```sh
asmath Example.lean
```

The command prints a Markdown article with an example heading, the equation and the proof “The two sides agree by definition.” It then exits. It does not open a browser or watch the file.

## Usage

Pass a relative or absolute path. AsMath looks for the nearest `lakefile.lean` or `lakefile.toml`. For a dependency under `.lake/packages/`, it uses the enclosing project that built the dependency. For a standalone file, it uses the file's own directory.

To save the article, redirect standard output:

```sh
asmath Example.lean > Example.md
```

The default Paper article uses LaTeX between `$` delimiters for inline math and `$$` delimiters for display math. Translation gaps and incomplete proofs are marked in the article. Exit code 0 means the command ran successfully, not that every argument was translated.

See [Reading a mathematical article](../../README.md#reading-a-mathematical-article) for Paper's translation limits.

## Translate theorems with Lean

Run `asmath --lean <file.lean>` to print English with Unicode symbols instead of LaTeX. Use only trusted files and projects. Put `lake` on your `PATH` and install the Lean version in [lean-toolchain](../asmath-lean/lean-toolchain) (`v4.38.0-rc2`). Build the project's imports with that same version.

After `npm ci`, build the native extractor from the AsMath root. You can run the CLI directly without `npm link`:

```sh
(cd packages/asmath-lean && lake build)
node packages/asmath-cli/src/index.ts --lean /path/to/mathlib4/Mathlib/Order/MinMax.lean > MinMax.md
```

In this example, look for `max_le_max_left` and its generated dual, `min_le_min_left`. The article explains why increasing the second argument cannot decrease the maximum or minimum. It uses an upper bound for the maximum and a lower bound for the minimum.

For `max_min_distrib_left`, the proof compares the two inputs to the inner minimum. It shows that both sides of the equation agree in either order, including when the inputs are equal.

For a standalone file, AsMath runs in the file's directory. If Elan would select another version there, specify the toolchain:

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc2 asmath --lean Example.lean
```

AsMath runs the native extractor once under `lake env` in the same project as the default command. It passes the file path and sends the source text on standard input. It does not load a plugin, open a browser or fall back to Paper.

The article covers only theorem constants with source locations, including generated duals and theorem-valued instances. It excludes definitions, examples, projections and names Lean marks as internal. Lean treats a name component starting with `_` as internal, even in user code. Private theorems keep their full names.

- **Conclusion only** may omit hypotheses. Proof gaps are marked separately.
- A theorem is incomplete if it or a local dependency uses `sorry`.
- The article lists untranslated theorems. If the file contains no eligible theorems, it says so.

In Node.js, import `leanFileToMarkdown` from `asmath/markdown` and call `await leanFileToMarkdown("Example.lean")`. The native extraction step runs synchronously. Use `fileToMarkdown` for the default Paper article.

## Exit codes

Both modes return 0 on success, even for incomplete translations. File, tool and Lean errors go to standard error and return 1 without printing an article. Invalid usage returns 2.

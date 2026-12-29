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

The article uses LaTeX between `$` delimiters for inline math and `$$` delimiters for display math. Translation gaps and incomplete proofs are marked in the article. Exit code 0 means the command ran successfully, not that every argument was translated.

File errors, unavailable Lean and Lean check errors go to standard error and return exit code 1 without printing an article. Passing anything other than one argument returns exit code 2.

See [Reading a mathematical article](../../README.md#reading-a-mathematical-article) for translation limits.

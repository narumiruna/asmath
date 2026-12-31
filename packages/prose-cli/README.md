# Prose CLI

Run `prose Example.lean` to read one Lean file as an English mathematical article in your terminal.

## Quick start

The npm package name is `lean-prose`. It is not published yet. The unrelated npm package `prose` installs a command with the same name. Check `command -v prose` first. If another installation owns that command, do not overwrite it. Use the checkout directly instead.

### Install a local tarball with Bun

Use Node.js 22.19 or later, npm, Bun and Lean 4. From the repository root, run:

```sh
npm ci
out=$(mktemp -d)
npm pack --workspace lean-prose --pack-destination "$out"
bun add -g "$out"/lean-prose-*.tgz
```

Make sure Bun's global bin directory, `node` and `lean` are on your `PATH`. The installed command runs with Node.js. It includes the Paper renderer and does not need the checkout or a separately installed core package. For the optional native extractor, use the checkout instead.

### Run from the checkout

Install Node.js 22.19 or later, npm and Lean 4. If you prefer not to link the command, skip `npm link` and run `node_modules/.bin/prose` from the repository root.

From the Prose repository root, install the workspaces and link the command:

```sh
npm ci
npm link --workspace lean-prose
```

Keep this checkout in place. The link points to its CLI, which imports the local [Prose core](../prose). Make sure the npm global bin directory and `lean` are on your `PATH`.

### Read a file

**Use only trusted files and projects.** Lean can execute code. Build the modules your file imports before running the command.

For a file named `Example.lean` containing `example : 1 = 1 := by rfl`, run:

```sh
prose Example.lean
```

The command prints a Markdown article with an example heading, the equation and the proof “The two sides agree by definition.” It then exits. It does not open a browser or watch the file.

## Usage

Pass a relative or absolute path. Prose looks for the nearest `lakefile.lean` or `lakefile.toml`. For a dependency under `.lake/packages/`, it uses the enclosing project that built the dependency. For a standalone file, it uses the file's own directory.

To save the article, redirect standard output:

```sh
prose Example.lean > Example.md
```

The default Paper article uses LaTeX between `$` delimiters for inline math and `$$` delimiters for display math. Translation gaps and incomplete proofs are marked in the article. Exit code 0 means the command ran successfully, not that every argument was translated.

For checked definitions, use a final docstring paragraph such as ``Prose: $`k` is a decimal digit.``. See [author-defined readings](../../README.md#author-defined-readings) for the full example and supported syntax. On POSIX systems with Lean 4.37.1 or 4.38.0-rc2, the installed CLI includes the file worker. No Prose import or plugin is needed. On other systems or with a custom Lean worker, ordinary [Paper](../../README.md#reading-a-mathematical-article) output remains available. Lean does not verify the English.

The CLI also includes the [Lexicon](../../README.md#imported-readings) for selected Mathlib and Optimlib definitions. Use the default command in a project with the reviewed dependencies already built. No docstring is needed for these imports. Unverified versions keep ordinary Paper output. The native `--lean` command does not use the Lexicon.

## Lexicon coverage

Use a trusted, prepared project with built imports. **A project scan checks multiple files. Lean and Lake can execute project code.** This is not a sandbox. Use the same POSIX worker and supported Lean versions as for [readings](../../README.md#author-defined-readings). Git must support `--no-lazy-fetch`. No native extractor is required.

```sh
prose coverage ../optimlib
prose coverage --json ../optimlib > coverage.json
prose coverage ../optimlib/Optimlib/Analysis/KuhnCounting.lean
```

Pass a Lake project at its own Git root or a saved `.lean` file. Directory mode selects regular Lean files tracked at HEAD, checks the current bytes and marks differences. It excludes Lake configuration files, hidden and dependency directories, symlinks, submodules and nested projects. Git paths that are not valid UTF-8 do not block other files. The report identifies unsafe Lean paths by a digest under `excluded`. An explicit file can be untracked; it is a sample, not a full-project result. Use direct checkout paths. For Lake projects, prepare `lake-manifest.json` and the default package directory in advance. Git dependencies must already have the locked commit and origin URL. Local path dependencies must use direct, relative paths inside the project without `..`, symlinks or Lake's copy mode. Their own declarations remain unverified, but their builds can affect other packages through re-exports.

The command checks [offline setup restrictions](../../README.md#offline-file-options) for the saved imports and passes that setup to the worker. Leave `LAKE` unset or set it to the absolute path of `lake` on `PATH`. A conflicting override causes `setup-rejected`. Coverage does not build dependencies, write phrases or update review baselines.

Keep the checkout, configuration and built imports stable until the scan finishes. Coverage checks the selected source, project owner and configuration before and after each setup lookup. It records local build metadata in `.lake/build/lib/lean` for the project and its prepared dependencies. After each file, it checks the modules Lean loaded, including re-exports. At the end it checks the full build again. These checks include the containing directories up to the Lake root. Replacing a directory and restoring it, or even rebuilding an unrelated module, can invalidate the report. These checks do not establish whether a build was up to date when the scan started.

If Lean loads a module outside the toolchain and the recorded builds, that file gets an `untracked-build` error and contributes no sites. Check for custom build directories and extra `LEAN_PATH` entries.

One site is a direct application of an imported definition or abbreviation that fills a supported definition body, propositional hypothesis, conclusion or `#check` argument. A shared hypothesis type counts once. An anonymous or defaulted explicit hypothesis and uses in a signature with repeated binder names can count as unsupported. Local names, proof steps, unapplied names and uses nested inside another term do not count.

| Site status    | Meaning                                                                         | Next step                                                 |
| -------------- | ------------------------------------------------------------------------------- | --------------------------------------------------------- |
| `rendered`     | Paper used the phrase in the selected paragraph.                                | Check the English separately.                             |
| `unverified`   | The owner, source, artifact or declaration evidence is uncertain.               | Check the project and built imports.                      |
| `incompatible` | The observed version, source or definition conflicts with the review baseline.  | Review the difference before updating a pin.              |
| `unsupported`  | A declaration, argument or surrounding statement cannot use the reading safely. | Inspect the reason. Adding wording alone will not fix it. |
| `missing`      | A trial using explicit slots succeeds, but there is no reviewed phrase.         | Inspect the candidate and review its meaning.             |

Text shows the top ten candidates in each queue. Use `--json` for the full report. Format 1 contains:

- `scope`, `head` when available, configuration and Lexicon digests, the observed `toolchain`, `files`, `excluded`, `errors` and `complete`. A wording edit changes the Lexicon digest. A detected input change during collection invalidates the run.
- `totals`, `packages` and `sites`. Coverage is rendered sites divided by observed imported sites, including fallbacks. An empty denominator gives `N/A`. Unattributed observations are separate. Locations use project-relative paths and zero-based UTF-16 ranges with an exclusive end. Text uses one-based line numbers.
- `candidates` for reviewed packages and `onboarding` for unreviewed ones. Each list ranks missing readings by distinct affected statements, then files, then sites, with ties broken by identity. Do not sum candidate statement counts: two readings can affect the same statement.

From Node.js in the checkout, import `coverage` and `coverageText` from `@narumitw/prose/coverage`. `await coverage(path)` returns the report. Check `report.complete` before using the totals. `coverageText(report)` returns the CLI text.

For a specific location, match its file, owner position, role and range in `sites`. See [how to maintain the Lexicon](../../README.md#maintain-the-lexicon). An installed CLI uses its bundled index; rebuild and reinstall before measuring edited entries, or use the checkout command.

## Translate theorems with Lean

From the source checkout, run `prose --lean <file.lean>` to print English with Unicode symbols instead of LaTeX. Use only trusted files and projects. Put `lake` on your `PATH` and install the Lean version in [lean-toolchain](../prose-lean/lean-toolchain) (`v4.38.0-rc2`). Build the project's imports with that same version.

After `npm ci`, build the native extractor from the Prose root. You can run the CLI directly without `npm link`:

```sh
(cd packages/prose-lean && lake build)
node packages/prose-cli/src/index.ts --lean /path/to/mathlib4/Mathlib/Order/MinMax.lean > MinMax.md
```

In this example, look for `max_le_max_left` and its generated dual, `min_le_min_left`. The article explains why increasing the second argument cannot decrease the maximum or minimum. It uses an upper bound for the maximum and a lower bound for the minimum.

At Mathlib `a75e65f`, the article gives statements and proofs for **35 of 60** targets and lists 25 untranslated theorems. [Ten new explanations](../../README.md#minima-and-maxima-in-mathlib) cover cases, regrouping and functions that preserve or reverse order.

For example, `Antitone.map_max` explains why `f(max(a, b)) = min(f(a), f(b))`: if `a ≤ b`, then `f(b) ≤ f(a)`, so both sides equal `f(b)`. The proof also checks the other order. The two `AntitoneOn` laws remain untranslated.

In a prepared Optimlib checkout (`8f7764c`), run `prose --lean Optimlib/Analysis/Convergence.lean` for two [conditional real error bounds](../../README.md#real-error-bounds-in-optimlib): one by division and one by geometric decay. This does not cover the whole file. The default command and live previews still use Paper.

For a standalone file, Prose runs in the file's directory. If Elan would select another version there, specify the toolchain:

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc2 prose --lean Example.lean
```

After checking the project file's path, Prose runs [Lake's `setup-file` lookup](../../README.md#offline-file-options) in the owning project. It uses the file's server options, not all build flags. Failed lookups, malformed settings and requests for `meta.restrict`, plugins or dynamic libraries are errors. Standalone files skip this lookup. **This is not a sandbox:** Lake can execute project code and fetch dependencies.

Prose runs the native extractor once under `lake env` in the same directory as the default command. It passes the file path and sends the source text, including imports, on standard input. It does not open a browser or fall back to Paper.

The article covers only theorem constants with source locations, including generated duals and theorem-valued instances. It excludes definitions, examples, projections and names Lean marks as internal. Lean treats a name component starting with `_` as internal, even in user code. Private theorems keep their full names.

- **Conclusion only** may omit hypotheses. Proof gaps are marked separately.
- A theorem is incomplete if it or a local dependency uses `sorry`.
- The article lists untranslated theorems. If the file contains no eligible theorems, it says so.

In Node.js, import `leanFileToMarkdown` from `@narumitw/prose/markdown` and call `await leanFileToMarkdown("Example.lean")`. The native extraction step runs synchronously. Use `fileToMarkdown` for the default Paper article.

## Exit codes

Both article modes return 0 on success, even for incomplete translations. File, tool and Lean errors go to standard error and return 1 without printing an article. Invalid usage returns 2.

Coverage returns 0 for a complete scan, including one with missing readings. It returns 1 for a failed or incomplete scan. A partial report sets `complete` to `false`, identifies failed files and omits their sites. It has no overall percentage. Fatal errors, such as a missing index or changed inputs, go to standard error instead of returning a misleading report. Invalid usage returns 2.

# Prose

**Write Lean. Read mathematics.** Read Lean statements and proofs in a terminal, in VS Code or in a local browser without model calls.

- [`@narumitw/prose`](packages/prose) reads Lean source, queries the Lean language server, renders mathematical articles, and serves the preview. It does not require Pi.
- [`lean-prose`](packages/prose-cli/README.md) provides the `prose Example.lean` command. It prints the article as Markdown and exits.
- [`vscode-lean-prose`](packages/vscode-lean-prose) shows a live preview beside the Lean editor. Open a `.lean` file in a trusted workspace and run **Prose: Open Preview to the Side**. See the [VS Code guide](packages/vscode-lean-prose/README.md) for setup.
- [`pi-lean-prose`](packages/pi-lean-prose) connects the preview to Pi commands, messages, and edits. See the [Pi guide](packages/pi-lean-prose/README.md) for setup and commands.

To build and install the VS Code extension from source, run `just vscode` at the repository root. You need Node.js 26, npm, [just](https://just.systems/) and the VS Code `code` command on your `PATH`.

Before using Pi or the standalone browser preview, run `npm ci` at the repository root. In a trusted Pi session here, run `/reload` and then `/prose`.

## Migrating from AsMath

Run `npm ci` again. Replace `asmath` imports with `@narumitw/prose`, keeping any subpath. Use `prose` instead of `asmath`, and `/prose` instead of `/asmath` in Pi. Links to the old CLI directory will no longer work. Check `command -v prose` before linking the new CLI: the unrelated npm package `prose` also installs that command.

The VS Code extension ID changes from `narumiruna.vscode-asmath` to `narumiruna.vscode-lean-prose`. Disable the old extension before installing the new VSIX. Update keybindings to `leanProse.openPreviewToSide`. The native experiment now builds `prose-order` in `packages/prose-lean`.

## Standalone browser preview

To use the preview without Pi, run this example from the repository root with Node.js 22.19 or later:

```sh
node --input-type=module <<'NODE'
import { createPreview } from "@narumitw/prose"

const preview = createPreview(process.cwd())
preview.update({ name: "Example", code: "example : 1 = 1 := by rfl" })
console.log(await preview.open())
NODE
```

Open the printed URL and keep it private. Press Ctrl+C to stop the example. Only open files or check snippets you trust: Lean can execute code.

`open(path)` watches a project file and checks it on open and save. `open()` follows the latest snippet from `update(source)` or `updateFile(path)` without checking it. Call `check()` to check the current source once and `close()` to stop the server and watcher.

For an editor integration without HTTP, import `createDocument` from `@narumitw/prose/document`. Call `createDocument(cwd, onState)` and pass a trusted buffer to `show({ name, path, code }, true)`. `show` takes a snapshot of the buffer. Call it again after each edit. The callback receives a version and declaration labels. Query `entry(version, index)` for a statement. Once the status is `checked`, query `paper(version, index)` or `goals(version, index, step)`. Indices start at zero. Ignore results from superseded versions. Call `close()` when you finish.

## Print a mathematical article

With Node.js 22.19 or later and Lean 4 on your `PATH`, use the [local tarball with Bun](packages/prose-cli/README.md#install-a-local-tarball-with-bun), or run `npm ci` and `npm link --workspace lean-prose` from the repository root. Check for an existing `prose` command before installing. Then run either command in a trusted Lean project with its imports built:

```sh
prose Example.lean
prose Example.lean > Example.md
```

Lean can execute code. Only check files and projects you trust. The [CLI guide](packages/prose-cli/README.md) describes the output and exit codes. In Node.js, import `fileToMarkdown` from `@narumitw/prose/markdown` and call `await fileToMarkdown("Example.lean")` to get the same text without starting a browser or file watcher.

### Translate theorems with Lean

Use `prose --lean <file.lean>` from the source checkout for English with Unicode symbols instead of the default Paper article with LaTeX. The portable tarball includes Paper only. This mode needs `lake` on your `PATH` and the Lean version in [lean-toolchain](packages/prose-lean/lean-toolchain) (`v4.38.0-rc2`). Use a trusted project with its imports built under that version.

After `npm ci`, run this example from the Prose root without linking the CLI:

```sh
(cd packages/prose-lean && lake build)
node packages/prose-cli/src/index.ts --lean /path/to/mathlib4/Mathlib/Order/MinMax.lean > MinMax.md
```

In Node.js, import `leanFileToMarkdown` from `@narumitw/prose/markdown` and call `await leanFileToMarkdown("Example.lean")`. Only theorems with source locations are included. **Conclusion only** may omit hypotheses. See the [CLI guide](packages/prose-cli/README.md#translate-theorems-with-lean) for limits and standalone files.

## Author-defined readings

Give a `def` or `abbrev` a reading in its docstring. For example, try the [complete example](packages/prose/tests/fixtures/Prose.lean) from the repository root:

```sh
node_modules/.bin/prose packages/prose/tests/fixtures/Prose.lean
```

```lean
set_option doc.verso true

/--
Membership in a closed interval.

Prose: $`x` lies in the closed interval $`[lo, hi]`.
-/
def InRange (lo hi x : Nat) : Prop := lo ≤ x ∧ x ≤ hi

/-- Prose: $`k` is a decimal digit. -/
def IsDigit (k : Nat) : Prop := InRange 0 9 k

theorem digit_bound (k : Nat) (h : IsDigit k) : k ≤ 9 := h.2
```

Paper says “We say that $k$ is a decimal digit if and only if $k$ lies in the closed interval $[0, 9]$.” Change only “is a decimal digit” to “is a base ten digit.” Check the file again. Both the definition and the theorem's assumption change. Remove the second reading and the theorem uses the formula $\text{IsDigit}(k)$ again.

Put the reading on a single line in the final paragraph. Start it with `Prose: `. Extra spaces after the colon are ignored. Earlier paragraphs can mention `Prose:` mid-sentence. A second label on the reading line or at the start of an earlier line, even after indentation, disables the reading.

Use Verso inline math for:

- An explicit parameter, such as `` $`k` ``. Include every explicit parameter at least once. You can repeat and reorder them. Leave implicit and instance parameters out.
- An interval, such as `` $`[lo, hi)` ``. Choose either bracket or parenthesis at each end. Do not escape the brackets.
- A set operation, either `` $`A ∩ B` `` or `` $`A ∪ B` ``. Both operands must be parameters.

Use simple names and plain prose. Arguments can include variables, natural numbers, vector indexing, parentheses, natural number arithmetic and binary set operations. Paper checks each operation against Lean's result. It keeps the ordinary output for nested function calls, ambiguous printed names and unsupported predicate domains. It also falls back if the statement would omit an assumption, including a local instance or a parameter it depends on.

A theorem can keep a premise with named arguments as a formula and use a reading for its conclusion. When applying a reading to a statement with named arguments, Paper keeps other types and function calls in ordinary notation. If the surrounding formula is too complex to preserve, Paper falls back to the original statement. A `:=` inside a comment does not count as an assignment. If you supply an implicit or instance parameter by name, Paper keeps the ordinary formula instead. Such an argument has no slot and can change the meaning of the application.

For a `#check` reading, Paper uses the types Lean reports for the variables. It uses membership notation for confirmed `Nat` and `Int` types. Other supported types keep a type annotation: for example, a structure field named `Set` does not turn `x : Set b` into a subset claim. If Paper cannot match a type safely, it keeps the ordinary output.

When Paper renames a parameter to distinguish it from a global name, the reading and formula use the same new name. Missing or unknown slots, duplicate readings, leading Markdown list markers, HTML, raw TeX and other markup disable the reading. Lean checks the program, **not the author's description**. A reading is never proof evidence.

For docstrings, Paper uses only direct applications of earlier definitions in the same checked file. It can read a whole definition body, a hypothesis, a conclusion or a `#check` expression. For example, `#check InRange (x := k + 1) (hi := 9) (lo := 0)` keeps $k + 1$ together. Only `#check` can introduce a missing final input: the predicate must have a simple domain, only explicit parameters without defaults, and positional arguments for all but the last parameter.

The CLI and previews use a bundled file worker with Lean's language server on POSIX systems, including WSL. It reads the same checked buffer as the diagnostics. It does not add imports, load a Prose plugin or run the file a second time. This path supports Lean 4.37.1 and 4.38.0-rc2. Other toolchains, native Windows, a preconfigured `LEAN_WORKER_PATH`, or a missing or non-executable worker use ordinary Paper output. Unchecked buffers, unsupported notation, default parameters, nested applications without a safe rendering and unconfirmed argument mappings also keep the ordinary formula, source or gap. The experimental `--lean` renderer does not use readings.

## Imported readings

In a trusted project with built imports, run `prose Example.lean` on the [Lexicon example](docs/prd/lexicon.md#reader-experience). Both `#check Nat.Prime 7` and `#check Nat.Prime (p := 7)` read “$7$ is prime.” This describes the proposition, not a proof. No upstream edits, Prose import, dictionary installation or network lookup are needed.

The CLI and checked previews include these [reviewed entries](lexicon/) for Lean **4.38.0-rc2**:

| Package                                                     | Reviewed Git revision                      | Coverage                                                                    |
| ----------------------------------------------------------- | ------------------------------------------ | --------------------------------------------------------------------------- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | [a75e65fc](lexicon/mathlib/manifest.json)  | 25 definitions for primes, functions, disjointness, monotonicity and bounds |
| [Optimlib](https://github.com/narumiruna/optimlib)          | [31707b60](lexicon/optimlib/manifest.json) | `Optimlib.BranchTree.Covers`                                                |

Try the [Mathlib examples](packages/prose/tests/fixtures/MathlibReadings.lean) in a project with the reviewed Mathlib dependency. For example, `Set.SurjOn f A B` reads “every element of $B$ has a preimage in $A$ under $f$.” The image of $A$ can also contain points outside $B$. In contrast, `Set.BijOn f A B` says that $f$ restricts to a bijection from $A$ to $B$. A `#check` shows what the proposition means, not whether it is true.

Prose checks each package separately. Lean must identify the imported definition, its module, the loaded artifact, the same signature and the same definition body. The project needs a Lake manifest and standard build paths. Prose checks the checkout's Git origin, commit and defining source file. A fork with a different origin keeps ordinary Paper output even at the same commit. For dependencies it also requires a matching Git pin in `.lake/packages`. Use a direct Git checkout and a Git version with `--no-lazy-fetch`. Path dependencies, custom directories, linked worktrees, conflicting or missing evidence and other revisions keep ordinary Paper output. Previews do not look for an enclosing project outside the selected workspace. Rebuild imports and reopen the preview after changing dependencies.

The [local reading rules](#author-defined-readings) for direct applications, supported arguments and proof status still apply. A local declaration or binder cannot inherit an imported phrase. Concrete `∪` and `∩` operands keep the ordinary output because their instances can change the operation. Re-exporting a definition does not change its owner. Prose does not look for docstrings in imported files. Lean 4.37.1 also supports the worker, but has no bundled entries for these packages. CSLib has no reviewed entries yet.

### Find missing readings

Use `prose coverage` on **trusted** projects with built imports. A project scan can execute Lean and Lake code in many files. From the Prose checkout after `npm ci`, set `project` to the root of the Lake project you want to check:

```sh
project=../optimlib
node_modules/.bin/prose coverage "$project"
node_modules/.bin/prose coverage --json "$project" > coverage.json
```

The report counts direct uses of imported definitions in Paper statements, not mentions in proofs. An entry only counts as rendered if its words reach the final paragraph. Two uses in one theorem can improve two phrases, but they count as **one affected statement** when ranking candidates.

1. Check `complete` and `errors` before using the results. Resolve checkout and version problems first. For example, an existing `Optimlib.BranchTree.Covers` entry at another revision needs review, not a duplicate phrase.
2. Pick a definition from `candidates`, ranked by affected statements, then files and sites. `onboarding` lists candidates from packages that have no review baseline. Locations and rejection reasons are in `sites`. See the [report format and limits](packages/prose-cli/README.md#lexicon-coverage).
3. Follow the maintenance steps below using the package, defining module and full name from the report. After review, rerun the checkout command on the same sources and dependencies. Compare site locations and actual articles. A potential improvement is not a guarantee that a particular phrase will render. Adding an entry must not change the proof or its completion mark.

### Maintain the Lexicon

From the Prose root, run `npm run lexicon` to validate the committed data offline. Builds use the same validator and never refresh the review baseline. For a new entry:

1. Choose a trusted consumer with built imports. For example, set `project=../optimlib` for the checkout above. Inspect the actual binder names and defining module, not just the short name:

   ```sh
   npm run lexicon -- inspect "$project" mathlib Mathlib.Data.Nat.Prime.Defs Nat.Prime
   ```

2. Edit only the relevant `lexicon/<package>/<defining/module>.jsonl` file. Keep one UTF-8 object per line, sorted by full name. Use only `name` and `reading`. Use the docstring grammar without the label. For example:

   ```jsonl
   {"name":"Nat.Prime","reading":"$`p` is prime."}
   ```

3. Compare the package with its reviewed baseline. Check added, changed, moved and removed declarations against source. The check reports missing or unsupported targets alongside changes to other entries. Resolve all failures before updating the baseline. An incomplete inspection cannot write a manifest. Have another reviewer check the English, especially argument direction. For example, the constant function with value 1 maps $\{0\}$ into $\{1\}$, not the reverse.

   ```sh
   npm run lexicon -- check "$project" mathlib
   npm run lexicon -- check "$project" optimlib
   ```

4. Only after review, run `npm run lexicon -- update "$project" mathlib` for a changed Mathlib baseline. This rewrites that package's `manifest.json`, not the phrases. A wording-only edit needs no manifest change. Rerun the checks, rebuild with `npm run build` and compare the affected articles and fallback controls. Restart existing preview processes to load the new index.

To test Mathlib alone, run the following from the Prose root. Use a trusted, built checkout of the reviewed Mathlib origin and revision, not a nested dependency directory:

```sh
root=$PWD
(cd ../mathlib4 && node --test --test-name-pattern='^Mathlib:' \
  "$root/packages/prose/tests/lexicon-real.test.ts")
```

To test both libraries and both extensions, use a prepared Optimlib project with both reviewed pins. Verify that the external tests **run**, not skip:

```sh
root=$PWD
(cd "$project" && node --test --test-concurrency=1 --test-name-pattern='Mathlib:|Optimlib and transitive|Lexicon' \
  "$root/packages/prose/tests/lexicon-real.test.ts" \
  "$root/packages/pi-lean-prose/tests/preview.test.ts" \
  "$root/packages/vscode-lean-prose/tests/preview.test.ts")
```

To cross-check coverage in a prepared consumer with both reviewed pins, save the [Prime example](docs/prd/lexicon.md#reader-experience) and the [two-library example](packages/prose/tests/fixtures/Lexicon.lean) as separate files in that project. Run `prose coverage --json Example.lean` and `prose Example.lean` on each from the project root, substituting its filename. The Prime example has five uses in four statements. In the second example, the named theorems and `#check` commands account for nine Mathlib and four Optimlib uses. Check the positive `example` separately. The use inside negation is nested and does not count. A different verified Optimlib revision must not disable compatible Mathlib readings.

## Reading a mathematical article

**Paper** keeps the order of the source. It introduces the objects and assumptions of a declaration, then states its definition, conclusion, components or conditions. It recognizes `def`, `abbrev`, `theorem`, `lemma`, `example`, `structure`, `class`, `inductive`, `class inductive`, `instance` and `opaque`, including individual members of `mutual` blocks. Recognition does not guarantee a translation. A later statement can reuse notation introduced by a definition in the same file. Section variables, namespace visibility and shadowing matter.

Paper resolves namespaces at each `open` command. For example, after `open Outer`, `open Inner` can refer to `Outer.Inner`. An earlier section variable keeps its original meaning. If `export`, `alias` or an explicit `open` introduces a name that Paper cannot resolve, it keeps the name rather than assigning it a mathematical meaning. For example, a predicate exported as `IsCompact` need not describe compactness.

Paper can show a simple alias such as `local notation:max "IsLUB" => IsGLB`. A quoted identifier such as `«IsLUB»` bypasses the alias. When notation and a variable would look identical, Paper can add a prime to distinguish them. If it cannot safely distinguish the two, it leaves a gap.

A variable or field named `«forall»` appears as an identifier, not a quantifier. For a projection such as `f b.«forall»`, Paper keeps the formula rather than treating the field as a second argument.

Paper leaves a name unexpanded if several visible rules use it or it belongs to an unsupported prefix or pattern. It also skips a scoped alias if a later variable or notation could change the meaning of its expansion. Paper checks notation where a definition was written, even if a later statement uses it outside that scope. For example, Paper keeps a local `IsAtom` as a formula if it cannot tie the strict comparison to the order. A separate `LT` parameter, a custom `<` or an earlier instance declaration can prevent that interpretation. This check covers visible notation in the buffer, not arbitrary syntax imported from other files.

Paper keeps `Disjoint` and `Codisjoint` as predicates if it cannot tell whether the order comes from the lattice. For example, with both `[SemilatticeInf A]` and `[PartialOrder A]`, `Disjoint a b` need not mean `a ⊓ b = ⊥`.

Paper distinguishes a space character in `f' ' ' s` from the set image in `f' '' s`. A custom `''` or `↓∩` can leave a gap instead of an incorrect image or subtype preimage.

For example, [Minimizers.lean](packages/prose/tests/fixtures/Minimizers.lean) defines the set of feasible points where a function attains its minimum. The theorem says that two such points attain the **same value**, not that they are the same point. The proof compares the values in each direction. The final example uses the nonnegativity of a real square to show that zero minimizes the square function on the real line. To try the file, open a copy in a trusted project with its Mathlib imports built.

Statements do not wait for Lean. After a check, the preview uses the goals, types and selected name information for **that revision** to explain supported arguments. A gap marks an unsupported step, not a Lean error. A failed check, missing trace or incomplete argument does not earn a completion mark. The preview is a rule-based reading aid, not a check of the English translation. Custom syntax, implicit parameters, imported aliases, some record fields and nested tactics can fall back to formulas, source text or a gap. Use **Proof Steps** or **Lean source** where available to see the original context.

For a simple inductive type, Paper can describe the constructors and some exhaustive definitions by cases. Supported arguments include finiteness by structural induction, the greatest-lower-bound property of an infimum, and how an order-preserving function acts on a maximum. The explanations require the relevant hypotheses. For instance, monotonicity on a set only applies to two points in that set.

Paper can also explain selected arguments about bounds, atoms, antichains, optimization over equal or projected feasible sets, Newton directions and even powers. For example, a convex function's local minimum on a convex set is global: restrict the function to a segment from the minimizer to an arbitrary feasible point. For supported equation proofs, Paper checks the individual branches and recursive calls. A missing premise, unsupported proof shape or unresolved reference can leave a gap even if Lean accepted the proof. Closing a goal with `simp`, `rw` or `linarith` is not by itself an explanation.

Both previews prioritize the selected, edited and visible cards, with up to four statement requests and two proof requests per snapshot. This changes the request order, not the article order. Each edit still reparses the file. Other cards load in the background. In the browser, selecting a declaration in **Proof Steps** can interrupt a background request. The VS Code webview waits for a free slot.

In a local test, a single `example (u : Nat) : u + 0 = u := by rfl` took about 17 ms to show the changed statement and 483 ms to show the proof (p95, 30 warm edits alternating `u` and `w`). The proof time includes the check delay. The test used headless Chromium 161, Node.js 26.15.1, two Lean threads and a Ryzen 9 7950X3D under WSL2. It measured the browser and the bundled webview with a simulated host, not a native VS Code window or arbitrary library proofs.

The document API exposes optional `state.numbers` (one-based numbers by kind), `state.changedIndex` (zero-based first changed declaration) and `entry.hasProof` (whether to request a proof). Use the latter even when false. After checking, a definition with a proposition as its type can have a proof, while a data-valued example need not have one. Older entries without this field use the theorem, lemma and example rule.

If a proof query rejects, `doc.paper` returns a reason and `queryFailed: true` with no proof blocks. Call `doc.paper` again to retry the query for the same version. To detect a lost connection or a failed Lean request anywhere in the checked revision, including optional hovers, read `doc.hadQueryFailure` before closing the document.

Use optional `entry.paragraphs` for statements: ordered blocks of `{ paragraph: (string | { math: string })[] }`, `{ display: string }` or `{ missing: number, character: number }`. A missing block uses a one-based line and a zero-based UTF-16 column. Render paragraphs in place of the legacy statement, not in addition to it. The original `display`, `assumptions` and step positions remain available.

## Human workflow

Install [prek](https://prek.j178.dev/installation/) and Lean 4 (`lean` on `PATH` for integration tests), then install dependencies and enable the Git hooks. prek manages the Biome and zizmor hook environments:

```sh
npm install
prek install
npm run build
```

For an existing Husky checkout, run `git config --local --unset core.hooksPath` before `prek install`.

## Workspaces

Run commands from the repository root. npm workspaces share a single `package-lock.json`. `npm run build` type-checks all workspaces and bundles the CLI and VS Code extension. The CLI in a checkout and the Pi extension load the TypeScript sources directly.

`npm test` runs all workspace tests. To test one workspace:

```sh
npm test --workspace @narumitw/prose
npm test --workspace lean-prose
npm test --workspace pi-lean-prose
npm test --workspace vscode-lean-prose
```

The external tests look for Optimlib and its Mathlib dependency in the working directory. From the Prose root, run them against a trusted checkout after building the imports of the tested files. These include `Optimlib.Cone.SecondOrder.Complementarity`, `Optimlib.Problem.Existence`, `Optimlib.Analysis.Descent`, `Optimlib.Algorithm.BranchAndBound`, `Optimlib.Analysis.RightExpansion`, `Optimlib.Algorithm.InteriorPoint.ShortStep`, `Optimlib.Problem.Robust` and `OptimlibTest.PreimageTangent`. Optimlib `a86ad69` defines `supportFunction_le_coe_iff` in `Optimlib.Convex.SupportFunction`. The tests use that module when present and `Optimlib.Problem.Robust` on earlier checkouts. Replace the checkout path if needed:

```sh
prose_root="$PWD"
(cd ~/src/optimlib && node --test --test-concurrency=1 \
  "$prose_root/packages/prose/tests/paper.test.ts" \
  "$prose_root/packages/prose/tests/article.test.ts")
```

Check the test output for skips. These tests cover the article above, selected order and optimization results, structural induction, dotted applications, second-order cone self-duality and projection. Ordinary workspace tests do not require these checkouts.

To add a package:

1. Create a directory under `packages/` with `package.json`, `tsconfig.json`, `src/`, and `tests/`.
2. Give the package a unique `name` and set `repository.directory` to its path from the repository root.
3. Run `npm install` at the root and commit the updated `package-lock.json`.

Each package extends [`tsconfig.base.json`](tsconfig.base.json).

## Try the Lean order experiment

[`packages/prose-lean`](packages/prose-lean) is a standalone Lake project, not an npm
workspace. It reads trusted Lean source from stdin and returns JSON for named theorem
conclusions and selected proof steps. TypeScript renders the supported cases.
Only `prose --lean` uses this extractor in the CLI. Live previews do not use it.

### Offline file options

Use only trusted files in prepared projects. After authorization and path
checks, `prose coverage` asks Lake for the saved file's setup, including the
artifacts for its actual imports. With `ABSOLUTE` set to the full source path:

```sh
lake --no-build --no-cache setup-file "$ABSOLUTE"
```

Coverage checks this result and the saved file’s identity before starting
the document. A change during setup invalidates the scan. The worker uses
the same setup without running Lake again. If `LAKE` is set, it must match
the absolute path of `lake` on `PATH`. Coverage checks the loaded modules
against the recorded builds, including local path dependencies. See the
[CLI guide](packages/prose-cli/README.md#lexicon-coverage) for supported layouts.

`prose --lean`, the replay inventory and the Lean pilot look up settings in
the Lake project that owns the file, including for dependencies:

```sh
lake --no-build --no-cache setup-file "$ABSOLUTE" '{"imports":[],"isModule":false}'
```

The empty header is only for the lookup. Both Lean frontends (inventory and
extractor) use the file's **server options**, not all build flags. They read
the actual imports and scoped options from the supplied source. A failed
lookup, malformed settings or a request for plugins or dynamic libraries stops
the check. Standalone files and pathless stdin skip the lookup. **This is not
a sandbox:** Lake can run project configuration and fetch missing dependencies.
Offline checks reject requests for `meta.restrict`. The inventory also runs
on Lean 4.37.1 and cannot enforce this restriction across both versions.

### Run the extractor tests

From the Prose root, use Node.js 26 and a trusted Mathlib checkout with the same
Lean toolchain as the experiment. Build `Mathlib.Order.Bounds.Defs`,
`Mathlib.Order.Disjoint`, `Mathlib.Order.MinMax`, `Mathlib.Data.Nat.Basic`, `Mathlib.Order.Basic`,
`Mathlib.Algebra.Order.Ring.Nat`, `Mathlib.Tactic.GCongr`,
`Mathlib.Basic.Real.Basic`, `Mathlib.Topology.Order.LocalExtr` and
`Mathlib.Analysis.SpecialFunctions.Pow.Real` in that checkout first.
Replace the checkout path as needed:

```sh
export LEAN_NUM_THREADS=2
prose_root="$PWD"
(cd packages/prose-lean && lake build)
(cd packages/prose/tests && node --test --test-concurrency=1 \
  inventory.test.ts lean-pilot.test.ts replay.test.ts)
(cd ~/src/mathlib4 && node --test --test-concurrency=1 "$prose_root"/packages/prose/tests/ir*.test.ts)
```

The first test command checks inventory, alignment and replay. The second
includes `ir-options.test.ts` (both frontends), `ir-extremum-laws.test.ts`
(the MinMax article and edited examples) and `ir-error-real.test.ts`
(real bounds in a Mathlib fixture, not the Optimlib file).

The integration tests print [sample conclusions](packages/prose-lean/Tests/Order.lean)
and [proof explanations](packages/prose-lean/Tests/Proof.lean). They skip outside
a Mathlib checkout. For inequalities, Lean inspects the proof term. It reports
a direct hypothesis or a tree of transitivity and [addition steps](packages/prose-lean/Tests/Mixed.lean).
For natural numbers, the experiment distinguishes adding a common quantity on
the left or right from adding two inequalities. It checks the order, addition
and numeral instances, including on aliases of `Nat`. TypeScript checks that
each step connects its premises to its conclusion, then explains each intermediate
inequality before using it. For example, `le_trans (le_trans ab bc) cd` derives
`a ≤ c` first, while `le_trans ab (le_trans bc cd)` derives `b ≤ d` first.

The [tactic examples](packages/prose-lean/Tests/Tactics.lean) compare proofs of the
same statement. The experiment uses the resolved lemmas, not the tactic names.
For example, `gcongr` can prove a common summand unchanged by reflexivity.
For selected [arithmetic certificates](packages/prose-lean/Tests/Arithmetic.lean)
from `omega`, the experiment follows the proof of contradiction to the inequalities
it uses. Lean and TypeScript independently check the weighted sums and integer
rounding steps. A contradiction requires all variables to cancel and a strictly
impossible constant inequality to remain. This summarizes the certificate, not
the tactic script. A certificate can use a proved inequality or establish a
premise of a later step. In either case the explanation gives the intermediate
result before using it.

The experiment expands local `have` bindings and [theorem references](packages/prose-lean/Tests/References.lean)
when Lean supplies a proof body. It substitutes the actual arguments and keeps
the name of each expanded theorem. In a Lean `module`, a regular import can hide
the proof body. The tests compare this case with `import all` of the defining
module. The extractor never changes the imports.

For example, `usingTrans` and `usingGiven` pass different functions to the
same theorem. The first uses transitivity. The second ignores both arguments
and returns a hypothesis. If the function itself is a parameter, as in
`passingThrough`, its type does not say which proof it implements. The module
test also compiles two versions of one theorem. Their public `.olean` files are
byte-identical despite the different proofs. The public file alone cannot
recover those steps. Keep the matching build artifacts, including
`.olean.private`, or use the original source.

The extractor omits the proof explanation if a branch is unsupported or the
expanded proof exceeds 64 steps. This limit includes rule applications and
arithmetic constraint nodes across all branches. Before expanding a proof,
Lean checks its dependencies in the current file for `sorry`. A placeholder
in a helper prevents a proof explanation even if substitution would discard
that argument. An unrelated draft does not block a complete proof.

### Compare a file with Lean's declaration inventory

For [real-valued minimizers](packages/prose-lean/Tests/Minimum.lean), the extractor
can now explain **why the values are equal**, not that the points are equal.
Lean checks that the two hypotheses describe minimizers over the same set. It
checks each use of minimality against the other point's membership and traces
both inequalities into antisymmetry. A proof that uses an equality hypothesis
instead gets a different explanation. An unrecognized proof can still yield a
statement. This experiment does not cover arbitrary optimization problems.

After the build above, run this diagnostic from the Prose root. Use a trusted
Optimlib checkout with its imports built. The example was tested at Optimlib
`a86ad69` with Mathlib `a75e65f` and Lean `4.38.0-rc2`:

```sh
node packages/prose/tools/lean-pilot.ts ~/src/optimlib Optimlib/Problem/Basic.lean
```

The pilot requires the inventory and the extractor to resolve the same module.
It pairs explicit `theorem`, `lemma` and theorem-valued `instance` declarations
with extractor results by source blob, command, full name and UTF-16 selection.
The selection must match the parsed name, even inside `open … in` or
`set_option … in`. For an anonymous instance, the inventory uses the parsed
`instance` keyword, not a preceding attribute or modifier such as `local` or
`scoped`.
Two theorems cannot claim the same identifier. Lean identifies the parent
structure of each projection so the pilot can list projections separately.
If a projection matches `theorem` or `lemma` syntax, the pilot reports the
conflict instead of accepting it as a source theorem. The `unlocated` list
records theorem constants without a source selection, including results that
the compiler generates. They do not count as source theorems. If the pilot
cannot match the parsed declaration name to one checked constant, it reports
the missing selection as an issue. It also flags missing declaration syntax
and selections outside the declaration body. The inventory must confirm that
each matched theorem or projection is a proof and that its source is complete.
Missing status flags or flags that contradict a placeholder, guard or unfinished
declaration are errors. Tool and alignment errors give a nonzero exit status.

#### Minima and maxima in Mathlib

To inspect generated duals, run this example from the Prose root:

```sh
node packages/prose/tools/lean-pilot.ts ~/src/mathlib4 Mathlib/Order/MinMax.lean
```

For `@[to_dual]`, the inventory checks Lean's binder at the attribute and
its parent declaration. The pilot pairs the target with its own proof evidence
in `generated`. For example, `max_idem` is written in the source and `min_idem`
is generated. A shared position does not make a private helper the target.
At Mathlib `a75e65f`, this file has 31 source declarations, 29 generated duals
and eight internal proofs. The extractor can process modules that do not import
`Real`; it does not apply the minimizer rule there.

For these [two order laws](packages/prose-lean/Tests/Idempotence.lean), Lean
checks that the operation comes from the given linear order. It finds
`max_self` in the first proof and `min_self` in the generated proof. It checks
`max_def` and `min_def` separately to explain why both laws hold: each operation
selects one of two arguments, and both arguments are the same element. A
different proof of the same law can yield a statement without an explanation.

For [bounds on a maximum or minimum](packages/prose-lean/Tests/Bounds.lean),
the experiment keeps the hypothesis and follows the actual argument used.
For example, if `c ≤ min(a, b)`, then `c ≤ a` because
`c ≤ min(a, b) ≤ a`. Lean checks the operation, order and both steps of the
chain, even when the generated proof uses transitivity in reverse order.

[Bounds on one argument](packages/prose-lean/Tests/Extremum.lean) can also
give a bound on the extremum. From `a < b` we get `a < b ≤ max(b, c)`, not
`a < b < max(b, c)`. For a non-strict bound proved by an imported lattice
theorem, Lean independently checks the intermediate comparison. The
explanation does not rely on access to the imported theorem's proof.

For [monotonicity](packages/prose-lean/Tests/Monotonicity.lean), Lean checks
which arguments change and which stay fixed. For example, if `a ≤ b`, then
`c ≤ max(c, b)` and `a ≤ b ≤ max(c, b)`. These two bounds give
`max(c, a) ≤ max(c, b)`. For minima, the proof uses a common lower bound.
Lean checks these bounds separately from the cited lattice theorem. A different
proof of the same statement can still leave a proof gap.

For the [distributive laws](packages/prose-lean/Tests/OrderLaws.lean),
Lean checks both cases of the comparison. For example, if `b ≤ c`, then
`max(a, min(b, c))` and `min(max(a, b), max(a, c))` both equal `max(a, b)`.
If `c ≤ b`, both equal `max(a, c)`. For `min(a, b) ≤ max(a, b)`, the article
uses the intermediate element from the proof, which can be either `a` or `b`.

At Mathlib `a75e65f`, the MinMax article gives **35 statements with proofs
out of 60 targets** and lists 25 untranslated theorems. The
[ten new laws](packages/prose-lean/Tests/ExtremumLaws.lean) come in pairs:

- `min_cases` and `max_cases` put equality in the first case. Lean independently
  checks an alternative proof, not a reconstruction of the source automation.
  Citing another theorem's internal proof helper leaves only the statement.
- `min_right_comm` and `max_right_comm` regroup three inputs, swap the last
  two, then undo the regrouping.
- `Monotone.map_min` and `Monotone.map_max` preserve minima and maxima.
  The two `MonotoneOn` laws require both inputs to lie in the given set.
  The two `Antitone` laws reverse the order, exchanging minima and maxima.
  The corresponding `AntitoneOn` laws remain untranslated.

#### Real error bounds in Optimlib

To inspect the [two conditional bounds](packages/prose-lean/Tests/ErrorBounds.lean)
in Optimlib `8f7764c`, build the file's imports first, then run:

```sh
node packages/prose/tools/lean-pilot.ts ~/src/optimlib Optimlib/Analysis/Convergence.lean
```

Both conclude `r ≤ ε` for real numbers with `ε > 0` and a natural number `k`:

- `le_epsilon_of_le_div` assumes `k > 0`, `r ≤ C / k` and `C / ε ≤ k`.
  Multiplying by positive `ε` and dividing by positive `k` gives `C / k ≤ ε`.
  No sign assumption on `C` is needed.
- `le_epsilon_of_le_geometric` assumes `0 < q < 1`, `C > 0`, `r ≤ q^k · C`
  and `ln(ε / C) / ln(q) ≤ k`. Multiplying by the negative natural logarithm
  `ln(q)` reverses the inequality, giving `q^k ≤ ε / C` after exponentiation.
  Here `k` can be zero.

These are two statements with proofs, not a translation of the whole file.
In one local run, the two `--lean` commands ran in parallel and took 1.5 s
for MinMax and 1.7 s for Convergence (Node.js 26.15.1, two Lean threads per
process, imports already built). The pilot also runs a separate inventory.

#### Partial results and file checks

Changed hypotheses can leave a theorem unsupported. A different or incomplete
proof can leave only the statement. In the pilot, `unsupported` and `null`
mark translation gaps, not collection failures.

The underlying `extractFile(input, file, project, expectedModule?, setup?)`
uses the project's module identity but elaborates the supplied text, including
unsaved edits. The pilot passes the inventory's module name for comparison
and shares one [options lookup](#offline-file-options) between the frontends.
The file response (schema 2) includes the file and input
identifier. Each row has an `incomplete` flag. A local definition that depends
on `sorry` sets this flag on theorems that use it. The extractor can retain
their conclusions, but the pilot reports an issue instead of counting them as
checked. A complete theorem with an unsupported proof has `incomplete: false`.
Without arguments, `prose-order` still reads stdin as `Input.lean` and prints a
JSON array.

### Compare unsaved proofs with the offline extractor

This optional test loads a **native plugin** into a dedicated Lean server and
its workers. Use only trusted code and build artifacts. It requires Linux x64,
Bubblewrap (`bwrap`), Elan, Lean `4.38.0-rc2`, and the built Mathlib checkout
above. It does not install the plugin or enable it in any preview.

```sh
prose_root="$PWD"
(cd packages/prose-lean && lake build prose-order Prose:shared)
(cd ~/src/mathlib4 && LEAN_NUM_THREADS=2 node "$prose_root/packages/prose-lean/Tests/Server.mts" --trusted)
```

The server runs with read-only project files and no network. The test changes
in-memory text, not the files on disk. It checks that changing only the proof
changes the explanation, rejects stale or incomplete evidence, and records
30 warm edits. For extrema and the two real error bounds, the test changes
the proof so only the statement remains, then restores the explanation.
It also checks generated duals and a change of intermediate element in a
comparison. When a generated dual shares a selection with an internal proof,
the server requires a unique non-internal theorem and checks that its proof
references the helper under its own name. The helper is not a request target.
The server closes before the offline comparisons. The JSON timings end at
the rendered strings, not at a visible UI update.

## Replay trusted Lean sources

Use Node.js 26 and a trusted Lake project with its imports built under the default `.lake/build/lib/lean` path. Lean can execute project code. The offline tool compares Lean command ranges and environment changes with the document API and shared card renderer. It does not run during editing. Tests use selected files from Optimlib `a86ad69` and Mathlib `a75e65f` with Lean `4.38.0-rc2`. These are **sample results**, not full-library support.

Run from the Prose root. Choose a new output directory for each candidate. Explicit file paths are relative to the source repository and restrict the run to a diagnostic sample. Use `--project` only to sample a dependency of that Lake project.

```sh
replay=packages/prose/tools/replay.ts
out=$(mktemp -d)
node "$replay" ~/src/optimlib "$out/basic" Optimlib/Problem/Basic.lean
node "$replay" ~/src/optimlib/.lake/packages/mathlib "$out/order" \
  Mathlib/Order/MinMax.lean --project ~/src/optimlib
```

For a full inventory, use each clean repository as its own Lake project. Build all required dependencies first. Omit the file list. For example, run two disjoint shards and merge them for each repository:

```sh
for repo in ~/src/optimlib ~/src/mathlib4; do
  dir="$out/${repo##*/}"
  node "$replay" "$repo" "$dir" --shard 1/2
  node "$replay" "$repo" "$dir" --shard 2/2
  node "$replay" "$repo" "$dir" --merge
done
```

Use a local filesystem that supports hard links. Repeat the same command to resume a stopped shard or retry tool errors. A result becomes reusable only after input checks. Failed attempts, including Lean query failures, stay under `.pending` for retry. An unsupported translation alone does not trigger a retry. The manifest pins the source blobs, Git revisions, Lake configuration, effective Lean version, search paths, build metadata and Prose runtime files. It also fingerprints the experiment's Lean sources, build configuration, local Lean artifacts and executable when present. Building the extractor invalidates a replay started without it. Build metadata detects changes on the same machine. It does not prove that the initial build matched its sources. Do not reuse results after changing inputs or rebuilding dependencies. A changed input, invalidated run, incomplete merge or corrupt shard prevents a valid comparison.

Each result file records a source path, Lean commands and constants, article rows, and pairing or rendering issues. Within a file, a pairing includes the command index, full Lean name or anonymous example ordinal, source selection, syntax kind and proof status. A link can have a range or kind mismatch. Inspect both the file and row diagnostics. A shard exit status of zero only means collection succeeded. A merged run exits nonzero for detected gaps, unmatched items or tool errors. Generated declarations and compiler helpers can require manual classification. Even a clean report leaves the articles **unreviewed**: neither rendering nor Lean checking establishes the accuracy of the English.

To compare the historical 221-file survey with newer Git revisions, use `node packages/prose/tools/reconcile.ts ASSETS OPTIMLIB OPTIMLIB_SHA MATHLIB MATHLIB_SHA`. Supply the original `final0.jsonl`, `final1.jsonl`, `unsupported.json` and `summary.json` in `ASSETS`, the two repository roots and full commit IDs. Both repositories must contain the historical Git objects. The JSON output records candidate matches, not verified fixes. To compare two full replay manifests for one library, import `compareVersions` from `packages/prose/tools/reconcile.ts` and pass the older manifest first. It compares Git revisions, the toolchain, Lake manifest digest and available Lean and Node.js versions. It lists new and deleted files, changes at the same path, and moves of unique, unchanged blobs. It does not compare build metadata, search paths or local Prose file digests. It does not carry translation results across revisions.

## Paper rules

For a local instance with a quantified result, Paper checks whether the whole
result is a proposition. If Lean returns an unresolved sort, Paper checks the
type at the start of the same expression and document version. Recognizing a
proof obligation does not mean the proof can be explained.

Edit [paper.json](packages/prose/src/paper.json) to change a fixed sentence or add a rule that uses an existing match. For example, this excerpt describes a closing tactic and a theorem used by `exact`:

```json
{
  "finish": { "norm_num": "Direct calculation gives {target}." },
  "exact": { "add_comm": "By commutativity, {target}." }
}
```

Use nonempty plain text with at most one `{target}`. The renderer inserts the goal as a separate math fragment. `finish` matches a tactic only when the proof state calls for a conclusion. The `exact` commutativity rules require a matching operation, reversed operands and no local hypothesis of the same name. `order` supplies sentences for validated order arguments.

[declarations.ts](packages/prose/src/declarations.ts) binds names and represents mathematical statements independently of their English and TeX rendering in [statements.ts](packages/prose/src/statements.ts). [trace.ts](packages/prose/src/trace.ts) collects evidence from Lean. Keep premise checks in [inference.ts](packages/prose/src/inference.ts) and [minima.ts](packages/prose/src/minima.ts), and combine supported steps in [paper.ts](packages/prose/src/paper.ts). Do not infer meaning from identical TeX or a theorem's short name alone.

Update the expected prose in [paper.test.ts](packages/prose/tests/paper.test.ts) and run `node --test packages/prose/tests/paper.test.ts`. Restart the preview process or rebuild the VS Code extension to load changed rules.

## Automation

```sh
npm run ci
```

GitHub Actions runs this command after `npm ci`. It checks the repository with Biome, then tests and builds all workspaces.

[`prek.toml`](prek.toml) uses the official [Biome hooks](https://github.com/biomejs/pre-commit) to format, organize imports, lint, and apply safe fixes to staged files before each commit. It also uses the official [zizmor hook](https://github.com/zizmorcore/zizmor-pre-commit) with `--pedantic` to audit supported staged YAML files. If a hook changes files, review and stage the changes before retrying the commit.

Run all hooks manually:

```sh
prek run --all-files
```

Keep the Biome hook revision aligned with `@biomejs/biome` in `package.json` and the schema version in `biome.json`. When updating Biome, migrate its configuration with `npm exec -- biome migrate --write`.

GitHub Actions use commit-pinned actions and job-scoped permissions. CI cancels superseded runs. Dependabot waits at least seven days before proposing new dependency versions; security updates are not delayed.

Audit the GitHub Actions and Dependabot configuration:

```sh
prek run zizmor --all-files
```

## Release workflow

Before publishing, update `name`, `repository.url`, and `repository.directory` in each workspace's `package.json`. Put each package's `README.md` and `LICENSE` in its workspace. npm does not include these files from the repository root. Set `"private": true` on any workspace you do not want to publish.

Create and commit a changeset with each releasable change:

```sh
npm run changeset
```

When changesets reach `main`, [`.github/workflows/release.yml`](.github/workflows/release.yml) opens or updates a version pull request. Merging that pull request publishes the updated public packages and creates Git tags and GitHub releases.

Release runs are serialized per branch and do not cancel an active release.

Publishing uses npm trusted publishing. Configure each public package's trusted publisher with this GitHub repository and the `release.yml` workflow. Also allow GitHub Actions to create pull requests in the repository's Actions settings.

### GitHub changelog

[Changesets](https://github.com/changesets/changesets/tree/main/packages/changelog-github) links changelog entries to commits, pull requests, and authors during versioning.
GitHub Actions supplies `GITHUB_REPOSITORY` automatically.
Configure the repository's `PAT_TOKEN` secret for the release workflow, which passes it to Changesets as `GITHUB_TOKEN`.

To run `npm run changeset -- version` locally, set `GITHUB_REPOSITORY` to `owner/repo` and provide `GITHUB_TOKEN` with access to that repository.

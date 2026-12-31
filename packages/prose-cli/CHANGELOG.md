# lean-prose

## 1.0.0

### Major Changes

- [#15](https://github.com/narumiruna/lean-prose/pull/15) [`853607f`](https://github.com/narumiruna/lean-prose/commit/853607f1c639043f1c5c643fa176be035563e17b) Thanks [@narumiruna](https://github.com/narumiruna)! - Rename AsMath to Prose. Import @narumitw/prose instead of asmath, use the prose command from lean-prose, run /prose in Pi, and install the new narumiruna.vscode-lean-prose extension. Update links and keybindings; old command names are not aliases.

### Minor Changes

- [#16](https://github.com/narumiruna/lean-prose/pull/16) [`aaaed6a`](https://github.com/narumiruna/lean-prose/commit/aaaed6a8d66e755317b916b0fbdedea808215db0) Thanks [@narumiruna](https://github.com/narumiruna)! - Install the prose CLI from a local lean-prose tarball with Bun. The default Markdown command now includes the renderer and runs outside a source checkout. Use a checkout with a built extractor for --lean.

- [#18](https://github.com/narumiruna/lean-prose/pull/18) [`2fb5472`](https://github.com/narumiruna/lean-prose/commit/2fb5472711437fc85b06095206524dd544141ed4) Thanks [@narumiruna](https://github.com/narumiruna)! - Add optional Prose: docstring readings to checked Paper articles. Reuse Lean-confirmed arguments in definitions, hypotheses, conclusions and #check without changing the proof or the experimental --lean renderer.

- [#22](https://github.com/narumiruna/lean-prose/pull/22) [`3d91151`](https://github.com/narumiruna/lean-prose/commit/3d91151b333f9f766a7cde7b2510bb3597dc0177) Thanks [@narumiruna](https://github.com/narumiruna)! - Read 22 more Mathlib definitions in checked articles, including injectivity and surjectivity on sets, monotonicity, and order bounds.

- [#20](https://github.com/narumiruna/lean-prose/pull/20) [`9ec0760`](https://github.com/narumiruna/lean-prose/commit/9ec07603ed3d7d698ba73da80ab1dbd276bf02c1) Thanks [@narumiruna](https://github.com/narumiruna)! - Read supported imports from pinned Mathlib and Optimlib versions in checked Paper articles. Keep ordinary formulas when a definition or its source cannot be verified.

- [#13](https://github.com/narumiruna/lean-prose/pull/13) [`09593e1`](https://github.com/narumiruna/lean-prose/commit/09593e17d310dffe61eb6956295e3d73d23e7b32) Thanks [@narumiruna](https://github.com/narumiruna)! - Explain ten more minimum and maximum laws and two real error bounds with `--lean`. Use the owning Lake project's file options for offline checking and recognize proof-valued local instances more accurately.

- [#12](https://github.com/narumiruna/lean-prose/pull/12) [`4f96f4f`](https://github.com/narumiruna/lean-prose/commit/4f96f4fa24835a362dc633458d643635bc9e2495) Thanks [@narumiruna](https://github.com/narumiruna)! - Explain why increasing one or both arguments cannot decrease a maximum or minimum in `prose --lean` and `leanFileToMarkdown`.

- [#6](https://github.com/narumiruna/lean-prose/pull/6) [`b8a5936`](https://github.com/narumiruna/lean-prose/commit/b8a59366cee3f5785f9b37710f1dd410c2b9b52d) Thanks [@narumiruna](https://github.com/narumiruna)! - Print a Lean file as a Markdown article with the new prose command or the fileToMarkdown API from @narumitw/prose/markdown.

- [#12](https://github.com/narumiruna/lean-prose/pull/12) [`36eab74`](https://github.com/narumiruna/lean-prose/commit/36eab747cb1ab9f52f50520adf74b081adbe0a23) Thanks [@narumiruna](https://github.com/narumiruna)! - Explain how maxima and minima distribute over each other and why the minimum is at most the maximum in `prose --lean` and `leanFileToMarkdown`.

- [#11](https://github.com/narumiruna/lean-prose/pull/11) [`a8abc4d`](https://github.com/narumiruna/lean-prose/commit/a8abc4d6fac73a64b7add50b6dd49d427055c9e8) Thanks [@narumiruna](https://github.com/narumiruna)! - Use prose --lean to translate supported theorems and their proofs from checked Lean proof terms. The default Markdown command is unchanged.

- [#21](https://github.com/narumiruna/lean-prose/pull/21) [`224c7fc`](https://github.com/narumiruna/lean-prose/commit/224c7fc05f42793b4d011db5477f98e5b9102cb1) Thanks [@narumiruna](https://github.com/narumiruna)! - Add `prose coverage` to report checked uses of imported definitions and rank missing Lexicon readings by the number of statements they could improve.

### Patch Changes

- [#19](https://github.com/narumiruna/lean-prose/pull/19) [`69ce19b`](https://github.com/narumiruna/lean-prose/commit/69ce19bb8202007b4e5b626a0a9c0f05164441ea) Thanks [@narumiruna](https://github.com/narumiruna)! - Keep a valid final reading when an earlier docstring paragraph mentions `Prose:` mid-sentence.

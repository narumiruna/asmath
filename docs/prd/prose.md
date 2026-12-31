# Prose: author-defined readings for Lean

**Status:** Draft for product and engineering review.

**Proposal:** Let authors give a Lean definition an optional **reading** (a phrase for a mathematical concept). When a reader runs `prose Example.lean`, Prose substitutes the actual arguments into the phrase wherever it recognizes a direct application in the same file. Without a reading, it keeps the mathematical formula.

## Problem

A reader who sees `InRange 0 9 k` must find the definition to learn which argument is the value and whether the endpoints are included. The author knows how to say this: “$k$ lies in the closed interval $[0, 9]$.” Today, adding support for a new concept can require a change to the renderer. Writing an explanation at every use instead makes it easy for those explanations to disagree.

The [CLI](../../packages/prose-cli/README.md) is now `prose`. An earlier local prototype recognized `Read as:` in the same file and printed a separate reading after the definition. The [checked Paper implementation](../../README.md#author-defined-readings) uses `Prose:` with [Verso inline math](https://verso.lean-lang.org/doc/latest/Verso-Markup/) and integrates the reading into the sentence. Registry installation below is a target, not an instruction for this checkout.

## Goals and non-goals

- Let a Lean author introduce a concept in ordinary mathematical English without changing Prose, Lean, or an upstream library.
- Let readers follow definitions and theorem statements without knowing the author's identifiers. Keep the original formulas and source accessible.
- Give the same reading in Markdown, the browser preview, and the VS Code preview for the same revision. Keep rendering local, without model calls.

The first release does not infer English from arbitrary identifiers, translate every proof, or certify the author's wording. It does not require an external dictionary, changes to Lean or Mathlib, or changes to the experimental `--lean` translator.

## Requirements

### Reader and author experience

The command is `prose Example.lean`. The CLI package is `lean-prose`, not `prose`. The [local tarball](../../packages/prose-cli/README.md#install-a-local-tarball-with-bun) supports the default article. The target workflow after publication is:

```sh
bun add -g lean-prose
prose Example.lean
prose Example.lean > Example.md
```

Lean can execute code. Use a trusted file and project, with Lean installed and the project's imports built. This example enables Verso so Lean can display the math in its own documentation. It needs no Prose import or custom plugin.

```lean
set_option doc.verso true

/--
Membership in a closed interval.

Prose: $`x` lies in the closed interval $`[lo, hi]`.
-/
def InRange (lo hi x : Nat) : Prop :=
  lo ≤ x ∧ x ≤ hi

/-- Prose: $`k` is a decimal digit. -/
def IsDigit (k : Nat) : Prop :=
  InRange 0 9 k

theorem digit_bound (k : Nat) (h : IsDigit k) : k ≤ 9 :=
  h.2

variable (k : Nat)
#check InRange (x := k + 1) (hi := 9) (lo := 0)
#check InRange 0 9
```

Expected article excerpts, in source order:

> **Definition 1.** Let $\text{lo}, \text{hi}, x \in \mathbb{N}$. We say that $x$ lies in the closed interval $[\text{lo}, \text{hi}]$ if and only if $\text{lo} \le x \land x \le \text{hi}$.
>
> **Definition 2.** Let $k \in \mathbb{N}$. We say that $k$ is a decimal digit if and only if $k$ lies in the closed interval $[0, 9]$.
>
> **Theorem 1.** Let $k \in \mathbb{N}$. Suppose that $k$ is a decimal digit. Then $k \le 9$.

### Writing a reading

Put the reading on one line in the final paragraph of a `def` or `abbrev` docstring. Start it with `Prose:` followed by a space. Earlier paragraphs are ordinary documentation. To Lean, `Prose:` is text. Verso marks the math spans. Only Prose interprets the parameter names in those spans as slots for arguments.

Use plain text and these forms of inline math:

- **Parameter:** `` $`x` `` refers to the explicit parameter named `x`. Text outside math spans is never substituted.
- **Interval:** `` $`[lo, hi]` `` is one formula, not a Lean list. Both endpoints are slots. Use `[` or `(` on the left and `]` or `)` on the right, without backslashes.
- **Set operation:** `` $`A ∩ B` `` and `` $`A ∪ B` `` each have two slots. Group compound operands to preserve the order of operations.

Use every explicit parameter at least once, in any order. A repeated slot always denotes the same argument. An unknown name, a missing parameter, or unsupported markup disables the entire reading. Prose builds formulas from the recognized forms and arguments. It must not pass arbitrary author text to a TeX or HTML renderer.

### Applying a reading

Use Lean's result for the current revision to identify the declaration, match arguments to parameters, and determine the result type. Do not count source tokens or match a short name alone. Implicit and instance arguments do not occupy slots.

For example, Lean maps the named `#check` above to `lo = 0`, `hi = 9`, and `x = k + 1`. The expression $k + 1$ stays together: “$k + 1$ lies in the closed interval $[0, 9]$.”

For a partial application, introduce a missing input only in `#check` and only if all of these conditions hold:

- All parameters are explicit and have no defaults.
- Positional arguments supply all but the last parameter.
- Lean confirms that the result is a predicate of one argument.

For `#check InRange 0 9`, describe a predicate on natural numbers that holds for $x$ exactly when $x$ lies in $[0, 9]$. Choose a fresh name such as $x'$ if $x$ already occurs in an argument.

### Without a reading

Apply readings independently at each use. Never infer wording from a declaration's name.

- **Only `InRange` has a reading:** Definition 2 reads “The condition $\text{IsDigit}(k)$ means that $k$ lies in the closed interval $[0, 9]$.” The theorem still assumes $\text{IsDigit}(k)$. The phrase “is a decimal digit” does not appear.
- **Neither definition has a reading:** Keep both defining formulas, $\text{lo} \le x \land x \le \text{hi}$ and $\text{InRange}(0, 9, k)$. Keep $\text{IsDigit}(k)$ as the theorem's hypothesis. Ordinary docstrings do not change these statements.

If a reading is invalid or Lean cannot confirm the argument mapping, show the same result as if that reading were absent. If the usual renderer cannot show a formula, retain the source or a visible gap. This fallback does not suppress Lean errors.

### Acceptance criteria for the first release

| ID  | Requirement                                                                                                                  | Acceptance check                                                                                                                                                                                                                            |
| --- | ---------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| P1  | Install `prose` and preserve the CLI's Markdown and error behavior.                                                          | In a clean environment, both invocations after installation exit 0 and produce the same Markdown without starting a preview. Invalid usage exits 2. File, tool, or Lean errors exit 1 with a diagnostic on stderr and no article on stdout. |
| P2  | Use one final `Prose:` paragraph with Verso inline math, without a custom Lean plugin.                                       | Check the example with `def` and `abbrev`. Lean accepts the unescaped interval. Moving the paragraph before other text or duplicating it disables the reading.                                                                              |
| P3  | Bind positional and named arguments to the declaration Lean resolves. Support repeated and reordered slots.                  | The named `#check` and `InRange 0 9 (k + 1)` give the same sentence. Repeating a slot repeats the whole expression. A local parameter named `InRange` never inherits the reading.                                                           |
| P4  | Combine readings in definitions and reuse them in hypotheses, conclusions, and `#check`. Distinguish predicates from values. | Render the excerpts above. A conclusion `IsDigit n` reads “$n$ is a decimal digit.” A value definition `def answer : Nat := twice 21` keeps its result type and never uses “if and only if.”                                                |
| P5  | Preserve grouping and endpoint choices. Do not execute markup from a reading.                                                | Render each of $[a,b]$, $(a,b)$, $[a,b)$, and $(a,b]$ as one formula. Substituting $S \cup T$ for $A$ in $A \cap B$ gives $(S \cup T) \cap B$. Reject raw HTML and unsupported TeX.                                                         |
| P6  | Describe only the supported partial predicates. Do not invent an input for a complete application.                           | `#check InRange 0 9` introduces no unrelated $k$. `#check InRange 0 0xFF` has type `Nat → Prop` with upper bound 255. With `v : Vector Nat 1`, `v[0]` in `#check InRange 0 v[0]` is one argument, not two.                                  |
| P7  | Preserve the ordinary output when a reading is absent or unsafe. Never drop a condition.                                     | Check both cases under **Without a reading**. Compare a missing parameter, unknown slot, ambiguous name, and unsupported partial application with the same use without its reading.                                                         |
| P8  | Keep metadata out of sentences and preserve the original source. Apply edits only to the current revision.                   | Change only “is a decimal digit.” The definition and theorem update in both previews and regenerated Markdown. No `Prose:` label appears in the article. **Lean source** shows the exact docstring and declaration.                         |
| P9  | Keep author wording separate from proof evidence. Lean checks the source, not the English.                                   | Changing only a reading cannot add a proof, remove a proof gap, or change a completion mark. Replacing `h.2` with `sorry` must not yield a completed proof, even when the statement reads well.                                             |

## Success measures

- **Author effort:** Give an author a new predicate with no built-in reading. Check whether editing only its docstring changes the definition and later uses without a renderer change.
- **Reader comprehension:** Show the article without Lean source. Ask which values count as digits, whether both endpoints count, and what the theorem assumes and concludes. Record wrong or missing answers separately from rendering failures.
- **Fidelity:** Compare each supported use with its Lean arguments and each unsupported use with the unannotated baseline. Report incorrect substitutions, omissions, and safe fallbacks separately. A successful CLI exit is not a measure of translation coverage.

## Dependencies and open questions

- **Resolution:** The CLI and previews use the file worker's checked snapshot on supported POSIX toolchains. When this evidence is missing, previews use the fallback in P7, not results from an earlier revision. Native Windows and other Lean versions need separate validation.
- **Compatibility:** Should the new release also recognize `Read as:` and the `asmath` command during migration?
- **Distribution:** The CLI bundles the default renderer; the library remains a separate workspace. Check for an existing `prose` command before installing because the [unrelated npm package `prose`](https://www.npmjs.com/package/prose) also installs one.
- **Imported definitions:** A later proposal could combine imported docstrings with a project dictionary (_Lexicon_) for libraries that authors cannot edit. Before expansion, decide how to match signatures, handle changes in dependencies, and resolve conflicting readings. A test case should use two imported definitions with the same short name and apply a dictionary entry to only one, without modifying either library. The [Lexicon v1 proposal](lexicon.md) covers the dictionary and leaves imported docstrings out of scope.

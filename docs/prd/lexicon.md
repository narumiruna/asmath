# Prose Lexicon v1: readings for imported Lean definitions

**Status:** Partial v1. See [verified revisions and limitations](../../README.md#imported-readings). Mathlib and Optimlib have reviewed entries. CSLib still needs a prepared consumer and verification.

**Proposal:** A reader runs `prose Example.lean` in a trusted project. For a supported use of `Nat.Prime n`, the article can say “$n$ is prime.” The reader does not edit Mathlib, add a `Prose:` comment, install a dictionary or contact a service.

## Problem

[Author-defined readings](../../README.md#author-defined-readings) work when a definition and its use are in the same file. Most readers cannot add comments to the libraries they import. A phrase copied into the renderer would tie library updates to code changes. Matching names alone could apply the right phrase to the wrong definition.

A **Lexicon** is a collection of reviewed English phrases for imported definitions. One project can use several libraries. For example, [CSLib depends on Mathlib](https://github.com/leanprover/cslib/blob/d71c08053db092d20366deb8ea5a710a04f8cfc2/lakefile.toml#L15-L21). A phrase belongs to the package that defines the concept, not every package that imports it.

## Goals and non-goals

**Agreed scope:** Keep the data in this repository under `lexicon/`. Group JSON Lines files by Lake package and defining Lean module. Let AI agents maintain the phrases. Validate them with Lean and Prose. Ship the data with Prose. Support multiple libraries, including Mathlib, CSLib and Optimlib, without library-specific rendering rules.

The rest of this draft proposes the v1 contract. It does not require full coverage of any library. It excludes a separate repository or npm package, registry, database, runtime downloads, project overrides, imported docstring discovery and changes to the experimental `--lean` renderer. A reading describes a statement; it is never proof evidence.

## Requirements

### Reader experience

On a supported toolchain, with the matching Mathlib dependency already built, use this `Example.lean`:

```lean
import Mathlib.Data.Nat.Prime.Defs

def PrimeCopy (n : ℕ) : Prop := Nat.Prime n

#check Nat.Prime 7
#check Nat.Prime (p := 7)

theorem keepPrime (n : ℕ) (h : Nat.Prime n) : Nat.Prime n := h
```

The definition explains its condition using “$n$ is prime.” Both checks produce the same phrase, “$7$ is prime.” The theorem uses the phrase in both its assumption and conclusion. `#check` reports a type, not a proof of primality. Without a compatible entry, retain the ordinary Paper article.

### Vocabulary and file layout

Paths are relative to the repository root. The CSLib paths illustrate the proposed layout; create files only for modules with reviewed entries.

```text
lexicon/
  mathlib/
    manifest.json
    Mathlib/Data/Nat/Prime/Defs.jsonl
    Mathlib/Data/Set/Operations.jsonl
  cslib/
    manifest.json
    Cslib/Foundations/Semantics/LTS/Basic.jsonl
  optimlib/
    manifest.json
    Optimlib/Algorithm/BranchAndBound.jsonl
```

For example, `lexicon/mathlib/Mathlib/Data/Set/Operations.jsonl` could contain:

```jsonl
{"name":"Set.EqOn","reading":"$`f₁` and $`f₂` agree on $`s`."}
{"name":"Set.MapsTo","reading":"$`f` maps $`s` into $`t`."}
```

- Each UTF-8 line is one JSON object with exactly two nonempty string fields. `name` is the fully qualified Lean declaration name. `reading` is the phrase alone, without `Prose:` or a line break. Sort by name for stable changes. Reject duplicate fields and duplicate declarations within a package, even across files.
- Use the [existing reading grammar](prose.md#writing-a-reading). Use every explicit parameter at least once. Allow repetition and reordering. Never use implicit parameters or instances as slots. Do not accept arbitrary Markdown, HTML or TeX.
- Keep origin, version and validation data out of the phrases. Generate a package manifest that identifies the source, Lake package, reviewed Git revision, Lean toolchain and format version. Generate the lookup index from validated records. A change to the checked signature or definition must invalidate the previous match even if the full name is unchanged.

### Selection, compatibility and fallback

1. Ask Lean which declaration the application refers to in the **current checked revision**. Local definitions retain the existing same-file `Prose:` rules. A local binder or declaration never inherits an imported phrase, even if it has no valid reading.
2. For an imported `def` or `abbrev`, require a unique match for the owning package source, defining module and full declaration name. A re-export does not change the owner. `Nat` is not a package hint for `Nat.Prime`.
3. For v1, require a reviewed package revision and toolchain, plus matching declaration evidence. Check each package independently against the project's actual dependencies. Never choose a nearby version or resolve conflicts by load order. An incompatible Mathlib entry does not by itself invalidate a separately verified CSLib entry.
4. Apply the shared [argument and fallback rules](prose.md#applying-a-reading) to supported direct uses in definition bodies, hypotheses, conclusions and `#check`. Keep arguments grouped, preserve every assumption and never hide an explicit instance override. Retain the existing limits on partial predicates.
5. If the identity, compatibility or argument mapping is uncertain, use ordinary Paper for the affected use. Keep other valid readings. Do not replace an existing proof explanation, hide a gap, suppress diagnostics or change a completion mark. An unavailable dictionary must not prevent ordinary rendering.

### Agent maintenance

The maintainer selects a trusted, prepared library revision. Tooling reports the defining module, declaration, explicit parameters and changed or missing entries. The agent edits the relevant JSONL lines. Validation identifies the package, file, line or declaration and reason for each failure. A library update distinguishes moved, removed and changed definitions from unchanged ones. Do not silently carry a reading over to a new meaning.

Review the English independently against the definition before including it in a bundle. Lean checks the application, not the wording. For example, swapping `s` and `t` in `Set.MapsTo` passes a slot check. The constant function with value 1 maps $\{0\}$ into $\{1\}$ but not the reverse. The review must distinguish these readings.

### Acceptance criteria

| ID  | Requirement                                          | Acceptance check                                                                                                                                                                                                                                             |
| --- | ---------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| L1  | Use imported readings without modifying the project. | Render the example with no local label. Confirm the body, both checks and both theorem sites use the intended phrase. No library or input file changes.                                                                                                      |
| L2  | Resolve by origin, not spelling.                     | Import two definitions with the same short name. Give only one an entry. Check both, a re-export and a local shadow. Only uses of the intended imported declaration receive the phrase.                                                                      |
| L3  | Compose multiple packages independently.             | Show a real entry from each of Mathlib, CSLib and Optimlib in compatible projects. Use two packages together in one fixture. Invalidate one package and keep the other reading.                                                                              |
| L4  | Reject stale or conflicting data.                    | Change source identity, revision, toolchain, binder order, result type or only the definition body. Test a moved definition and duplicate entries. Validation reports each problem; no stale or arbitrarily chosen phrase appears.                           |
| L5  | Preserve argument meaning.                           | Compare named and positional uses, a repeated slot, compound arguments and a supported partial `#check`. Compare unsafe defaults, hidden overrides and ambiguous mappings with ordinary output.                                                              |
| L6  | Preserve local readings and proof evidence.          | Mix local and imported readings in one statement. Remove each independently. Compare formulas, source, proof blocks, gaps and completion marks with controls, including `sorry`.                                                                             |
| L7  | Maintain entries without editing the renderer.       | Add a phrase to an existing package, validate and rebuild. Only intended uses change. Reject malformed JSON, invalid slots and unsafe markup. Record the independent direction check for `Set.MapsTo`.                                                       |
| L8  | Distribute one consistent, local experience.         | Compare checkout Markdown, an installed CLI tarball, the browser, Pi and the VS Code preview. Check a saved and an unsaved revision. Discard stale replies. No new checks of untrusted or unchecked inputs, network requests, model calls or source imports. |
| L9  | Fail safely.                                         | With missing assets, unsupported workers or unmatched imports, compare with ordinary Paper. A Lean error still returns exit 1 and no CLI article. Invalid usage still returns exit 2. `--lean` remains independent.                                          |

## Success measures

- Report reviewed entries and rendered use sites **per package and revision**. Count eligible uses, successful substitutions, safe fallbacks and incorrect substitutions separately. Do not count a fallback as coverage.
- Compare a phrase-only change and a dependency update. Record which files the agent edited, which entries required review and whether unrelated articles changed.
- Compare time to the first checked article and a subsequent edit with and without a match. Report the environment and measured difference. Do not infer comprehension or speed from successful validation.

## Dependencies and open questions

- The [current worker](../../packages/prose/src/ReadingWorker.lean) checks local applications. Verify that it can establish imported ownership and detect changed definitions on the supported toolchains without another elaboration. If not, keep those uses on ordinary Paper.
- Can a checkout, local path dependency or fork supply sufficient origin and revision evidence? Until demonstrated, do not treat a package name, namespace or directory as proof of compatibility.
- Which revisions should ship first? Record each tested combination, including transitive dependencies. A source example alone is not a claim of support.

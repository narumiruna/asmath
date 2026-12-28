# AsMath

**Write Lean. Read mathematics.** Preview Lean statements and proofs in a local browser without model calls.

- [`asmath`](packages/asmath) reads Lean source, queries the Lean language server, watches files, and serves the preview. It does not require Pi.
- [`pi-asmath`](packages/pi-asmath) connects the preview to Pi commands, messages, and edits. See the [Pi guide](packages/pi-asmath/README.md) for setup and commands.

Run `npm ci` at the repository root. In a trusted Pi session here, run `/reload` and then `/asmath`.

To use the preview without Pi, run this example from the repository root with Node.js 22.19 or later:

```sh
node --input-type=module <<'NODE'
import { createPreview } from "asmath"

const preview = createPreview(process.cwd())
preview.update({ name: "Example", code: "example : 1 = 1 := by rfl" })
console.log(await preview.open())
NODE
```

Open the printed URL and keep it private. Press Ctrl+C to stop the example. Only open files or check snippets you trust: Lean can execute code.

`open(path)` watches a project file and checks it on open and save. `open()` follows the latest snippet from `update(source)` or `updateFile(path)` without checking it. Call `check()` to check the current source once and `close()` to stop the server and watcher.

## Human workflow

Install [prek](https://prek.j178.dev/installation/) and Lean 4 (`lean` on `PATH` for integration tests), then install dependencies and enable the Git hooks. prek manages the Biome and zizmor hook environments:

```sh
npm install
prek install
npm run build
```

For an existing Husky checkout, run `git config --local --unset core.hooksPath` before `prek install`.

## Workspaces

Run commands from the repository root. npm workspaces share a single `package-lock.json`. `npm run build` type-checks both workspaces. Node.js and Pi load the TypeScript sources directly.

`npm test` runs all workspace tests. To test one workspace:

```sh
npm test --workspace asmath
npm test --workspace pi-asmath
```

The optional Optimlib test looks for compiled modules in the working directory. To run it from an Optimlib checkout after building `Optimlib.Cone.SecondOrder.Complementarity`:

```sh
node --test /path/to/asmath/packages/asmath/tests/paper.test.ts
```

To add a package:

1. Create a directory under `packages/` with `package.json`, `tsconfig.json`, `src/`, and `tests/`.
2. Give the package a unique `name` and set `repository.directory` to its path from the repository root.
3. Run `npm install` at the root and commit the updated `package-lock.json`.

Each package extends [`tsconfig.base.json`](tsconfig.base.json).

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

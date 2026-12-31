import { mkdir, writeFile } from "node:fs/promises"
import { delimiter, join } from "node:path"
import type { TestContext } from "node:test"
import type { ObservedSite } from "../src/reading-uses.ts"
import { commitFixture, lexiconFixture } from "./lexicon-fixture.ts"

const extraCode = `import Beta.Basic

theorem shared (𝕟 : Nat) (h g : Beta.Good 𝕟) : Beta.Good 𝕟 := by
  have _ : Beta.Good 𝕟 := g
  exact h

-- #check Beta.Good 2
#check Beta.Good
#check ¬ Beta.Good 4
`

export async function coverageFixture(t: TestContext) {
  const fixture = await lexiconFixture(t)
  const { root } = fixture
  const extraPath = join(root, "Unlisted.lean")
  await writeFile(extraPath, extraCode)
  await writeFile(join(root, ".gitignore"), "/.lake/\n")
  commitFixture(
    root,
    ["lake-manifest.json", "Bridge.lean", "Example.lean", "Unlisted.lean"],
    "https://github.com/example/consumer",
  )
  return { ...fixture, extraPath, extraCode }
}

// Simulate Lake's saved-file setup and the normal server lookup used by inspect.
export async function coverageEnv(root: string, env: NodeJS.ProcessEnv) {
  const bin = join(root, ".lake/bin")
  await mkdir(bin, { recursive: true })
  await writeFile(
    join(bin, "lake"),
    `#!/bin/sh
case "$1" in
  --no-build) [ "$#" = 4 ] && [ "$2" = --no-cache ] && [ "$3" = setup-file ] || exit 1 ;;
  setup-file) [ "$3" = - ] && IFS= read -r header || exit 1 ;;
  *) exit 1 ;;
esac
printf '%s\\n' '{"name":"_unknown","isModule":false,"importArts":{},"options":{},"plugins":[],"dynlibs":[]}'
`,
    { mode: 0o755 },
  )
  return { ...env, LAKE: join(bin, "lake"), PATH: `${bin}${delimiter}${env.PATH}` }
}

// All sites here fit on one line. Positions are zero-based UTF-16, including 𝕟.
// `supported` means the worker can supply an application, not that Paper renders it.
function site(
  line: number,
  character: number,
  role: ObservedSite["role"],
  start: number,
  end: number,
  target: string,
  supported = true,
) {
  return {
    owner: { line, character },
    role,
    range: { start: { line, character: start }, end: { line, character: end } },
    target,
    supported,
  }
}

export const coverageLedger = {
  "Bridge.lean": [],
  "Example.lean": [
    site(2, 4, "body", 33, 45, "Alpha.Good"),
    site(3, 0, "check", 7, 19, "Alpha.Good"),
    site(4, 0, "check", 7, 26, "Alpha.Good"),
    site(5, 8, "hypothesis", 32, 44, "Alpha.Good"),
    site(5, 8, "conclusion", 48, 60, "Alpha.Good"),
    site(7, 0, "check", 7, 18, "Beta.Good"),
    site(8, 0, "check", 7, 20, "Alpha.Good"), // Bridge.Good is a re-export.
    site(12, 0, "check", 7, 13, "Alpha.Good"),
    site(18, 0, "check", 7, 13, "Beta.Good"),
    // Ignore the shadowing binder, Mix.Good and the nested call in the conjunction.
    site(24, 8, "hypothesis", 42, 54, "Alpha.Good"),
    site(27, 0, "check", 7, 28, "Alpha.Above"),
    site(28, 0, "check", 7, 41, "Alpha.Above"),
    site(29, 0, "check", 7, 20, "Alpha.Above"),
    site(30, 4, "body", 20, 34, "Alpha.Twice"),
    site(31, 0, "check", 7, 21, "Alpha.Twice"),
    site(32, 0, "check", 7, 24, "Alpha.Defaulted", false),
    site(33, 0, "check", 7, 26, "Alpha.Defaulted", false),
    site(36, 0, "check", 7, 23, "Alpha.AtMost"),
    site(37, 0, "check", 7, 42, "Alpha.AtMost", false),
  ],
  "Unlisted.lean": [
    site(2, 8, "hypothesis", 33, 45, "Beta.Good"),
    site(2, 8, "conclusion", 49, 61, "Beta.Good"),
  ],
}

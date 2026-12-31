import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { existsSync, readFileSync } from "node:fs"
import type { Block } from "../src/paper.ts"

// Opt in by running from the trusted, prepared Optimlib checkout. Never search for a project.
function preparedProject() {
  const mathlib = ".lake/packages/mathlib"
  const rev = "a75e65fc89ab867c3d7046a4b7bf28f7ce57eff9"
  if (
    process.platform === "win32" ||
    process.env.LEAN_WORKER_PATH !== undefined ||
    !existsSync("Optimlib.lean") ||
    !existsSync(`${mathlib}/.lake/build/lib/lean/Mathlib/Data/Nat/Prime/Defs.olean`)
  )
    return false
  try {
    const lock = JSON.parse(readFileSync("lake-manifest.json", "utf8"))
    const dep = lock.packages.find((p: { name: string }) => p.name === "mathlib")
    const head = (dir: string) =>
      execFileSync("git", ["-C", dir, "rev-parse", "HEAD"], { encoding: "utf8" }).trim()
    return (
      lock.name === "optimlib" &&
      dep?.type === "git" &&
      dep.url === "https://github.com/leanprover-community/mathlib4" &&
      dep.rev === rev &&
      head(".") === "31707b606f358912fdd1853aa223db17aaa7c8f1" &&
      head(mathlib) === rev &&
      readFileSync("lean-toolchain", "utf8").trim() === "leanprover/lean4:v4.38.0-rc2" &&
      execFileSync("lean", ["--version"], { encoding: "utf8" }).startsWith(
        "Lean (version 4.38.0-rc2,",
      )
    )
  } catch {
    return false
  }
}

export const hasLexiconProject: boolean = preparedProject()

export const primeExample = `import Mathlib.Data.Nat.Prime.Defs

def PrimeCopy (n : ℕ) : Prop := Nat.Prime n

#check Nat.Prime 7
#check Nat.Prime (p := 7)

theorem keepPrime (n : ℕ) (h : Nat.Prime n) : Nat.Prime n := h`

// Compare the visible sentences, including math runs, without matching source or metadata.
export function assertPrimeReadings(
  entries: { code: string; paragraphs?: Block[]; hasProof: boolean }[],
  value = 7,
) {
  assert.deepEqual(
    entries.map((e) => e.code),
    primeExample.replaceAll("7", String(value)).split("\n").slice(2).filter(Boolean),
  )
  assert.deepEqual(
    entries.map((e) => e.hasProof),
    [false, false, false, true],
  )
  const sentences = entries.map(({ paragraphs }) =>
    paragraphs?.map((block) => {
      if (!("paragraph" in block)) return block
      return block.paragraph
        .map((run) => (typeof run === "string" ? run : `$${run.math}$`))
        .join("")
    }),
  )
  const intro = "Let $n \\in \\mathbb{N}$."
  const check = `$${value}$ is prime.`
  assert.deepEqual(sentences, [
    [intro, "The condition $\\text{PrimeCopy}(n)$ means that $n$ is prime."],
    [check],
    [check],
    [intro, "Suppose that $n$ is prime.", "Then $n$ is prime."],
  ])
}

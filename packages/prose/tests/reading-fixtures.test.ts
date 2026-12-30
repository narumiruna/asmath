import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { readFileSync } from "node:fs"
import test from "node:test"

// Match each result to its #check even when two commands print the same application.
function checkFixture(file: string, expected: Record<string, string>) {
  const input = readFileSync(new URL(`fixtures/${file}`, import.meta.url), "utf8")
  const source = input.split(/\r?\n/)
  const output = execFileSync("lean", ["--stdin", "--json"], { input, encoding: "utf8" })
  const pending = new Map(Object.entries(expected))
  for (const line of output.trim().split(/\r?\n/)) {
    const { pos, severity, data } = JSON.parse(line)
    const command = source[pos.line - 1]
    assert.equal(severity, "information", data)
    assert.equal(data, pending.get(command), command)
    pending.delete(command)
  }
  assert.deepEqual([...pending.keys()], [], "Missing #check results")
}

test("the PRD example checks a named application and a partial predicate", () => {
  checkFixture("Prose.lean", {
    "#check InRange (x := k + 1) (hi := 9) (lo := 0)": "InRange 0 9 (k + 1) : Prop",
    "#check InRange 0 9": "InRange 0 9 : Nat → Prop",
  })
})

test("Lean checks the reading cases, including applications that must not introduce an input", () => {
  checkFixture("ReadingCases.lean", {
    "#check InRange (x := k + 1) (hi := 9) (lo := 0)": "InRange 0 9 (k + 1) : Prop",
    "#check InRange 0 9 (k + 1)": "InRange 0 9 (k + 1) : Prop",
    "#check digit_of_bounds": "digit_of_bounds (n : Nat) (h g : InRange 0 9 n) : IsDigit n",
    "#check shadow":
      "shadow (InRange : Nat → Nat → Nat → Prop) (h : InRange 0 9 7) : InRange 0 9 7",
    "#check Other.InRange (hi := 9) (x := k) (lo := 0)": "Other.InRange k 0 9 : Prop",

    "#check InRange 0 0xFF": "InRange 0 255 : Nat → Prop",
    "#check InRange 0 v[0]": "InRange 0 v[0] : Nat → Prop",
    "#check InRange x 9": "InRange x 9 : Nat → Prop",
    "#check InRange 0": "InRange 0 : Nat → Nat → Prop",
    "#check InRange (hi := 9) (lo := 0)": "InRange 0 9 : Nat → Prop",
    "#check digitPredicate": "digitPredicate : Nat → Prop",

    "#check AtMost": "AtMost {α : Type} [LE α] (a b : α) : Prop",
    "#check AtMost (b := 9) (a := k)": "AtMost k 9 : Prop",
    "#check AtMost k": "AtMost k : Nat → Prop",
    "#check HasText": 'HasText (n : Nat) (s : String := "") : Prop',
    // Lean prints the same application whether the default was supplied or omitted.
    "#check HasText 7": "HasText 7 : Prop",
    '#check HasText 7 ""': "HasText 7 : Prop",
    '#check HasText 7 "7"': 'HasText 7 "7" : Prop',

    "#check twice 21": "twice 21 : Nat",
    "#check answer": "answer : Nat",
    "#check (twice)": "twice : Nat → Nat",
  })
})

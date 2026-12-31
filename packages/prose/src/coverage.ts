import { scanCoverage } from "./coverage-run.ts"
import { loadLexicon } from "./lexicon.ts"

export { coverageText } from "./coverage-report.ts"

/** Check a trusted project or a saved file against the bundled Lexicon. */
export function coverage(input: string) {
  return scanCoverage(input, () => {
    try {
      return loadLexicon()
    } catch {
      throw Error("Missing or invalid Lexicon index.")
    }
  })
}

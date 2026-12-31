import type { LeanClient } from "./lean.ts"
import { expectedProof, hasProof, idempotence } from "./obligation.ts"
import type { Readings } from "./reading-uses.ts"
import { asClaim, type Declaration } from "./source.ts"
import { statementBlocks } from "./statements.ts"

export async function checked(d: Declaration, version: number, lean: LeanClient) {
  const [hover, proof] = await Promise.all([
    d.name ? lean.hover(d.position, version).catch(() => null) : null,
    hasProof(d, lean, version).catch(() => expectedProof(d)),
  ])
  const law = proof ? await idempotence(d, hover, lean, version).catch(() => undefined) : undefined
  return { hover, proof, law }
}

/** A tentative phrase is not a hit if the enclosing statement falls back. */
export function statementEntry(
  d: Declaration,
  { hover, proof, law }: Awaited<ReturnType<typeof checked>>,
  reading?: Readings,
) {
  const claim = proof && !expectedProof(d) ? asClaim(d) : d
  const original = law?.paragraphs ?? statementBlocks(claim, hover)
  const gap = original?.some((block) => "missing" in block)
  const selected = !law && !gap && reading ? statementBlocks(claim, hover, reading) : undefined
  return {
    claim,
    paragraphs: selected ?? original,
    statementReady: !!original?.length && !gap,
    usedReadings: !!selected?.length,
  }
}

import type { createDocument, DocumentState } from "@narumitw/prose/document"

type Document = ReturnType<typeof createDocument>
type Result<K extends "entry" | "paper" | "goals"> = NonNullable<Awaited<ReturnType<Document[K]>>>

export type Snapshot = Omit<DocumentState, "version" | "watching"> & {
  type: "state"
  revision: number
  cursor: number
}

type Query = { revision: number; index: number }
export type Request =
  | { type: "ready" }
  | (Query & { type: "entry" | "paper" })
  | (Query & { type: "goals"; step: number })
  | (Query & { type: "reveal"; step?: number })

export type Message =
  | Snapshot
  | { type: "invalidate"; revision: number }
  | { type: "cursor"; revision: number; cursor: number }
  | (Query & { type: "entry"; entry: Result<"entry"> | null })
  | (Query & { type: "paper"; paper: Result<"paper"> | null })
  | (Query & { type: "goals"; step: number; goals: Result<"goals"> | null })

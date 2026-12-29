import AsMath

open Lean

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let input ← (← IO.getStdin).readToEnd
  let fileName := "Input.lean"
  let some env ← IO.withStdout (← IO.getStderr) (Elab.runFrontend input {} fileName `Input)
    | return 1
  let theorems : Array (Position × TheoremVal) := env.constants.foldStage2 (s := #[]) fun acc name c =>
    match c, declRangeExt.find? env name with
    | .thmInfo thm, some loc => acc.push (loc.selectionRange.pos, thm)
    | _, _ => acc
  let ordered := theorems.qsort fun a b => a.1.lt b.1
  let (results, _, _) ← (ordered.mapM fun t => AsMath.conclusion t.2).toIO
    { fileName, fileMap := FileMap.ofString input } { env }
  IO.println (toJson results).compress
  return 0

import AsMath

open Lean

private def moduleFor (file : System.FilePath) : IO Name := do
  let cwd ← IO.currentDir
  if let some name ← searchModuleNameOfFileName file ((← getSrcSearchPath) ++ [cwd]) then
    return name
  -- An unsaved module has no real path for searchModuleNameOfFileName.
  let parts := (cwd / file).normalize.withExtension "" |>.components
  let rest := (parts.drop cwd.components.length).filter (· != ".")
  unless cwd.components.isPrefixOf parts && !rest.isEmpty && !rest.contains ".." do
    throw (IO.userError s!"cannot resolve module for {file}")
  return rest.foldl Name.mkStr .anonymous

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let (fileName, moduleName, request) ← match args with
    | [] => pure ("Input.lean", `Input, none)
    | [file, id] => pure (file, ← moduleFor file, some id)
    | _ => throw (IO.userError "expected no arguments or FILE REQUEST_ID")
  let input ← (← IO.getStdin).readToEnd
  let start ← IO.monoMsNow
  let some env ← IO.withStdout (← IO.getStderr) (Elab.runFrontend input {} fileName moduleName)
    | return 1
  let checked ← IO.monoMsNow
  let theorems : Array (DeclarationRanges × TheoremVal) := env.constants.foldStage2 (s := #[]) fun acc name c =>
    match c, declRangeExt.find? env name with
    | .thmInfo thm, some loc => acc.push (loc, thm)
    | _, _ => acc
  let ordered := theorems.qsort fun a b => a.1.selectionRange.pos.lt b.1.selectionRange.pos
  let (analyses, _, _) ← (ordered.mapM fun t => AsMath.analyze t.2).toIO
    { fileName, fileMap := FileMap.ofString input } { env }
  let output ← match request with
    | none => pure (Json.arr (analyses.map (·.conclusion)))
    | some id => do
      let rows := ordered.zipWith (fun (r, _) analysis =>
        let selection := (Lsp.DeclInfo.ofDeclarationRanges r).selectionRange
        Json.mkObj [("selection", toJson selection), ("incomplete", toJson analysis.incomplete),
          ("conclusion", analysis.conclusion)]) analyses
      pure <| Json.mkObj [("schema", toJson 2), ("request", toJson id), ("file", toJson fileName),
        ("module", toJson moduleName.toString), ("rows", toJson rows),
        ("frontendMs", toJson (checked - start)), ("analysisMs", toJson ((← IO.monoMsNow) - checked))]
  IO.println output.compress
  return 0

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

private def checkedSysroot : IO System.FilePath := do
  let root ← findSysroot
  let compiler := (root / "bin" / "lean").addExtension System.FilePath.exeExtension
  let result ← IO.Process.output { cmd := compiler.toString, args := #["--githash"] }
  unless result.exitCode == 0 && !Lean.githash.isEmpty && result.stdout.trimAscii.toString == Lean.githash do
    throw (IO.userError s!"Use the extractor's Lean toolchain ({Lean.versionString}, {Lean.githash}).")
  return root

private def isHelper (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternal || (env.getProjectionStructureName? n).isSome ||
    isAuxRecursor env n || isNoConfusion env n || isRecCore env n || Meta.isMatcherCore env n

def main (args : List String) : IO UInt32 := do
  let (opts, args) ← match args with
  | "--options" :: json :: rest => do
    let parsed : Except String LeanOptions := Json.parse json >>= fromJson?
    match parsed with
    | .ok opts => pure (opts.toOptions, rest)
    | .error e => throw (IO.userError s!"invalid options: {e}")
  | _ => pure ({}, args)
  let (fileName, request, theoremsOnly) ← match args with
    | [] => pure ("Input.lean", none, false)
    | [file, id] => pure (file, some id, false)
    | ["--theorems", file, id] => pure (file, some id, true)
    | _ => throw (IO.userError "expected no arguments or [--options JSON] [--theorems] FILE REQUEST_ID")
  initSearchPath (← if theoremsOnly then checkedSysroot else findSysroot)
  unsafe enableInitializersExecution
  let moduleName ← if request.isSome then moduleFor fileName else pure `Input
  let input ← (← IO.getStdin).readToEnd
  let start ← IO.monoMsNow
  let some env ← IO.withStdout (← IO.getStderr) (Elab.runFrontend input opts fileName moduleName)
    | return 1
  let checked ← IO.monoMsNow
  let theorems : Array (DeclarationRanges × TheoremVal) := env.constants.foldStage2 (s := #[]) fun acc name c =>
    match c, declRangeExt.find? env name with
    | .thmInfo thm, some loc =>
      if theoremsOnly && isHelper env name then acc else acc.push (loc, thm)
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

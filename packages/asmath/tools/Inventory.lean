/-
Run in a trusted project only: lake env lean --run /path/to/Inventory.lean File.lean < File.lean
The path supplies the module identity. Lean elaborates stdin, not the file on disk.
-/
import Lean

open Lean Language

private def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def hasSorry (c : ConstantInfo) : Bool :=
  c.type.hasSorry || (c.value? true).any Expr.hasSorry

-- A proof has a type in Prop. The type Prop itself is in Type, and a definition
-- can be a proof even when Lean inferred its result from the body.
private def isProof? (env : Environment) (c : ConstantInfo) : Option Bool := do
  let sort ← (Kernel.check env {} c.type).toOption
  (Kernel.isDefEq env {} sort (mkSort .zero)).toOption

private def declaration (env : Environment) (c : ConstantInfo) : Json :=
  let n := c.name
  let user := privateToUserName n
  let selection := (declRangeExt.find? env n).map fun r =>
    (Lsp.DeclInfo.ofDeclarationRanges r).selectionRange
  -- Only explicit Lean recognizers. A false flag is not evidence of a source declaration.
  let aux := isAuxRecursor env n || isNoConfusion env n || isRecCore env n || Meta.isMatcherCore env n
  let projection := match env.getProjectionStructureName? n with
    | some owner => [("projectionOf", toJson owner.toString)]
    | none => []
  Json.mkObj <| projection ++ [("name", toJson n.toString), ("kind", toJson (constantKind c)),
    ("userName", toJson user.toString), ("selection", toJson selection),
    ("instance", toJson (Meta.isInstanceCore env n)), ("proof", toJson (isProof? env c)),
    ("auxiliary", toJson aux), ("internal", toJson user.isInternal), ("sorry", toJson (hasSorry c))]

private structure Item where
  kind : String
  start : Lsp.Position
  «end» : Lsp.Position
  -- Only examples have this field; null means Lean did not provide a checked type.
  proof? : Option (Option Bool) := none
  instanceKeyword? : Option Lsp.Range := none
  deriving ToJson

private structure Dual where
  source : String
  target : String
  selection : Lsp.Range
  deriving ToJson

private structure Entry extends Item where
  identifier? : Option Lsp.Range := none
  dual? : Option Dual := none
  declarations : Array Json := #[]
  items : Array Item := #[]
  «sorry» : Bool := false
  failed : Bool := false
  guarded : Bool := false
  deriving ToJson

private def placeholders := [``Parser.Term.sorry, `Lean.Parser.Tactic.tacticSorry, `Lean.Parser.Tactic.tacticAdmit]
private def guards := [``Lean.guardMsgsCmd, ``Lean.guardPanicCmd]

private def item? (map : FileMap) (stx : Syntax) : Option Item := do
  let range ← map.lspRangeOfStx? stx
  let proof? := if stx.isOfKind ``Parser.Command.example then some none else none
  -- A mutual command can contain several local instances with different keywords.
  let instanceKeyword? := do
    guard (stx.isOfKind ``Parser.Command.instance)
    let ref := Elab.getDeclarationSelectionRef stx
    guard (ref.isToken "instance")
    map.lspRangeOfStx? ref
  return ⟨stx.getKind.toString, range.start, range.end, proof?, instanceKeyword?⟩

-- Keep declaration syntax even when elaboration fails or the environment discards an example.
-- Nested binders are evidence for their parent, not additional environment constants.
private partial def collectItems (map : FileMap) (stx : Syntax) (items : Array Item) : Array Item := Id.run do
  if stx.isQuot || !stx.hasArgs then return items
  let mut items := items
  if stx.isOfKind ``Parser.Command.declaration then
    if let some item := item? map stx[1] then items := items.push item
  if stx.getKind ∈ placeholders || stx.getKind ∈ guards || stx.getKind ∈ [`lemma, ``Parser.Term.letDecl,
      ``Parser.Term.letRecDecl, ``Parser.Term.sufficesDecl, `Lean.Parser.Tactic.obtain] then
    if let some item := item? map stx then items := items.push item
  return stx.getArgs.foldl (fun acc child => collectItems map child acc) items

private partial def unwrap (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Command.«in» then unwrap stx[2] else stx

-- For an unnamed instance Lean selects the keyword rather than an identifier.
private def identifier? (map : FileMap) (stx : Syntax) : Option Lsp.Range := do
  guard (stx.isOfKind ``Parser.Command.declaration || stx.isOfKind `lemma)
  let ref := Elab.getDeclarationSelectionRef stx[1]
  guard (ref.isIdent || (stx[1].isOfKind ``Parser.Command.instance &&
    (ref.isOfKind ``Parser.Command.declId || ref.isToken "instance")))
  map.lspRangeOfStx? ref

-- A generated declaration can share its selection with private proof helpers.
-- Only the new binder at the attribute reference identifies the translation.
private def dual? (map : FileMap) (stx : Syntax) (cmd : Language.Lean.CommandParsedSnapshot)
    (added : Array ConstantInfo) : Option Dual := do
  let src ← identifier? map stx
  let attr ← stx[0].find? (·.isOfKind `Mathlib.Tactic.ToDual.to_dual)
  let explicit := attr[2][2][0]
  let tgt ← map.lspRangeOfStx? (if explicit.isIdent then explicit else attr[0])
  let tree ← cmd.elabSnap.infoTreeSnap.get.infoTree?
  let binders := tree.foldInfo (fun ctx info acc => Id.run do
    let .ofTermInfo ti := info | return acc
    unless ti.isBinder do return acc
    let some n := ti.expr.constName? | return acc
    let some r := map.lspRangeOfStx? ti.stx | return acc
    unless (r == src || r == tgt) && added.any (·.name == n) do return acc
    return acc.push (n, r, ctx.parentDecl?)) #[]
  let #[(source, _, _)] := binders.filter (·.2.1 == src) | none
  let #[(target, _, some parent)] := binders.filter (·.2.1 == tgt) | none
  guard (parent == source && source != target)
  return ⟨source.toString, target.toString, tgt⟩

private def commandItems (map : FileMap) (cmd : Language.Lean.CommandParsedSnapshot) : Array Item := Id.run do
  let items := collectItems map cmd.stx #[]
  let some tree := cmd.elabSnap.infoTreeSnap.get.infoTree? | return items
  return tree.foldInfo (fun ctx info acc => Id.run do
    -- The example binder retains its completed constant in a temporary environment.
    -- DeclValueInfo.isProof runs too early for examples with an inferred result.
    if let .ofTermInfo ti := info then
      unless ti.isBinder && ti.stx.isToken "example" do return acc
      let some name := ti.expr.constName? | return acc
      let some c := ctx.env.find? name | return acc
      let some pos := ti.stx.getPos? | return acc
      let start := map.utf8PosToLspPos pos
      -- Each expansion precedes its binder, even when several share the same range.
      let some i := acc.reverse.findIdx? (fun item => item.proof?.isSome && item.start == start)
        | return acc
      return acc.modify (acc.size - i - 1) fun item => { item with proof? := some (isProof? ctx.env c) }
    -- A command macro may elaborate to one or more examples with no source `example` token.
    let .ofCommandInfo ci := info | return acc
    unless ci.stx.isOfKind ``Parser.Command.declaration &&
        ci.stx[1].isOfKind ``Parser.Command.example do return acc
    let .synthetic .. := ci.stx[1].getHeadInfo | return acc
    let some item := item? map ci.stx[1] | return acc
    return acc.push item) items

private def moduleName (file : System.FilePath) : IO Name := do
  let cwd ← IO.currentDir
  if let some name ← searchModuleNameOfFileName file ((← getSrcSearchPath) ++ [cwd]) then
    return name
  -- A new buffer has no real path yet. Resolve it relative to the project root.
  let path := (cwd / file).normalize.withExtension "" |>.components
  let parts := (path.drop cwd.components.length).filter (· != ".")
  unless cwd.components.isPrefixOf path && !parts.isEmpty && !parts.contains ".." do
    throw (IO.userError s!"cannot resolve module for {file}")
  return parts.foldl Name.mkStr .anonymous

private def inventory (file input : String) (opts : Options) : IO Json := do
  let ctx := Parser.mkInputContext input file
  let mainModuleName ← moduleName file
  let opts := Elab.async.setIfNotSet opts true
  -- This script also runs on Lean 4.37, which has no restrictMetaIfRequested.
  if opts.getBool `meta.restrict false then
    throw (IO.userError "Inventory cannot enforce meta.restrict")
  -- As in Lean's frontend, initialize imported syntax and elaborators before processing commands.
  unsafe enableInitializersExecution
  let snap ← Language.Lean.process (fun h => return .ok {
    mainModuleName, isModule := h.isModule, imports := h.imports, opts }) none { ctx with }
  let mut errors := #[]
  for s in (toSnapshotTree snap).getAll do
    for msg in s.diagnostics.msgLog.toArray do
      if msg.severity == .error then errors := errors.push (← msg.toString)
  let mut commands : Array Entry := #[]
  let mut imports : Array String := #[]
  for part in snap.stx.getArgs do
    for stx in part.getArgs do
      if let some item := item? ctx.fileMap stx then
        commands := commands.push { toItem := item }
      else errors := errors.push s!"missing header range for {stx.getKind}"
  if let some header := snap.processedResult.get then
    imports := header.cmdState.env.header.moduleNames.map (·.toString)
    let mut before := header.cmdState.env.constants.map₂
    for cmd in (Language.Lean.foldCmdSnaps? snap #[] (·.push ·)).getD #[] do
      let env := cmd.elabSnap.resultSnap.get.cmdState.env
      -- Kernel stage two contains local constants only and waits for asynchronous proofs.
      let added := env.constants.foldStage2 (s := #[]) fun acc name c =>
        if before.contains name then acc else acc.push c
      before := env.constants.map₂
      if cmd.stx.isOfKind ``Parser.Command.eoi && added.isEmpty then continue
      if cmd.nextCmdSnap?.isNone && !ctx.atEnd cmd.parserState.pos then
        errors := errors.push "Lean stopped before the end of the input"
      let some item := item? ctx.fileMap cmd.stx
        | errors := errors.push s!"missing range for {cmd.stx.getKind}: {added.map (·.name)}"; continue
      let items := commandItems ctx.fileMap cmd
      let hasItem (kinds : List Name) := items.any fun i => kinds.any (·.toString == i.kind)
      let logs := (toSnapshotTree cmd.elabSnap).getAll.map (·.diagnostics.msgLog)
      let incomplete := hasItem placeholders || added.any hasSorry || logs.any fun log =>
        log.toArray.any fun m => m.data.hasTag (· == `hasSorry)
      let stx := unwrap cmd.stx
      commands := commands.push {
        toItem := item
        identifier? := identifier? ctx.fileMap stx
        dual? := dual? ctx.fileMap stx cmd added
        declarations := added.map (declaration env)
        items
        «sorry» := incomplete
        failed := cmd.diagnostics.msgLog.hasErrors || logs.any MessageLog.hasErrors
        guarded := hasItem guards }
  else
    errors := errors.push "Lean did not process the module header"
  return Json.mkObj [("module", toJson mainModuleName.toString), ("commands", toJson commands),
    ("errors", toJson errors), ("imports", toJson imports)]

def main (args : List String) : IO Unit := do
  let result ← try
    let (file, opts) ← match args with
      | [file] => pure (file, {})
      | ["--options", json, file] => do
        let parsed : Except String LeanOptions := Json.parse json >>= fromJson?
        match parsed with
        | .ok opts => pure (file, opts.toOptions)
        | .error e => throw (IO.userError s!"invalid options: {e}")
      | _ => throw (IO.userError "expected [--options JSON] FILE")
    inventory file (← (← IO.getStdin).readToEnd) opts
  catch e => pure (Json.mkObj [("commands", .arr #[]), ("errors", toJson #[e.toString])])
  IO.println s!"ASMATH_INVENTORY:{result.compress}"

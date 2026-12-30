import AsMath

open Lean Lean.Server

namespace AsMath.Server

private structure ProofRequest where
  textDocument : Lsp.TextDocumentItem
  name : String
  selection : Lsp.Range
  deriving FromJson

private instance : Lsp.FileSource ProofRequest := ⟨fun p => p.textDocument.uri⟩

private def checkCurrent : RequestM Unit := do
  RequestM.checkCancelled
  if ← (← read).cancelTk.wasCancelledByEdit then throw .fileChanged

private def handleProof (p : ProofRequest) : RequestM (RequestTask Json) := do
  let doc ← RequestM.readDoc
  let m := doc.meta
  let input := p.textDocument
  unless input.uri == m.uri && input.version == m.version &&
      input.text.crlfToLf == m.text.source do throw .fileChanged
  -- A command snapshot alone may precede asynchronous proof checking and diagnostics.
  RequestM.asTask do
    ServerTask.waitAny (doc.reporter :: (← read).cancelTk.cancellationTasks)
    checkCurrent
    let nodes := (Language.toSnapshotTree doc.initSnap).getAll
    if nodes.any (fun s => s.isFatal || s.diagnostics.msgLog.hasErrors) ||
        (← doc.collectCurrentDiagnostics).any (·.severity? == some .error) then
      throw (.invalidParams "Document has errors")
    let .ok (some snap) ← (doc.cmdSnaps.waitFind? (·.stx.isOfKind ``Parser.Command.eoi)).wait
      | throw (.invalidParams "No final snapshot")
    unless snap.endPos == m.text.source.rawEndPos do throw (.invalidParams "Partial snapshot")
    checkCurrent
    let env := snap.env
    let candidates := env.constants.foldStage2 (s := #[]) fun found name c => Id.run do
      let .thmInfo thm := c | return found
      let some loc := declRangeExt.find? env name | return found
      let selection := (Lsp.DeclInfo.ofDeclarationRanges loc).selectionRange
      if selection == p.selection then return found.push (thm, selection)
      return found
    -- A generated dual can share its binder with its own private proof helper.
    -- Do not use the requested name to break a tie between source declarations.
    let visible := if candidates.size == 1 then candidates
      else candidates.filter fun (t, _) => !(privateToUserName t.name).isInternal
    let #[(thm, selection)] := visible | throw (.invalidParams "Expected one local theorem")
    for (other, _) in candidates do
      if other.name == thm.name then continue
      unless (privateToUserName thm.name).isPrefixOf (privateToUserName other.name) &&
          thm.value.getUsedConstants.contains other.name do
        throw (.invalidParams "Ambiguous theorem selection")
    unless thm.name.toString == p.name do throw (.invalidParams "Wrong theorem")
    let result ← snap.runCoreM m (AsMath.analyze thm).run'
    checkCurrent
    if result.incomplete then throw (.invalidParams "Incomplete theorem")
    return Json.mkObj [
      ("schema", toJson 1), ("uri", toJson m.uri), ("version", toJson m.version),
      ("module", toJson env.mainModule.toString), ("selection", toJson selection),
      ("conclusion", result.conclusion)]

initialize
  registerLspRequestHandler "$/asmath/proof" ProofRequest Json handleProof

end AsMath.Server

import Lean

namespace ProseReadings
open Lean Elab Meta

private structure Site where
  role : String
  term : Syntax
  binders : Array String := #[]
  eligible : Bool := true

-- Only examine a whole RHS, binder type, conclusion, or #check argument.
-- Never search inside an arbitrary term (in particular, a proof) for applications.
private def sites (d : Syntax) (observe : Bool) : Array Site := Id.run do
  if d.isOfKind ``Parser.Command.check then return #[{ role := "check", term := d[1] }]
  let exampleDecl := d.isOfKind ``Parser.Command.example
  let sig := if exampleDecl then d[1] else d[2]
  let mut out := #[]
  -- Paper may rename shadowed binders. A name is a valid site key only
  -- when it identifies one binder throughout the enclosing signature.
  let mut names : NameSet := {}
  let mut duplicate := false
  for b in sig[0].getArgs do
    let ids := if b.isIdent then #[b] else b[1].getArgs
    for id in ids do
      if id.isIdent then
        let name := id.getId.eraseMacroScopes
        if names.contains name then
          unless observe do return #[]
          duplicate := true
        names := names.insert name
    if b.isOfKind ``Parser.Term.explicitBinder then
      if b[3].isNone && !ids.isEmpty && ids.all Syntax.isIdent then
        out := out.push { role := "hypothesis", term := b[2][1], binders := ids.map (·.getId.toString) }
      else if observe then
        out := out.push { role := "hypothesis", term := b[2][1], eligible := false }
  if exampleDecl then
    out := out.push { role := "conclusion", term := sig[1][0][1] }
  else if d.isOfKind ``Parser.Command.theorem then
    out := out.push { role := "conclusion", term := sig[1][1] }
  else if d[3].isOfKind ``Parser.Command.declValSimple then
    out := out.push { role := "body", term := d[3][1] }
  return if duplicate then out.map fun site => { site with eligible := false } else out

private structure Record where
  ctx : ContextInfo
  info : TermInfo
  expr : Expr

private abbrev Key := Name × Nat × Nat
private abbrev Index := Std.HashMap Key (List Record)

private def key? (s : Syntax) : Option Key := do
  let .original .. := s.getHeadInfo | none
  let some (.original ..) := s.getTailInfo? | none
  let r ← s.getRange?
  return (s.getKind, r.start.byteIdx, r.stop.byteIdx)

-- Index one command at a time. Do not instantiate or retain terms from the proof.
private def index (tree : InfoTree) (stop : String.Pos.Raw) : Index :=
  tree.foldInfo (init := {}) fun ctx info acc => Id.run do
    let .ofTermInfo t := info | return acc
    let some k := key? t.stx | return acc
    if k.2.2 > stop.byteIdx then return acc
    let e := if t.expr.hasMVar then (instantiateMVarsCore ctx.mctx t.expr).1 else t.expr
    return acc.alter k fun rs => some (⟨ctx, t, e⟩ :: rs.getD [])

-- A shared binder can give several records for a single occurrence. Never
-- disambiguate by traversal order, or by searching for an equal value elsewhere.
private def uniqueRecord? (idx : Index) (s : Syntax) (binder := false) : Option Record := do
  let rs ← idx.get? (← key? s)
  let r :: rest := rs.filter (·.info.isBinder == binder) | none
  guard (rest.all fun x => x.ctx.parentDecl? == r.ctx.parentDecl? && x.expr.equal r.expr)
  return r

private def record? (idx : Index) (s : Syntax) (binder := false) : Option Record := do
  let r ← uniqueRecord? idx s binder
  guard (!r.expr.hasMVar && !r.expr.hasSorry)
  return r

private structure Slot where
  name : Name
  mode : BinderInfo

private structure Target where
  ref : Json -- local selection range or the imported constant's full name
  slots : Array Slot
  predicate : Bool

private def sourceSlots (d : Syntax) : Option (Array Slot) := do
  guard (d[3].isOfKind ``Parser.Command.declValSimple)
  let mut source : Array Slot := #[]
  for b in d[2][0].getArgs do
    if b.isOfKind ``Parser.Term.instBinder then
      source := source.push ⟨b[1][0].getId, .instImplicit⟩
    else
      let mode ← if b.isIdent || b.isOfKind ``Parser.Term.explicitBinder then some BinderInfo.default
        else if b.isOfKind ``Parser.Term.implicitBinder then some .implicit
        else if b.isOfKind ``Parser.Term.strictImplicitBinder then some .strictImplicit
        else none
      for id in (if b.isIdent then #[b] else b[1].getArgs) do
        guard id.isIdent
        source := source.push ⟨id.getId, mode⟩
  return source

-- Compare local syntax with the actual telescope. For an import, use the
-- checked telescope itself; its full signature is matched against reviewed data.
private def target? (env : Environment) (c : DefinitionVal) (ref : Json)
    (source : Option (Array Slot)) : Option Target := do
  guard (!c.type.hasSorry && !c.type.hasMVar && !c.value.hasSorry)
  let .sort u ← (Kernel.check env {} c.type).toOption | none
  guard (!u.isZero) -- exclude a proof-valued def
  let mut t := c.type
  let extra := t.getForallArity - (source.map (·.size)).getD 0
  let mut slots : Array Slot := #[]
  let mut seen : NameSet := {}
  let mut lctx : LocalContext := {}
  while let .forallE name dom body mode := t do
    guard (!dom.isOptParam && !dom.isAutoParam && !name.isAnonymous && !seen.contains name)
    seen := seen.insert name
    if let some binders := source then
      if slots.size < extra then guard (mode != .default)
      else
        let b ← binders[slots.size - extra]?
        guard (b.mode == mode && (b.name == name || (b.name.isAnonymous && mode == .instImplicit)))
    else if mode == .default then
      guard (!name.hasMacroScopes && name.isAtomic && name != `_)
    slots := slots.push ⟨name, mode⟩
    -- Open each binder so the kernel can reduce a dependent result alias.
    let id : FVarId := ⟨name⟩
    lctx := lctx.mkLocalDecl id name dom mode
    t := body.instantiate1 (.fvar id)
  if let some binders := source then
    guard (slots.size == binders.size + extra && (extra == 0 || binders.any (·.mode == .default)))
  let result ← (Kernel.whnf env lctx t).toOption
  guard (!result.isForall)
  return ⟨ref, slots, result.isProp⟩

private def Target.parameters (target : Target) : Array String :=
  (target.slots.filter (·.mode == .default)).map (·.name.toString)

-- Keep notation only if its elaboration agrees with the printed operation,
-- including the instance and the order of both operands.
private partial def printable (stx : Syntax) (input : Expr) : MetaM Bool := do
  let s := Parser.Term.dropParens stx
  let e := input.consumeMData
  if s.isIdent then
    if let .fvar id := e then return (← id.getDecl).userName == s.getId
    return s.getId.isAtomic && e.isConstOf s.getId
  if let some n := s.isNatLit? then
    return e.equal (mkNatLit n) || e.equal (mkRawNatLit n)
  let args := e.getAppArgs
  if s.isOfKind `«term__[_]» then
    unless e.isAppOfArity ``GetElem.getElem 8 &&
        args[4]!.isAppOfArity ``Vector.instGetElemNatLt 2 do return false
    return (← printable s[0] args[5]!) && (← printable s[2] args[6]!)
  unless e.isApp && e.appFn!.isApp && s.getNumArgs == 3 do return false
  let a := e.appFn!.appArg!
  let b := e.appArg!
  let ok := match s.getKind with
    | `«term_+_» => e.equal (mkNatAdd a b)
    | `«term_*_» => e.equal (mkNatMul a b)
    | `«term_-_» => e.equal (mkNatSub a b)
    | `«term_/_» => e.equal (mkNatDiv a b)
    -- Only use abstract operations supplied by the surrounding binders. A
    -- concrete instance can implement an arbitrary operation on its carrier.
    | `«term_∪_» => e.isAppOfArity ``Union.union 4 && args[0]!.isFVar && args[1]!.isFVar
    | `«term_∩_» => e.isAppOfArity ``Inter.inter 4 && args[0]!.isFVar && args[1]!.isFVar
    | _ => false
  unless ok do return false
  return (← printable s[0] a) && (← printable s[2] b)

private def argument (name : Name) (range : Lsp.Range) (stx : Syntax) : Json :=
  let fields := [("name", toJson name.toString), ("range", toJson range)]
  if let some n := (Parser.Term.dropParens stx).isNatLit? then
    Json.mkObj (("nat", toJson (toString n)) :: fields)
  else Json.mkObj fields

-- A #check reading can introduce a new preamble. Preserve the heads of its
-- types: a short name such as Set might actually denote a structure projection.
private def premiseType (e : Expr) (fuel : Nat := 16) : OptionT MetaM Json := do
  let fuel + 1 := fuel | failure
  let e := e.consumeMData
  if e.isType0 then return Json.mkObj [("sort", "Type")]
  if e.isProp then return Json.mkObj [("sort", "Prop")]
  if let .fvar id := e then
    let name := (← id.getDecl).userName
    guard (!name.hasMacroScopes)
    return Json.mkObj [("local", toJson name.toString)]
  if let some n := e.nat? <|> e.rawNatLit? then
    guard (e.equal (mkNatLit n) || e.equal (mkRawNatLit n))
    return Json.mkObj [("nat", toJson (toString n))]
  if e.isApp && e.appFn!.isApp then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    if e.equal (mkNatAdd a b) then
      return Json.mkObj [("add", Json.arr #[← premiseType a fuel, ← premiseType b fuel])]
  let .const name _ := e.getAppFn | failure
  let args ← e.getAppArgs.mapM fun a => premiseType a fuel
  return Json.mkObj [("name", toJson name.toString), ("args", Json.arr args)]

private abbrev Targets := Std.HashMap Name Target

-- Lean stores loaded olean parts in module order, followed by IR regions.
-- Looking the name up on LEAN_PATH again can select a different artifact.
private def loadedPaths (env : Environment) : Option (Std.HashMap Name System.FilePath) := do
  let mut paths := #[]
  for region in env.header.regions do
    let path := region.filePath
    if path.extension == some "olean" then paths := paths.push path
    else if path.extension == some "private" || path.extension == some "server" then
      guard (path.withExtension "" == (← paths.back?))
  let mods := env.header.modules.filter (·.hasData)
  guard (mods.size == paths.size)
  let mut result := {}
  for mod in mods, path in paths do result := result.insert mod.module path
  return result

private structure Imports where
  env : Environment -- header only, before any local declarations
  paths : Std.HashMap Name System.FilePath
  cwd : System.FilePath

-- Paper requires both loaded artifact evidence and a usable telescope. Coverage
-- retains the identity even if one of those checks fails.
private def Imports.lookup? (src : Imports) (n : Name) (strict := true) (details := true)
    : Option (Option Target × Json) := do
  let env := src.env
  let idx ← env.getModuleIdxFor? n
  let pkg := env.getModulePackageByIdx? idx
  let mod := env.header.moduleNames[idx]?
  let path := mod.bind (src.paths.get? ·)
  guard (!strict || (pkg.isSome && path.isSome))
  let .defnInfo c ← env.find? n | none
  guard (c.name == n)
  let name := n.toString
  let target : Option Target := do
    guard (c.safety == .safe && name.toName == n)
    let t ← target? env c (toJson name) none
    guard (!t.parameters.isEmpty)
    return t
  guard (!strict || target.isSome)
  let info := Json.mkObj [
    ("name", toJson name), ("module", toJson ((mod.map Name.toString).getD "")),
    ("package", (pkg.map toJson).getD ""), ("toolchain", toJson Lean.versionString),
    ("artifact", toJson ((path.map fun p => (src.cwd / p).toString).getD "")),
    ("parameters", toJson ((target.map Target.parameters).getD #[])),
    ("predicate", toJson ((target.map Target.predicate).getD false)),
    ("signature", toJson (if details then reprStr (c.levelParams, c.type) else "")),
    ("definition", toJson (if details then reprStr c.value else ""))]
  return (target, info)

private def application? (m : FileMap) (idx : Index) (targets : Targets) (owner : Lsp.Position)
    (site : Site) (s : Syntax) (r : Record) : OptionT MetaM Json := do
  let e := r.expr
  let .const n _ := e.getAppFn | failure
  let (head, named, pos, ellipsis) ← Term.expandApp s
  guard (head.isIdent && !ellipsis)
  let target ← match targets.get? n with
    | some t => pure t
    | none => do
      -- A named argument in another premise is not a default. Validate the
      -- application even without an entry, but never supply wording for it.
      guard (!named.isEmpty && site.role != "check")
      let env ← getEnv
      guard (env.getModuleIdxFor? n).isSome
      let some (.defnInfo c) := env.find? n | failure
      let some t := target? env c (toJson n.toString) none | failure
      pure t
  let some h := record? idx head | failure
  guard (h.ctx.parentDecl? == r.ctx.parentDecl? && h.expr.equal e.getAppFn)
  let inferred ← instantiateMVars (← inferType e)
  guard (!inferred.hasMVar && !inferred.hasSorry)
  -- A coerced RHS can retain a TermInfo for the uncoerced application.
  if site.role == "body" then
    if let some expected := r.info.expectedType? then
      guard ((← instantiateMVars expected).equal inferred)
  let actual := e.getAppArgs
  let mut args := #[]
  let mut p := 0
  let mut used := 0
  for arg in actual, i in [:actual.size] do
    let some slot := target.slots[i]? | failure
    -- Only explicit slots can consume named arguments. A supplied implicit or
    -- instance fails the count check below, even if it is a closed term.
    if slot.mode != .default then continue
    let input ← if let some a := named.find? (·.name == slot.name) then do
        used := used + 1
        pure a.val
      else do
        let some a := pos[p]? | failure
        p := p + 1
        pure a
    let .stx stx := input | failure
    let some a := record? idx stx | failure
    guard (a.ctx.parentDecl? == r.ctx.parentDecl? && a.expr.equal arg)
    guard (← printable stx arg)
    let some range := m.lspRangeOfStx? stx | failure
    args := args.push (argument slot.name range stx)
  guard (p == pos.size && used == named.size)
  let some range := m.lspRangeOfStx? s | failure
  -- Include dependencies of types, not just values. In particular, a local
  -- instance can depend on a parameter absent from every explicit argument.
  let mut deps := #[]
  let mut keys := #[]
  for id in (← (collectFVars {} e).addDependencies).fvarIds do
    let decl ← id.getDecl
    let dep ← if decl.userName.hasMacroScopes then do
      -- An anonymous [C α] has no source name. Require the class and its
      -- parameter in the preamble; decline more complex anonymous instances.
      guard decl.binderInfo.isInstImplicit
      let .app (.const cls _) (.fvar param) := (← instantiateMVars decl.type).consumeMData | failure
      guard cls.isAtomic
      pure <| Json.mkObj [("className", toJson cls.toString),
        ("parameter", toJson (← param.getDecl).userName.toString)]
    else pure (toJson decl.userName.toString)
    guard (!keys.contains dep)
    keys := keys.push dep
    let mut fields := [("key", dep)]
    -- Named applications can also introduce a preamble in declarations
    -- which would otherwise use the fallback formula.
    if site.role == "check" || decl.type.isConstOf ``Nat || decl.type.isConstOf ``Int then
      let type ← premiseType (← instantiateMVars decl.type)
      fields := ("type", type) :: fields
    deps := deps.push (Json.mkObj fields)
  let fields := [("owner", toJson owner), ("role", toJson site.role), ("binders", toJson site.binders),
    ("range", toJson range), ("target", target.ref), ("args", Json.arr args),
    ("dependencies", toJson deps)]
  if actual.size == target.slots.size then
    let result ← whnf inferred
    guard (!result.isForall && result.isProp == target.predicate)
    guard (site.role == "body" || site.role == "check" || result.isProp)
    let fields := if site.role == "body" && (inferred.isConstOf ``Nat || inferred.isConstOf ``Int)
      then ("domain", toJson inferred.constName!.toString) :: fields else fields
    return Json.mkObj fields
  guard (site.role == "check" && target.predicate && named.isEmpty &&
    target.slots.all (·.mode == .default) && p + 1 == target.slots.size)
  let .forallE _ domain body .default := inferred | failure
  let .const typeName _ := domain | failure
  guard (typeName.isAtomic && !body.hasLooseBVars && (← whnf body).isProp)
  let some last := target.slots.back? | failure
  let missing := Json.mkObj [("name", toJson last.name.toString), ("domain", toJson typeName.toString)]
  return Json.mkObj (("missing", missing) :: fields)

private def collectSite (m : FileMap) (idx : Index) (targets : Targets) (owner : Lsp.Position)
    (parent : Name) (site : Site) : IO (Option Json) := do
  unless site.eligible do return none
  let s := Parser.Term.dropParens site.term
  let some r := record? idx s | return none
  unless r.ctx.parentDecl? == some parent && r.expr.isApp do return none
  if s.find? (fun t => t.isToken "_" || t.isOfKind ``Parser.Term.syntheticHole ||
      t.isOfKind ``Parser.Term.omission) |>.isSome then return none
  let some outer := record? idx site.term | return none
  unless outer.ctx.parentDecl? == some parent && outer.expr.equal r.expr do return none
  try
    r.info.runMetaM r.ctx (application? m idx targets owner site s r).run
  catch _ => return none

private structure Coverage where
  seen : Std.HashMap Name (Option Target) := {}
  targets : Array Json := #[]
  sites : Array Json := #[]
  unattributed : Nat := 0

private def Coverage.unknown (cov : Coverage) : Coverage :=
  { cov with unattributed := cov.unattributed + 1 }

-- Resolve the source head, not an inserted coercion or a name inside an
-- argument. Holes can rule out a reading without hiding an imported head.
private def Coverage.observe (cov : Coverage) (src : Imports) (reviewed : Array String)
    (m : FileMap) (idx : Index) (owner : Lsp.Position) (parent : Name) (site : Site)
    (targets : Targets) (normal : Option Json) : IO Coverage := do
  let s := Parser.Term.dropParens site.term
  let head := Parser.Term.dropParens s[0]
  let head := if head.isOfKind ``Parser.Term.explicit then head[1] else head
  unless head.isIdent do return cov
  let some h := uniqueRecord? idx head | return cov.unknown
  unless h.ctx.parentDecl? == some parent do return cov.unknown
  let some n := h.expr.getAppFn.constName? | return cov
  unless (src.env.getModuleIdxFor? n).isSome do
    return if src.env.contains n then cov.unknown else cov
  let some r := uniqueRecord? idx s | return cov.unknown
  unless r.ctx.parentDecl? == some parent do return cov.unknown
  let eligible ← r.info.runMetaM r.ctx do
    if site.role == "hypothesis" then isProp r.expr else return !(← isProof r.expr)
  unless eligible do return cov
  let some range := m.lspRangeOfStx? s | return cov.unknown
  let name := n.toString
  let mut cov := cov
  if !cov.seen.contains n then
    let some (target, info) := src.lookup? n (strict := false) (details := reviewed.contains name)
      | return cov
    cov := { cov with seen := cov.seen.insert n target, targets := cov.targets.push info }
  let mut fields := [("owner", toJson owner), ("role", toJson site.role),
    ("range", toJson range), ("target", toJson name)]
  if let some (some target) := cov.seen.get? n then
    if r.expr.getAppFn.isConstOf n then
      -- Reuse Paper's decision for a requested target (or a checked named
      -- argument). Try a new target in isolation, never adding it to Paper.
      let app ← if targets.contains n || normal.isSome then pure normal
        else collectSite m idx (({} : Targets).insert n target) owner parent site
      if let some a := app then fields := ("application", a) :: fields
  return { cov with sites := cov.sites.push (Json.mkObj fields) }

private def collect (m : FileMap) (snap : Language.Lean.InitialSnapshot) (names : Array String)
    (coverage : Option (Array String)) : IO Json := do
  let empty := [("declarations", Json.arr #[]), ("imports", Json.arr #[]), ("applications", Json.arr #[])]
  let some header := snap.processedResult.get | do
    if coverage.isSome then throw <| IO.userError "Missing import snapshot"
    return Json.mkObj empty
  let env := header.cmdState.env
  let paths := if names.isEmpty && coverage.isNone then {} else (loadedPaths env).getD {}
  let src : Imports := ⟨env, paths, ← IO.currentDir⟩
  let mut targets : Targets := {}
  let mut imports := #[]
  for name in names do
    let n := name.toName
    unless n.toString == name do continue
    let some (some target, info) := src.lookup? n | continue
    targets := targets.insert n target
    imports := imports.push info
  let reading := !targets.isEmpty || m.source.contains "Prose:"
  unless reading || coverage.isSome do return Json.mkObj empty
  let mut declarations := #[]
  let mut applications := #[]
  let mut cov : Coverage := {}
  let some cmds := Language.Lean.foldCmdSnaps? snap #[] (·.push ·) | throw <| IO.userError "Missing command snapshots"
  for cmd in cmds do
    let check := cmd.stx.isOfKind ``Parser.Command.check
    unless check || cmd.stx.isOfKind ``Parser.Command.declaration do continue
    let d := if check then cmd.stx else cmd.stx[1]
    let definition := d.isOfKind ``Parser.Command.definition || d.isOfKind ``Parser.Command.abbrev
    let exampleDecl := d.isOfKind ``Parser.Command.example
    unless check || definition || exampleDecl || d.isOfKind ``Parser.Command.theorem do continue
    let ref := if check || exampleDecl then d[0] else getDeclarationSelectionRef d
    let some selection := m.lspRangeOfStx? ref | continue
    let uses := (sites d coverage.isSome).filter fun site => (Parser.Term.dropParens site.term).isOfKind ``Parser.Term.app
    if uses.isEmpty && !definition then continue
    let some stop := ((uses.back?.map (·.term)).getD ref).getTailPos? | continue
    let some tree := cmd.elabSnap.infoTreeSnap.get.infoTree? | do
      if coverage.isSome then throw <| IO.userError "Missing command info tree"
      continue
    let idx := index tree stop
    let env := cmd.elabSnap.resultSnap.get.cmdState.env
    let parent? : Option Name := do
      if check then return `_check
      let r ← record? idx ref true
      let n ← r.expr.constName?
      unless exampleDecl do
        let dr ← declRangeExt.find? env n
        guard ((Lsp.DeclInfo.ofDeclarationRanges dr).selectionRange == selection)
      return n
    let some parent := parent? | do
      if coverage.isSome then cov := { cov with unattributed := cov.unattributed + uses.size }
      continue
    for site in uses do
      let app ← if reading || (site.term.find? (·.isToken ":=")).isSome then
          collectSite m idx targets selection.start parent site
        else pure none
      if let some a := app then applications := applications.push a
      if let some reviewed := coverage then
        cov ← cov.observe src reviewed m idx selection.start parent site targets app
    if definition then
      let some (.defnInfo c) := env.find? parent | continue
      let some slots := sourceSlots d | continue
      let some target := target? env c (toJson selection) (some slots) | continue
      targets := targets.insert parent target
      declarations := declarations.push <| Json.mkObj [("selection", toJson selection),
        ("name", toJson parent.toString), ("parameters", toJson target.parameters), ("predicate", toJson target.predicate)]
  let fields := [("declarations", Json.arr declarations), ("imports", Json.arr imports),
    ("applications", Json.arr applications)]
  if coverage.isNone then return Json.mkObj fields
  -- A new entry would activate checked named premises even in files where
  -- Paper currently collects nothing. Keep that context out of production.
  let support := if reading || applications.isEmpty then [] else [("support", Json.mkObj fields)]
  -- A re-export can affect resolution without being a target. Keep the
  -- loaded paths internal so the runner can reject builds it did not pin.
  let builtin := (← getLibDir (← getBuildDir)).toString ++ "/"
  let artifacts := env.header.regions.filterMap fun r =>
    let path := (src.cwd / r.filePath).toString
    if path.startsWith builtin && !path.contains "/../" then none else some path
  let report := Json.mkObj <| support ++ [("toolchain", toJson Lean.versionString),
    ("artifacts", toJson artifacts), ("targets", Json.arr cov.targets),
    ("sites", Json.arr cov.sites), ("unattributed", toJson cov.unattributed)]
  return Json.mkObj (("coverage", report) :: if reading then fields else empty)

open Lean Lean.Server Lean.Server.FileWorker Lean.Lsp

-- The watchdog only routes registered request methods. Attach a notification to
-- the existing diagnostics barrier instead of registering a plugin or checking
-- the buffer again. The worker's output channel preserves message order.
private def sendReadings (params : Json) : WorkerM Unit := do
  let doc := (← get).doc
  let m := doc.meta.text
  let names := (params.getObjValAs? (Array String) "proseTargets").toOption.getD #[]
  let coverage := (params.getObjValAs? (Array String) "proseCoverage").toOption
  unless coverage.isSome || !names.isEmpty || m.source.contains "Prose:" do return
  try
    let facts ← collect m doc.initSnap names coverage
    let message := Json.mkObj [("uri", toJson doc.meta.uri), ("version", toJson doc.meta.version),
      ("facts", facts)]
    (← read).chanOut.sync.send <| .ofMsg <| JsonRpc.Notification.mk "$/prose/readings" message
  catch _ => pure ()

private partial def serve (i : IO.FS.Stream) : WorkerM Unit := do
  let msg ← i.readLspMessage
  let pending ← (← get).pendingRequests.foldlM (init := (← get).pendingRequests) fun acc id r => do
    return if ← r.requestTask.hasFinished then acc.erase id else acc
  modify fun st => { st with pendingRequests := pending }
  match msg with
  | .request id method (some params) =>
    if method == "textDocument/waitForDiagnostics" then sendReadings (toJson params)
    handleRequest id method (toJson params)
  | .notification "exit" _ => return
  | .notification method (some params) => handleNotification method (toJson params)
  | .response id result => handleResponse id result
  | .responseError id code message _ => handleResponseError id code message
  | _ => return
  serve i

def run : IO Unit := do
  let i ← IO.getStdin
  let init ← i.readLspRequestAs "initialize" InitializeParams
  let ⟨_, param⟩ ← i.readLspNotificationAs "textDocument/didOpen" LeanDidOpenTextDocumentParams
  let src := param.textDocument
  let doc : DocumentMeta := {
    uri := src.uri, mod := ← moduleFromDocumentUri src.uri, version := src.version
    text := src.text.crlfToLf.toFileMap, dependencyBuildMode := .never }
  unsafe enableInitializersExecution
  let (ctx, state) ← initializeWorker doc (← IO.getStdout) (← IO.getStderr) init.param {}
  StateRefT'.run' (s := state) <| ReaderT.run (r := ctx) (serve i)

end ProseReadings

def main : IO Unit := do
  ProseReadings.run
  IO.Process.forceExit (α := Unit) 0

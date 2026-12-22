import Lean

open Lean

structure Target where
  pkg : String
  dir : String
  roots : List Name
  mains : List (List Name)

structure Entry where
  key : String
  why : String

structure Def where
  name : Name
  module : Name
  users : NameSet := {}
  risky : Bool := false

abbrev Defs := NameMap Def

def riskyPrimitives : List Name :=
  [`IO.FS.writeFile, `IO.FS.writeBinFile, `IO.FS.Handle.mk, `IO.FS.withFile, `IO.FS.Handle.write, `IO.FS.Handle.putStr,
    `IO.FS.Handle.truncate, `IO.FS.removeFile, `IO.FS.removeDir, `IO.FS.removeDirAll, `IO.FS.rename, `IO.FS.createDir,
    `IO.FS.createDirAll, `IO.FS.hardLink, `IO.setAccessRights, `IO.Process.spawn, `IO.Process.output, `IO.Process.run,
    `IO.Process.Child.kill]

def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def shown (n : Name) : String := (privateToUserName n).toString

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def isOurs (env : Environment) (t : Target) (n : Name) : Bool := t.roots.contains (moduleOf env n).getRoot

def unsafeTwin (env : Environment) (n : Name) : Option Name :=
  let r := .str n "_unsafe_rec"
  if env.contains r then some r else none

def bodyOf (env : Environment) (n : Name) : Option Expr :=
  let own := (env.find? n).bind (·.value? (allowOpaque := true))
  match Compiler.getImplementedBy? env n, unsafeTwin env n with
  | some m, _ | none, some m => ((env.find? m).bind (·.value? (allowOpaque := true))) <|> own
  | none, none => own

def endsInSort : Expr → Bool
  | .forallE _ _ b _ => endsInSort b
  | .mdata _ e => endsInSort e
  | .sort _ => true
  | _ => false

def isStatement (env : Environment) : Nat → List Expr → Expr → Bool
  | 0, _, _ => false
  | f + 1, ctx, .forallE _ d b _ => isStatement env f (d :: ctx) b
  | f + 1, ctx, .mdata _ e => isStatement env f ctx e
  | _, _, .sort _ => true
  | f + 1, ctx, e =>
    let endsInProp (t : Expr) : Bool := t.getForallBody.isProp
    match e.getAppFn with
    | .bvar i => ((ctx[i]?).map endsInProp).getD false
    | .const n us =>
      match env.find? n with
      | some c =>
        endsInProp c.type || match c with
          | .defnInfo i => endsInSort i.type && isStatement env f ctx ((i.value.instantiateLevelParams i.levelParams us).beta e.getAppArgs)
          | _ => false
      | none => false
    | _ => false

def erasedArgs (env : Environment) (type : Expr) : Array Bool := Id.run do
  let mut out := #[]
  let mut ctx : List Expr := []
  let mut t := type
  while t.isForall do
    out := out.push (isStatement env 64 ctx t.bindingDomain!)
    ctx := t.bindingDomain! :: ctx
    t := t.bindingBody!
  return out

def usedAtRunTime (env : Environment) (body : Expr) : Array Name := Id.run do
  let mut names : NameSet := {}
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[body]
  while h : todo.size > 0 do
    let e := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .const n _ => names := names.insert n
    | .app .. =>
      let erased := match e.getAppFn with
        | .const n _ => ((env.find? n).map fun (c : ConstantInfo) => erasedArgs env c.type).getD #[]
        | _ => #[]
      todo := todo.push e.getAppFn
      let args := e.getAppArgs
      for i in [0:args.size] do
        unless erased[i]?.getD false do todo := todo.push args[i]!
    | .lam _ _ b _ => todo := todo.push b
    | .letE _ t v b _ => todo := (if isStatement env 64 [] t then todo else todo.push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return names.toArray

def rangeOf (env : Environment) (n : Name) : Option DeclarationRange :=
  (declRangeExt.find? (level := .server) env n).map (·.range)

def within (a b : DeclarationRange) : Bool :=
  let le (x y : Position) := x.line < y.line || (x.line == y.line && x.column ≤ y.column)
  le b.pos a.pos && le a.endPos b.endPos

def ownerOf (env : Environment) (n : Name) : Name :=
  match n with
  | .str p _ | .num p _ =>
    match (env.find? p).isSome, rangeOf env p, rangeOf env n with
    | true, some outer, some inner => if within inner outer then ownerOf env p else n
    | true, _, none => ownerOf env p
    | _, _, _ => if (env.find? p).isNone && !p.isAnonymous && ownerOf env p != p then ownerOf env p else n
  | .anonymous => n

def isGenerated : Name → Bool
  | .str p s => s.startsWith "match_" || s.startsWith "_" || isGenerated p
  | _ => false

def isDerived (env : Environment) (n : Name) (r : DeclarationRange) : Bool := Id.run do
  let .str _ s := n | return false
  unless s.startsWith "inst" do return false
  let some i := env.getModuleIdxFor? n | return false
  return env.header.moduleData[i.toNat]!.constants.any fun c =>
    c matches .inductInfo _ && ((rangeOf env c.name).map (within r)).getD false

def isCode (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo i) => !isStatement env 64 [] i.type && !env.isProjectionFn n && !isGenerated n && ((rangeOf env n).map (!isDerived env n ·)).getD false
  | some (.opaqueInfo i) => !endsInSort i.type
  | _ => false

def startsOf (env : Environment) (t : Target) : Array Name := Id.run do
  let mut out := #[`main]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if t.roots.contains m.getRoot then
      out := out ++ data.constNames.filter fun n => (exportAttr.getParam? env n).isSome
  return out

def reach (env : Environment) (t : Target) : Defs := Id.run do
  let mut defs : Defs := {}
  let mut seen : NameSet := {}
  let mut todo : Array (Name × Name) := (startsOf env t).map (·, .anonymous)
  while h : todo.size > 0 do
    let (n, by_) := todo[todo.size - 1]
    todo := todo.pop
    if !isOurs env t n then continue
    let owner := ownerOf env n
    let here := if isCode env owner then owner else by_
    if here == owner then
      let d := (defs.find? owner).getD { name := owner, module := moduleOf env owner }
      defs := defs.insert owner { d with users := if by_ == owner || by_.isAnonymous then d.users else d.users.insert by_ }
    else if !by_.isAnonymous && isCode env n then
      defs := defs.insert n { name := n, module := moduleOf env n, users := NameSet.empty.insert by_ }
    if seen.contains n then continue
    seen := seen.insert n
    if ((env.find? n).map fun (c : ConstantInfo) => c.isTheorem || (c.isDefinition && isStatement env 64 [] c.type)).getD true then continue
    if let some e := bodyOf env n then
      let used := usedAtRunTime env e
      if used.any (fun u => riskyPrimitives.contains u || (isOurs env t u && isExtern env u)) then
        if let some d := defs.find? here then defs := defs.insert here { d with risky := true }
      for u in used do todo := todo.push (u, here)
  return defs

def spreadRisk (defs : Defs) : Defs := Id.run do
  let mut out := defs
  let mut todo := (defs.toList.filter (·.2.risky)).map (·.1)
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    for u in ((out.find? n).map (·.users.toList)).getD [] do
      if let some d := out.find? u then
        unless d.risky do
          out := out.insert u { d with risky := true }
          todo := u :: todo
  return out

def deepest : Nat := 4096

def resultOf (env : Environment) : Nat → Expr → Expr
  | 0, e => e
  | f + 1, .forallE _ _ b _ => resultOf env f b
  | f + 1, .mdata _ e => resultOf env f e
  | f + 1, e =>
    match e.getAppFn with
    | .const n us =>
      if n == ``Subtype then e
      else match env.find? n with
        | some (.defnInfo i) => if endsInSort i.type then resultOf env f ((i.value.instantiateLevelParams i.levelParams us).beta e.getAppArgs) else e
        | _ => e
    | _ => e

def typePromise (env : Environment) (type : Expr) : Bool :=
  let result := resultOf env deepest type
  result.isAppOfArity ``Decidable 1 || (result.find? fun
    | .app (.app (.const ``Subtype _) _) (.lam _ _ p _) => p.hasLooseBVar 0
    | _ => false).isSome

def conclusionOf : Expr → Expr
  | .forallE _ _ b _ => conclusionOf b
  | .mdata _ e => conclusionOf e
  | e => e

def isRestatement : Expr → Bool
  | .lam _ _ b _ => isRestatement b
  | .mdata _ e => isRestatement e
  | e => [``rfl, ``Eq.refl, ``HEq.refl, ``Iff.refl, ``Iff.rfl, ``trivial].contains e.getAppFn.constName

def spokenGo (env : Environment) : Nat → Expr → NameSet → NameSet
  | 0, _, acc => acc
  | f + 1, e, acc =>
    match e with
    | .app .. =>
      let args := e.getAppArgs
      let acc := args.foldl (fun a x => spokenGo env f x a) acc
      match e.getAppFn with
      | .const n _ => if args.any (·.hasLooseBVars) then acc.insert n else acc
      | g => spokenGo env f g acc
    | .const n _ => if ((env.find? n).map (·.type.isForall)).getD false then acc else acc.insert n
    | .lam _ t b _ | .forallE _ t b _ => spokenGo env f b (spokenGo env f t acc)
    | .letE _ t v b _ => spokenGo env f b (spokenGo env f v (spokenGo env f t acc))
    | .mdata _ b | .proj _ _ b => spokenGo env f b acc
    | _ => acc

def spokenOf (env : Environment) (goal : Expr) : NameSet := spokenGo env deepest goal {}

def theoremPromises (env : Environment) (t : Target) : NameMap (List Name) := Id.run do
  let mut out : NameMap (List Name) := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless t.roots.contains m.getRoot do continue
    for c in data.constants do
      if let .thmInfo i := c then
        if (rangeOf env i.name).isSome && !isRestatement i.value then
          for f in spokenOf env (conclusionOf i.type) do
            if moduleOf env f == m then
              out := out.insert f (i.name :: (out.find? f).getD [])
  return out

def covered (defs : Defs) (promised : NameSet) : NameSet := Id.run do
  let mut out := promised
  let mut again := true
  while again do
    again := false
    for (n, d) in defs do
      if out.contains n || d.users.isEmpty then continue
      if d.users.all (fun u => out.contains u && ((defs.find? u).map (·.module)) == some d.module) then
        out := out.insert n
        again := true
  return out

def label (d : Def) : String :=
  if d.name == `main then s!"main of {d.module}" else shown d.name

def constructs (env : Environment) (d : Def) : List String := Id.run do
  let mut out : List String := []
  let n := d.name
  if (unsafeTwin env n).isSome && (env.find? n matches some (.opaqueInfo _)) then out := s!"partial {label d}" :: out
  if ((env.find? n).map (·.isUnsafe)).getD false then out := s!"unsafe {label d}" :: out
  if isExtern env n then out := s!"extern {label d}" :: out
  else if (Compiler.getImplementedBy? env n).isSome && !out.contains s!"partial {label d}" then
    out := s!"implemented_by {label d}" :: out
  return out

def assumptions (env : Environment) (t : Target) (starts : List Name) : List String := Id.run do
  let mut out : List String := []
  let mut seen : NameSet := {}
  let mut todo := starts
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    for u in c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
      if isOurs env t u then todo := u :: todo
      if (env.find? u matches some (.axiomInfo _)) && !standardAxioms.contains u then
        out := (if u == ``sorryAx then s!"sorry {shown (ownerOf env n)}" else s!"axiom {shown u} in {shown (ownerOf env n)}") :: out
  return out.eraseDups

def readEntries (path : System.FilePath) : IO (List Entry) := do
  unless ← path.pathExists do return []
  let body := ((← IO.FS.readFile path).splitOn "\"").getD 1 ""
  return (body.splitOn "\n").filterMap fun l =>
    let parts := l.splitOn " | "
    let key := (parts.headD "").trimAscii.toString
    if key.isEmpty then none else some { key, why := (" | ".intercalate (parts.drop 1)).trimAscii.toString }

def grownInHistory (dir file : String) : IO (List String) := do
  let git (args : Array String) : IO String := do
    let r ← IO.Process.output { cmd := "git", args := #["-C", dir] ++ args }
    return if r.exitCode == 0 then r.stdout else ""
  let added (s : String) := (s.splitOn "\n").filter fun l => l.startsWith "+" && !l.startsWith "+++"
  let commits := ((← git #["log", "--reverse", "--format=%x00", "--unified=0", "-p", "--", file]).splitOn "\x00").drop 2
  return ((commits.flatMap added) ++ added (← git #["diff", "HEAD", "--unified=0", "--", file])).map fun l => (l.drop 1).toString

structure Seen where
  def_ : Def
  id : Name
  state : String
  keys : List String

def lookAt (t : Target) (mains : List Name) : IO (List Seen × List String) := do
  let env ← importModules (mains.toArray.map ({ module := · })) {}
  let defs := spreadRisk (reach env t)
  let thms := theoremPromises env t
  let promised := defs.foldl (fun s n _ =>
    if thms.contains n || ((env.find? n).map (typePromise env ·.type)).getD false then s.insert n else s) ({} : NameSet)
  let ok := covered defs promised
  let seen := defs.toList.map fun (n, d) =>
    { def_ := d, id := if n == `main then .str d.module "main" else n, keys := constructs env d,
      state := if promised.contains n then "promise" else if ok.contains n then "helper" else "none" }
  return (seen, assumptions env t (defs.foldl (fun l n _ => n :: ((thms.find? n).getD [] ++ l)) []))

def checkPackage (t : Target) : IO (List String × String) := do
  let mut found : NameSet := {}
  let mut keys : Std.HashSet String := {}
  let mut risky : Std.HashSet String := {}
  let mut modOf : Std.HashMap String String := {}
  let mut proven := 0
  let mut helped := 0
  for task in ← t.mains.mapM (fun ms => IO.asTask (lookAt t ms) .dedicated) do
    let (seen, assumed) ← IO.ofExcept task.get
    keys := keys.insertMany assumed
    for s in seen do
      if found.contains s.id then continue
      found := found.insert s.id
      keys := keys.insertMany s.keys
      if s.state == "promise" then proven := proven + 1
      else if s.state == "helper" then helped := helped + 1
      else
        let k := s!"unproven {label s.def_}"
        keys := keys.insert k
        modOf := modOf.insert k s.def_.module.toString
        if s.def_.risky then risky := risky.insert k
  let file (n : String) : System.FilePath := System.FilePath.mk t.dir / "scripts" / n
  let gaps ← readEntries (file "Gaps.lean")
  let reasons ← readEntries (file "Reasons.lean")
  let gapKeys := Std.HashSet.ofList (gaps.map (·.key))
  let reasonKeys := Std.HashSet.ofList (reasons.map (·.key))
  let mut errs : List String := []
  let mut excused := 0
  let mut usedMods : Std.HashSet String := {}
  for k in keys do
    let byMod := (modOf.get? k).map ("module " ++ ·)
    if gapKeys.contains k then
      if reasonKeys.contains k then errs := s!"{k}: on the gap list and also has a reason" :: errs
    else if reasonKeys.contains k || (byMod.map reasonKeys.contains).getD false then
      excused := excused + 1
      if let some b := byMod then usedMods := usedMods.insert b
      if risky.contains k then errs := s!"{k}: can write, delete, send or run commands, so a reason is not enough" :: errs
    else errs := s!"{k}: no promise, no written reason, and not on the gap list" :: errs
  for g in gaps do
    unless keys.contains g.key do errs := s!"{g.key}: no longer needed on the gap list, remove it" :: errs
  for r in reasons do
    if r.why.length < 12 then errs := s!"{r.key}: the reason is missing" :: errs
    unless keys.contains r.key || usedMods.contains r.key do errs := s!"{r.key}: no longer needs a reason, remove it" :: errs
  for g in ← grownInHistory t.dir "scripts/Gaps.lean" do
    errs := s!"{g}: was added to the gap list after it was first committed; the list can only shrink" :: errs
  return (errs.toArray.qsort (· < ·) |>.toList,
    s!"{t.pkg}: {found.toList.length} definitions reached, {proven} with a promise, {helped} helpers of those, {excused} excused with a reason, {gaps.length} gaps")

def names (sep s : String) : List Name := (s.splitOn sep).map String.toName

run_cmd do
  let some spec ← IO.getEnv "PROMISES" | throwError "PROMISES is not set: package;directory;roots;main modules"
  let [pkg, dir, roots, mains] := spec.splitOn ";" | throwError "PROMISES has the wrong shape: {spec}"
  let (errs, line) ← checkPackage { pkg, dir, roots := names "," roots, mains := (mains.splitOn ",").map (names "+") }
  for e in errs do IO.println s!"    {e}"
  IO.println line
  unless errs.isEmpty do throwError "{errs.length} definitions break the promise rule in {pkg}"

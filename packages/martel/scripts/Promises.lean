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

def fileCalls : List Name := [`System.FilePath.readDir, `System.FilePath.pathExists, `IO.FS.readFile]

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

def sameThing : List Name :=
  [``rfl, ``Eq.refl, ``HEq.refl, ``HEq.rfl, ``Iff.refl, ``Iff.rfl, ``trivial, ``True.intro, ``eq_self, ``iff_self]

def passesOn : List (Name × List Nat) :=
  [(``id, [1]), (``Eq.symm, [3]), (``Eq.trans, [4, 5]), (``Eq.mp, [2, 3]), (``Eq.mpr, [2, 3]), (``Iff.symm, [2]), (``Iff.trans, [3, 4]),
    (``Iff.of_eq, [2]), (``propext, [2]), (``funext, [4]), (``of_eq_true, [1]), (``eq_true, [1]), (``congrArg, [5]), (``congrFun, [4]),
    (``congr, [6, 7]), (``And.left, [2]), (``And.right, [2])]

def proofArgs (env : Environment) (type : Expr) : List Nat := Id.run do
  let erased := erasedArgs env type
  let mut out := []
  let mut t := type
  for i in [0:erased.size] do
    if erased[i]! && !endsInSort t.bindingDomain! then out := i :: out
    t := t.bindingBody!
  return out

def isRestatement (env : Environment) : Nat → Expr → Bool
  | 0, _ => true
  | f + 1, .lam _ _ b _ | f + 1, .mdata _ b | f + 1, .proj _ _ b => isRestatement env f b
  | f + 1, .letE _ _ v b _ => isRestatement env f (b.instantiate1 v)
  | f + 1, e =>
    let args := e.getAppArgs
    let all (at_ : List Nat) := !at_.isEmpty && at_.all fun i => (args[i]?.map (isRestatement env f)).getD false
    match e.getAppFn with
    | .lam .. => isRestatement env f e.headBeta
    | .const n us =>
      if sameThing.contains n then true
      else if let some (_, at_) := passesOn.find? (·.1 == n) then all at_
      else match env.find? n with
        | some (.ctorInfo c) => all (proofArgs env c.type)
        | some (.thmInfo i) => isRestatement env f ((i.value.instantiateLevelParams i.levelParams us).beta args)
        | _ => false
    | _ => false

def provenParts (env : Environment) : Nat → Expr → Expr → List Expr
  | 0, _, _ => []
  | f + 1, goal, .lam _ _ b _ | f + 1, goal, .mdata _ b => provenParts env f goal b
  | f + 1, goal, .letE _ _ v b _ => provenParts env f goal (b.instantiate1 v)
  | f + 1, goal, e =>
    match e.getAppFn, e.getAppArgs with
    | .const ``And.intro _, #[a, b, p, q] => provenParts env f a p ++ provenParts env f b q
    | .lam .., _ => provenParts env f goal e.headBeta
    | _, _ => if isRestatement env deepest e then [] else [conclusionOf goal]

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
        if (rangeOf env i.name).isSome then
          let spoken := (provenParts env deepest i.type i.value).foldl (fun s p => s ++ spokenOf env p) {}
          for f in spokenOf env (conclusionOf i.type) do
            if spoken.contains f && moduleOf env f == m then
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

structure Shape where
  branches : Nat := 0
  depth : Nat := 0

def Shape.beside (a b : Shape) : Shape := ⟨a.branches + b.branches, max a.depth b.depth⟩

def shapeOf (env : Environment) : Expr → StateM (Std.HashMap Expr Shape) Shape
  | e@(.app f a) => do
    if let some s := (← get).get? e then return s
    let head := f.getAppFn.constName?.getD .anonymous
    let i := f.getAppNumArgs
    let erased := ((env.find? head).map fun (c : ConstantInfo) => erasedArgs env c.type).getD #[]
    let s ← shapeOf env f
    let out ← if erased[i]?.getD false then pure s else do
      let inner ← shapeOf env a
      let isMatch := head matches .str _ _ && (head.getString!.startsWith "match_" || head.getString! == "casesOn")
      let isIf := [``ite, ``dite, ``cond].contains head
      let last := if head == ``cond then 3 else 4
      if isMatch && a.isLambda then pure (s.beside ⟨inner.branches + 1, inner.depth + 1⟩)
      else if isIf && i + 1 == last then pure (s.beside ⟨inner.branches + 1, inner.depth + 1⟩)
      else pure (s.beside inner)
    modify (·.insert e out)
    return out
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => shapeOf env b
  | .letE _ t v b _ => do
    let inner ← shapeOf env b
    if isStatement env 64 [] t then return inner else return (← shapeOf env v).beside inner
  | _ => return {}

def maxFileLines : Nat := 2000
def maxLines : Nat := 200
def maxBranches : Nat := 80
def maxDepth : Nat := 12

def oversize (env : Environment) (d : Def) : List String :=
  let lines := ((rangeOf env d.name).map fun r => r.endPos.line - r.pos.line + 1).getD 0
  let s := ((bodyOf env d.name).map fun b => ((shapeOf env b).run {}).1).getD {}
  let over (kind : String) (n limit : Nat) := if n > limit then [s!"{kind} {label d}"] else []
  over "long" lines maxLines ++ over "branchy" s.branches maxBranches ++ over "deep" s.depth maxDepth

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

def git? (dir : String) (args : Array String) : IO (Option String) := do
  let r ← IO.Process.output { cmd := "git", args := #["-C", dir] ++ args }
  return if r.exitCode == 0 then some r.stdout else none

def grownInHistory (dir file : String) : IO (List String) := do
  let git (args : Array String) : IO String := return (← git? dir args).getD ""
  let added (s : String) := (s.splitOn "\n").filter fun l => l.startsWith "+" && !l.startsWith "+++"
  let commits := ((← git #["log", "--reverse", "--format=%x00", "--unified=0", "-p", "--", file]).splitOn "\x00").drop 2
  return ((commits.flatMap added) ++ added (← git #["diff", "HEAD", "--unified=0", "--", file])).map fun l => (l.drop 1).toString

structure Before where
  touched : List String
  lines : Array String
  starts : Std.HashMap String (List Nat)

def beforeBranch (dir : String) : IO (Option Before) := do
  let some base ← git? dir #["merge-base", "origin/main", "HEAD"] | return none
  let base := base.trimAscii.toString
  let some edited ← git? dir #["diff", "--name-only", "--no-renames", "--relative", base, "--", "*.lean"] | return none
  let some untracked ← git? dir #["ls-files", "--others", "--exclude-standard", "--", "*.lean"] | return none
  let names (s : String) := (s.splitOn "\n").filter (!·.isEmpty)
  let mut lines : Array String := #[]
  for f in names edited do
    if let some text ← git? dir #["show", s!"{base}:./{f}"] then lines := lines ++ (text.splitOn "\n").toArray
  let starts := lines.zipIdx.foldl (fun m (l, i) => m.alter l fun is => some (i :: is.getD [])) {}
  return some { touched := names edited ++ names untracked, lines, starts }

def Before.has (b : Before) (text : List String) : Bool :=
  let indent (l : String) := (l.takeWhile (· == ' ')).toString.length
  let first := text.headD ""
  (b.starts.getD first []).any fun i =>
    (b.lines.extract i (i + text.length)).toList == text &&
      ((b.lines.extract (i + text.length) b.lines.size).find? (!·.trimAscii.isEmpty)).all (indent · ≤ indent first)

def changedOf (dir : String) (b : Before) (listed : List (String × Name × DeclarationRange)) : IO (List String) := do
  let mut out := []
  for f in b.touched do
    let mine := listed.filter fun (_, m, _) => m.toString.replace "." "/" ++ ".lean" == f
    if mine.isEmpty then continue
    let now := (← IO.FS.lines (System.FilePath.mk dir / f))
    for (name, _, r) in mine do
      unless b.has (now.extract (r.pos.line - 1) r.endPos.line).toList do out := name :: out
  return out.toArray.qsort (· < ·) |>.toList

structure Layer where
  name : String
  members : List String

def Layer.has (l : Layer) (m : Name) : Bool := l.members.any fun p =>
  if p.endsWith ".*" then m.toString.startsWith (p.dropEnd 1).toString else p == m.toString

def layerOf (layers : List Layer) (m : Name) : Option Nat := layers.findIdx? (·.has m)

def moduleRules (env : Environment) (t : Target) (layers : List Layer) : IO (List String × List String) := do
  let mut keys := []
  let mut errs := []
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless t.roots.contains m.getRoot do continue
    let text ← IO.FS.readFile (System.FilePath.mk t.dir / (m.toString.replace "." "/" ++ ".lean"))
    if (text.splitOn "\n").length - 1 > maxFileLines then keys := s!"big {m}" :: keys
    let some mine := layerOf layers m
      | errs := s!"{m}: not listed in scripts/Layers.lean" :: errs
    for i in data.imports do
      if let some other := layerOf layers i.module then
        if other > mine then keys := s!"imports {m} {i.module}" :: keys
  return (keys, errs)

def problem (key : String) : String :=
  match key.splitOn " " with
  | "long" :: _ => s!"longer than {maxLines} lines"
  | "branchy" :: _ => s!"more than {maxBranches} branches"
  | "deep" :: _ => s!"choices nested more than {maxDepth} deep"
  | "big" :: _ => s!"file longer than {maxFileLines} lines"
  | "imports" :: _ => "imports a module from a higher layer"
  | _ => "no promise"


structure TrustedEntry where
  key : String
  nums : List String
  print : String
  why : String

def parseTrusted (text : String) : List TrustedEntry :=
  let body := (text.splitOn "\"").getD 1 ""
  (body.splitOn "\n").filterMap fun l =>
    let t := l.trimAscii.toString
    if t.isEmpty then none else
    match t.splitOn " | " with
    | k :: ns :: pr :: rest => some { key := k.trimAscii.toString, nums := (ns.trimAscii.toString.splitOn " ").filter (!·.isEmpty), print := pr.trimAscii.toString, why := " | ".intercalate rest }
    | _ => none

def readTrusted (path : System.FilePath) : IO (List TrustedEntry) := do
  unless ← path.pathExists do return []
  return parseTrusted (← IO.FS.readFile path)

def trustedTotal : Nat := 22

def typeOf (env : Environment) (n : Name) : Expr := ((env.find? n).map (·.type)).getD (.const .anonymous [])

def syscallName : Name := `Posix.syscall6
def mmapName : Name := `Posix.mmap

def sysNums (e : Expr) : List Nat := Id.run do
  let mut out : List Nat := []
  let mut todo := #[e]
  while h : todo.size > 0 do
    let e := todo[todo.size - 1]
    todo := todo.pop
    match e with
    | .app .. =>
      if e.getAppFn.constName? == some syscallName then
        if let some a := e.getAppArgs[0]? then
          if let some (.lit (.natVal n)) := a.find? (fun | .lit (.natVal _) => true | _ => false) then out := n :: out
      todo := todo.push e.getAppFn
      for a in e.getAppArgs do todo := todo.push a
    | .lam _ _ b _ => todo := todo.push b
    | .letE _ _ v b _ => todo := todo.push b; todo := todo.push v
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

def loopNames : List String :=
  ["List.foldl", "List.foldr", "List.find?", "List.filter", "List.filterMap", "List.any", "List.all", "List.map",
   "List.forIn", "List.forM", "List.flatMap", "List.zip", "List.zipIdx", "Array.foldl", "Array.foldr", "Array.any",
   "Array.all", "Array.filter", "Array.map", "Array.forIn", "Array.forM", "ForIn.forIn", "ForM.forM"]

def isLoop (n : Name) : Bool := loopNames.contains n.toString

def hasNat (t : Expr) : Bool := Id.run do
  let mut todo := #[t]
  while h : todo.size > 0 do
    let e := todo[todo.size - 1]
    todo := todo.pop
    if e.constName? == some `Nat then return true
    match e with
    | .app f a => todo := (todo.push f).push a
    | .forallE _ d b _ => todo := (todo.push d).push b
    | .lam _ d b _ => todo := (todo.push d).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return false

def hashOf (s : String) : String :=
  let h := s.toList.foldl (fun h c => (h * 131 + c.toNat + 1) % 1000000007) 5381
  toString h

def sourceOf (dir : String) (env : Environment) (n : Name) : IO String := do
  let path := System.FilePath.mk dir / ((moduleOf env n).toString.replace "." "/" ++ ".lean")
  let lines := (← IO.FS.readFile path).splitOn "\n"
  match rangeOf env n with
  | none => return "no range"
  | some r => return String.intercalate "\n" (lines.extract (r.pos.line - 1) r.endPos.line)

def ownedBy (env : Environment) (n : Name) : List Name := Id.run do
  let mut out : List Name := []
  for data in env.header.moduleData do
    if data.constNames.contains n then
      for c in data.constants do
        if c.name != n && ownerOf env c.name == n then out := c.name :: out
  return out

def checkTrusted (dir : String) (env : Environment) (defs : Defs) (promised : NameSet) : IO (List String × NameSet × NameSet) := do
  let entries ← readTrusted (System.FilePath.mk dir / "scripts" / "Trusted.lean")
  let mut errs : List String := []
  let mut names : NameSet := {}
  let mut blocked : NameSet := {}
  if entries.isEmpty then return ([], names, blocked)
  if entries.length != trustedTotal then errs := s!"trusted list: {entries.length} entries, not {trustedTotal}" :: errs
  for e in entries do
    let n := e.key.toName
    names := names.insert n
    if e.why.length < 12 then errs := s!"trusted {e.key}: the assumption is missing" :: errs
    unless defs.contains n do errs := s!"trusted {e.key}: not reached as a definition" :: errs; continue
    let owned := ownedBy env n
    let body := (bodyOf env n).getD (.const .anonymous [])
    let mut used : List Name := (usedAtRunTime env body).toList
    let mut nums : List Nat := sysNums body
    let mut recs : List (Name × Bool) := [(n, hasNat (typeOf env n))]
    for o in owned do
      let ob := (bodyOf env o).getD (.const .anonymous [])
      used := used ++ (usedAtRunTime env ob).toList
      nums := nums ++ sysNums ob
      recs := recs ++ [(o, hasNat (typeOf env o))]
    let isExtern := n == syscallName || n == mmapName
    let fileCall := used.any (fun u => riskyPrimitives.contains u || fileCalls.contains u)
    let direct := nums != [] || used.contains mmapName || fileCall
    if !isExtern && !direct then errs := s!"trusted {e.key}: does not call syscall6, mmap or a file operation itself" :: errs
    let mut tokens : List String := (nums.map toString).eraseDups
    if used.contains mmapName then tokens := "mmap" :: tokens
    if fileCall then tokens := "file" :: tokens
    if !isExtern && tokens.toArray.qsort (· < ·) != e.nums.toArray.qsort (· < ·) then
      errs := s!"trusted {e.key}: the line says {e.nums}, the code uses {tokens}" :: errs
    let src ← sourceOf dir env n
    if hashOf src != e.print then errs := s!"trusted {e.key}: the code changed since it was listed (fingerprint {hashOf src}, line {e.print})" :: errs
    if let some r := rangeOf env n then
      if r.endPos.line - r.pos.line + 1 > 20 then errs := s!"trusted {e.key}: more than 20 lines" :: errs
    for u in used do
      if isLoop u then errs := s!"trusted {e.key}: loops over a list ({u} {used}), not a byte count" :: errs
    for (o, nat) in recs do
      let ob := (bodyOf env o).getD (.const .anonymous [])
      if (usedAtRunTime env ob).contains o && !nat then errs := s!"trusted {o}: loops without a byte count" :: errs
  for e in entries do
    let n := e.key.toName
    for u in ((defs.find? n).map (·.users.toList)).getD [] do
      if !promised.contains u && !names.contains u then blocked := blocked.insert u
  return (errs, names, blocked)

structure Seen where
  def_ : Def
  id : Name
  state : String
  keys : List String
  shape : List String
  range : Option DeclarationRange

def lookAt (t : Target) (layers : List Layer) (mains : List Name) : IO (List Seen × List String × List String × NameSet × NameSet) := do
  let env ← importModules (mains.toArray.map ({ module := · })) {}
  let defs := spreadRisk (reach env t)
  let thms := theoremPromises env t
  let promised := defs.foldl (fun s n _ =>
    if thms.contains n || ((env.find? n).map (typePromise env ·.type)).getD false then s.insert n else s) ({} : NameSet)
  let ok := covered defs promised
  let seen := defs.toList.map fun (n, d) =>
    { def_ := d, id := if n == `main then .str d.module "main" else n, keys := constructs env d, shape := oversize env d,
      range := rangeOf env n, state := if promised.contains n then "promise" else if ok.contains n then "helper" else "none" }
  let (shape, errs) ← moduleRules env t layers
  let (terrs, tnames, blocked) ← checkTrusted t.dir env defs promised
  return (seen, assumptions env t (defs.foldl (fun l n _ => n :: ((thms.find? n).getD [] ++ l)) []) ++ shape, errs ++ terrs, tnames, blocked)

def trustedNews (dir : String) (now : List TrustedEntry) : IO (List String) := do
  let some base ← git? dir #["merge-base", "origin/main", "HEAD"] | return []
  let old := match ← git? dir #["show", s!"{base.trimAscii.toString}:scripts/Trusted.lean"] with
    | some text => parseTrusted text
    | none => []
  let added := now.filter fun e => !old.any fun o => o.key == e.key
  let changed := now.filter fun e => old.any fun o => o.key == e.key && (o.nums != e.nums || o.print != e.print || o.why != e.why)
  let line (e : TrustedEntry) := e.key ++ " (" ++ " ".intercalate e.nums ++ ", " ++ e.print ++ ")"
  let mut out : List String := []
  if !added.isEmpty then out := ("trusted entries added since origin/main: " ++ ", ".intercalate (added.map line)) :: out
  if !changed.isEmpty then out := ("trusted entries changed since origin/main: " ++ ", ".intercalate (changed.map line)) :: out
  return out

def checkPackage (t : Target) : IO (List String × String) := do
  let file (n : String) : System.FilePath := System.FilePath.mk t.dir / "scripts" / n
  let layers := (← readEntries (file "Layers.lean")).map fun e => { name := e.key, members := e.why.splitOn " " : Layer }
  let mut errs : List String := []
  let mut found : NameSet := {}
  let mut keys : Std.HashSet String := {}
  let mut risky : Std.HashSet String := {}
  let mut modOf : Std.HashMap String String := {}
  let mut open_ : List (String × Name × DeclarationRange) := []
  let mut proven := 0
  let mut helped := 0
  let mut trustedCount := 0
  let mut trustedNames : NameSet := {}
  let mut blockedNames : NameSet := {}
  for task in ← t.mains.mapM (fun ms => IO.asTask (lookAt t layers ms) .dedicated) do
    let (seen, assumed, unlisted, tnames, blocked) ← IO.ofExcept task.get
    trustedNames := trustedNames.insertMany tnames.toList
    blockedNames := blockedNames.insertMany blocked.toList
    errs := unlisted.filter (!errs.contains ·) ++ errs
    keys := keys.insertMany assumed
    for s in seen do
      if found.contains s.id then continue
      found := found.insert s.id
      if !tnames.contains s.def_.name then keys := keys.insertMany (s.keys ++ s.shape)
      if s.state == "promise" then proven := proven + 1
      else if s.state == "helper" then
        if blockedNames.contains s.def_.name then
          keys := keys.insert s!"unproven {label s.def_}"
          modOf := modOf.insert s!"unproven {label s.def_}" s.def_.module.toString
          if let some r := s.range then open_ := (label s.def_, s.def_.module, r) :: open_
        else helped := helped + 1
      else if tnames.contains s.def_.name then
        trustedCount := trustedCount + 1
      else
        let k := s!"unproven {label s.def_}"
        keys := keys.insert k
        modOf := modOf.insert k s.def_.module.toString
        if s.def_.risky then risky := risky.insert k
        if let some r := s.range then open_ := (label s.def_, s.def_.module, r) :: open_
  let proofGaps ← readEntries (file "Gaps.lean")
  let shapeGaps ← readEntries (file "ShapeGaps.lean")
  let gaps := proofGaps ++ shapeGaps
  let reasons ← readEntries (file "Reasons.lean")
  let gapKeys := Std.HashSet.ofList (gaps.map (·.key))
  let reasonKeys := Std.HashSet.ofList (reasons.map (·.key))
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
    else errs := s!"{k}: {problem k}, no written reason, and not on the gap list" :: errs
  for g in gaps do
    unless keys.contains g.key do errs := s!"{g.key}: no longer needed on the gap list, remove it" :: errs
  for r in reasons do
    if r.why.length < 12 then errs := s!"{r.key}: the reason is missing" :: errs
    unless keys.contains r.key || usedMods.contains r.key do errs := s!"{r.key}: no longer needs a reason, remove it" :: errs
  for g in (← grownInHistory t.dir "scripts/Gaps.lean") ++ (← grownInHistory t.dir "scripts/ShapeGaps.lean") do
    errs := s!"{g}: was added to the gap list after it was first committed; the list can only shrink" :: errs
  let changed ← match ← beforeBranch t.dir with
    | none => pure s!"\n{t.pkg}: cannot compare with origin/main, so changed gaps are not listed"
    | some b =>
      let names ← changedOf t.dir b (open_.filter fun g => gapKeys.contains s!"unproven {g.1}")
      pure (if names.isEmpty then "" else s!"\n{t.pkg}: changed since origin/main and still unproven: {", ".intercalate names}")
  let news ← trustedNews t.dir (← readTrusted (file "Trusted.lean"))
  let news := news.foldl (fun acc l => acc ++ s!"\n{t.pkg}: {l}") ""
  return (errs.toArray.qsort (· < ·) |>.toList,
    s!"{t.pkg}: {found.toList.length} definitions reached, {proven} with a promise, {helped} helpers of those, {trustedCount} trusted, {excused} excused with a reason, {proofGaps.length} gaps; {shapeGaps.length} size or import gaps{changed}{news}")

def names (sep s : String) : List Name := (s.splitOn sep).map String.toName

run_cmd do
  let some spec ← IO.getEnv "PROMISES" | throwError "PROMISES is not set: package;directory;roots;main modules"
  let [pkg, dir, roots, mains] := spec.splitOn ";" | throwError "PROMISES has the wrong shape: {spec}"
  let (errs, line) ← checkPackage { pkg, dir, roots := names "," roots, mains := (mains.splitOn ",").map (names "+") }
  for e in errs do IO.println s!"    {e}"
  IO.println line
  unless errs.isEmpty do throwError "{errs.length} problems with the promises, sizes or imports of {pkg}"

namespace Leash.State

def unlines (xs : List String) : String :=
  xs.foldl (fun acc l => acc ++ l ++ "\n") ""

inductive JobStatus where
  | running
  | stopped
  | done (exitCode : Int)

structure JobEntry where
  id : Nat
  pid : Nat
  cmd : String
  status : JobStatus
  members : List (Nat × Option Nat) := []
  pipefail : Bool := false
  group : Bool := false
  foreign : Bool := false
  aged : Bool := false
  stopSig : Nat := 20
  sub : Bool := false
  drains : Bool := false

structure HistoryBuf where
  cur : List String := []
  prev : List String := []
  curLen : Nat := 0

abbrev AssocArr := List (Nat × String × String)

inductive Session where
  | none
  | prompt
  | nested
  | command
deriving BEq

def Session.inner : Session → Session
  | .prompt => .nested
  | m => m

structure Place where
  on : Bool := false
  line : Nat := 0
  text : String := ""
  file : String := ""
  trapping : Bool := false
  depth : Nat := 0
  reseed : Bool := true
  seed : Nat := 0
  started : Int := 0
  now : Int := 0
  wall : Int := 0
  calls : List (Nat × String) := []
  bodies : List (String × Nat × String) := []
  uid : Nat := 0
  euid : Nat := 0
  host : String := ""
  exe : String := ""
  arg0 : String := "leash"
  subExits : List (Nat × Int) := []
  plain : List String := []

structure ShellExt where
  assocs : List (String × AssocArr) := []
  localAssocs : List (List (String × Option AssocArr)) := []
  namerefs : List (Nat × String × String) := []
  extglob : Bool := false
  globstar : Bool := false
  functrace : Bool := false
  errtrace : Bool := false
  pipeStatus : List Int := [0]
  compSpecs : AssocArr := []
  keyBinds : List (String × String × String) := []
  dirStack : List String := []
  hooks : Bool := false
  execTail : Bool := false
  tails : List (UInt32 × Nat × Bool) := []
  jobPid : Nat := 0
  shared : Bool := false
  direct : Nat := 0
  quitOff : Bool := false
  openJobs : Bool := false
  allexport : Bool := false
  noclobber : Bool := false
  startUmask : Nat := 18
  caseVars : List (String × Bool) := []
  callNames : List String := []
  toExport : List String := []
  prompting : Bool := false
  inputFlag : String := ""
  jobStdin : Nat := 0
  bare : Bool := false
  sigMask : Nat := 0
  holdTraps : Bool := false
  abort : Option Int := none
  session : Session := .none
  looping : Bool := false
  loops : Nat := 0
  calm : Bool := false
  line : String := ""
  inner : Bool := false
  shownTraps : List (String × String) := []
  fatalMask : Nat := 0
  ignored : Option Nat := none
  killedBy : Nat := 0
  trapExit : Option Int := none
  prior : Option Int := none
  discard : Bool := false
  oneShot : Bool := false
  bodyFault : String := ""
  replies : Bool := false
  nocasematch : Bool := false
  nocaseglob : Bool := false
  failglob : Bool := false
  inheritErrexit : Bool := false
  place : Place := {}

structure ReplState where
  cwd : String
  env : List (String × String)
  vars : List (String × String)
  history : HistoryBuf := {}
  sandboxRoot : Option String
  initCwd : String
  initEnv : List (String × String)
  lastExit : Int := 0
  themeDark : Bool := true
  interactiveTty : Bool := false
  aliases : List (String × String) := []
  funcs : List (String × String) := []
  posArgs : List String := []
  errexit : Bool := false
  nounset : Bool := false
  pipefail : Bool := false
  xtrace : Bool := false
  noglob : Bool := false
  traps : List (String × String) := []
  readonlyVars : List String := []
  umask : Nat := 18
  fds : List (Nat × String) := []
  jobs : List JobEntry := []
  nextJobId : Nat := 1
  lastBgPid : Option Nat := none
  getoptsPos : Nat := 0
  getoptsIdx : Nat := 1
  locals : List (List (String × Option String)) := []
  arrays : List (String × List (Nat × String)) := []
  localArrays : List (List (String × Option (List (Nat × String)))) := []
  intVars : List String := []
  nullglob : Bool := false
  dotglob : Bool := false
  pid : Nat := 1
  ppid : Nat := 0
  x : ShellExt := {}

def bashHash (s : String) : Nat :=
  s.toUTF8.foldl (fun h b => ((h * 16777619) % 4294967296).xor b.toNat) 2166136261

def assocGet (k : String) (m : AssocArr) : Option String :=
  (m.find? (·.2.1 == k)).map (·.2.2)

def assocSet (nb : Nat) (k v : String) (m : AssocArr) : AssocArr :=
  if m.any (·.2.1 == k) then m.map (fun e => if e.2.1 == k then (e.1, k, v) else e)
  else
    let b := bashHash k % nb
    m.takeWhile (·.1 < b) ++ (b, k, v) :: m.dropWhile (·.1 < b)

def assocDel (k : String) (m : AssocArr) : AssocArr :=
  m.filter (·.2.1 != k)

def resolveRefF : Nat → List (Nat × String × String) → String → String
  | 0, _, k => k
  | f + 1, refs, k =>
    match refs.find? (·.2.1 == k) with
    | some (_, _, t) => if t.isEmpty then k else resolveRefF f refs t
    | none => k

def refName (s : ReplState) (k : String) : String :=
  match s.x.namerefs with
  | [] => k
  | refs => resolveRefF (refs.length + 1) refs k

def setAssoc (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest
    else (k', v') :: setAssoc k v rest

def unsetAssoc (k : String) : List (String × String) → List (String × String)
  | [] => []
  | (k', v') :: rest =>
    if k == k' then unsetAssoc k rest
    else (k', v') :: unsetAssoc k rest

def lookupAssoc (k : String) : List (String × String) → Option String
  | [] => none
  | (k', v') :: rest =>
    if k == k' then some v'
    else lookupAssoc k rest

def setNatAssoc (k : Nat) (v : String) : List (Nat × String) → List (Nat × String)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest
    else (k', v') :: setNatAssoc k v rest

def unsetNatAssoc (k : Nat) : List (Nat × String) → List (Nat × String)
  | [] => []
  | (k', v') :: rest =>
    if k == k' then unsetNatAssoc k rest
    else (k', v') :: unsetNatAssoc k rest

def lookupNatAssoc (k : Nat) : List (Nat × String) → Option String
  | [] => none
  | (k', v') :: rest =>
    if k == k' then some v'
    else lookupNatAssoc k rest

def setEnvVar (s : ReplState) (k v : String) : ReplState :=
  { s with env := setAssoc k v s.env }

def getEnvVar (s : ReplState) (k : String) : Option String :=
  lookupAssoc k s.env

def unsetVar (s : ReplState) (k0 : String) : ReplState :=
  let k := refName s k0
  { s with vars := unsetAssoc k s.vars, env := unsetAssoc k s.env }

def getShellVarRaw (s : ReplState) (k : String) : Option String :=
  match lookupAssoc k s.vars with
  | some v => some v
  | none => lookupAssoc k s.env

def getShellVar (s : ReplState) (k : String) : Option String :=
  getShellVarRaw s (refName s k)

def assignShellVarRaw (s : ReplState) (k v : String) : ReplState :=
  match lookupAssoc k s.env with
  | some _ => { s with env := setAssoc k v s.env, vars := unsetAssoc k s.vars }
  | none =>
    if s.x.allexport || s.x.toExport.contains k then { s with env := setAssoc k v s.env, vars := unsetAssoc k s.vars }
    else { s with vars := setAssoc k v s.vars }

def assignShellVar (s : ReplState) (k v : String) : ReplState :=
  assignShellVarRaw s (refName s k) v

def isReadonly (s : ReplState) (k : String) : Bool :=
  s.readonlyVars.contains k

def markReadonly (s : ReplState) (k : String) : ReplState :=
  if s.readonlyVars.contains k then s
  else { s with readonlyVars := k :: s.readonlyVars }

def refCycle (s : ReplState) (k : String) : Bool :=
  match s.x.namerefs with
  | [] => false
  | refs => let r := resolveRefF (refs.length + 1) refs k; refs.any (fun e => e.2.1 == r && !e.2.2.isEmpty)

def assignShellVarChecked (s : ReplState) (k v : String) : Except String ReplState :=
  if isReadonly s k then .error (k ++ ": readonly variable")
  else if refCycle s k then .error ("warning: " ++ k ++ ": circular name reference")
  else .ok (assignShellVar s k v)

def unsetVarChecked (s : ReplState) (k : String) : Except String ReplState :=
  if isReadonly s k then .error (k ++ ": readonly variable")
  else .ok (unsetVar s k)

def exportShellVar (s : ReplState) (k : String) : ReplState :=
  match lookupAssoc k s.vars with
  | some v => { s with env := setAssoc k v s.env, vars := unsetAssoc k s.vars }
  | none =>
    if (lookupAssoc k s.env).isSome || s.x.toExport.contains k then s
    else { s with x.toExport := k :: s.x.toExport }

def unexportVar (s : ReplState) (k : String) : ReplState :=
  let s := if s.x.toExport.isEmpty then s else { s with x.toExport := s.x.toExport.filter (· != k) }
  match lookupAssoc k s.env with
  | some v => { s with vars := setAssoc k v s.vars, env := unsetAssoc k s.env }
  | none => s

def funcKey (name : String) : String := "BASH_FUNC_" ++ name ++ "%%"

def funcText (src : String) : String :=
  let body := src.trimAscii.toString
  if body.startsWith "{" then "() " ++ body else "() { " ++ body ++ "\n}"

def exportFunc (s : ReplState) (name : String) : ReplState :=
  match lookupAssoc name s.funcs with
  | some src => { s with env := setAssoc (funcKey name) (funcText src) s.env }
  | none => s

def setFunc (s : ReplState) (name src : String) : ReplState :=
  let next := { s with funcs := setAssoc name src s.funcs }
  if s.x.allexport || (lookupAssoc (funcKey name) s.env).isSome then exportFunc next name else next

def getFunc (s : ReplState) (name : String) : Option String :=
  lookupAssoc name s.funcs

def unsetFunc (s : ReplState) (name : String) : ReplState :=
  { s with funcs := unsetAssoc name s.funcs, env := unsetAssoc (funcKey name) s.env }

def signalNames : List String :=
  ["HUP", "INT", "QUIT", "ILL", "TRAP", "ABRT", "BUS", "FPE", "KILL", "USR1", "SEGV", "USR2", "PIPE", "ALRM", "TERM",
   "STKFLT", "CHLD", "CONT", "STOP", "TSTP", "TTIN", "TTOU", "URG", "XCPU", "XFSZ", "VTALRM", "PROF", "WINCH", "IO",
   "PWR", "SYS", "", "", "RTMIN"] ++ (List.range 15).map (fun n => s!"RTMIN+{n + 1}") ++
    (List.range 14).map (fun n => s!"RTMAX-{14 - n}") ++ ["RTMAX"]

def signalName (n : Nat) : Option String :=
  if n == 0 then none else signalNames[n - 1]?.filter (!·.isEmpty)

def signalOf (name : String) : Option (String × Nat) :=
  match name.toNat? with
  | some n => (signalName n).map (·, n)
  | none => if name.isEmpty then none else (signalNames.findIdx? (· == name)).map (fun i => (name, i + 1))

def normTrapSig (sig : String) : String :=
  let up := sig.toUpper
  match up with
  | "0" | "EXIT" | "SIGEXIT" => "EXIT"
  | "2" | "INT" | "SIGINT" => "INT"
  | "15" | "TERM" | "SIGTERM" => "TERM"
  | "1" | "HUP" | "SIGHUP" => "HUP"
  | "3" | "QUIT" | "SIGQUIT" => "QUIT"
  | _ => ((signalOf (if up.startsWith "SIG" then (up.drop 3).toString else up)).map (·.1)).getD up

def setTrap (s : ReplState) (sig cmd : String) : ReplState :=
  { s with traps := setAssoc (normTrapSig sig) cmd s.traps }

def clearTrap (s : ReplState) (sig : String) : ReplState :=
  { s with traps := unsetAssoc (normTrapSig sig) s.traps }

def getTrap (s : ReplState) (sig : String) : Option String :=
  lookupAssoc (normTrapSig sig) s.traps

def setFdPath (s : ReplState) (fd : Nat) (path : String) : ReplState :=
  { s with fds := setNatAssoc fd path s.fds }

def closeFdPath (s : ReplState) (fd : Nat) : ReplState :=
  { s with fds := unsetNatAssoc fd s.fds }

def lookupFdPath (s : ReplState) (fd : Nat) : Option String :=
  lookupNatAssoc fd s.fds

@[noinline] def setOptChar (s : ReplState) (flag : Char) (on : Bool) : Option ReplState :=
  match flag with
  | 'e' => some { s with errexit := on }
  | 'u' => some { s with nounset := on }
  | 'f' => some { s with noglob := on }
  | 'x' => some { s with xtrace := on }
  | 'T' => some { s with x.functrace := on }
  | 'E' => some { s with x.errtrace := on }
  | 'a' => some { s with x.allexport := on }
  | 'C' => some { s with x.noclobber := on }
  | _ => none

def setOptName (s : ReplState) (name : String) (on : Bool) : Option ReplState :=
  match name with
  | "pipefail" => some { s with pipefail := on }
  | "errexit" => setOptChar s 'e' on
  | "nounset" => setOptChar s 'u' on
  | "noglob" => setOptChar s 'f' on
  | "xtrace" => setOptChar s 'x' on
  | "functrace" => setOptChar s 'T' on
  | "errtrace" => setOptChar s 'E' on
  | "allexport" => setOptChar s 'a' on
  | "noclobber" => setOptChar s 'C' on
  | _ => none

def applyOptChars (s : ReplState) (on : Bool) : List Char → Option ReplState
  | [] => some s
  | c :: rest =>
    match setOptChar s c on with
    | some s' => applyOptChars s' on rest
    | none => none

def optFlagsStr (s : ReplState) : String :=
  let flag := fun (on : Bool) (text : String) => if on then text else ""
  flag s.x.allexport "a" ++ flag s.errexit "e" ++ flag s.noglob "f" ++ "h" ++ flag s.x.prompting "im" ++
    flag s.nounset "u" ++ flag s.xtrace "x" ++ "B" ++ flag s.x.noclobber "C" ++ flag s.x.errtrace "E" ++ flag s.x.prompting "H" ++
    flag s.x.functrace "T" ++ s.x.inputFlag

def octalDigitChar (n : Nat) : Char :=
  Char.ofNat ('0'.toNat + (n % 8))

def formatUmask (m : Nat) : String :=
  let v := m % 512
  String.ofList [
    '0',
    octalDigitChar (v / 64),
    octalDigitChar ((v / 8) % 8),
    octalDigitChar (v % 8)
  ]

def parseOctalMask (str : String) : Option Nat :=
  let cs := str.toList
  if cs.isEmpty then none
  else
    cs.foldl (fun acc c =>
      match acc with
      | none => none
      | some n =>
        if c >= '0' && c <= '7' then
          some (n * 8 + (c.toNat - '0'.toNat))
        else none) (some 0)

def lookupJob (s : ReplState) (id : Nat) : Option JobEntry :=
  s.jobs.find? (fun j => j.id == id)

def addJob (s : ReplState) (pid : Nat) (cmd : String) (status : JobStatus := .running)
    (members : List (Nat × Option Nat) := [(pid, none)]) (pipefail group : Bool := false) :
    ReplState × Nat :=
  let id := s.nextJobId
  let entry : JobEntry := {
    id := id
    pid := pid
    cmd := cmd
    status := status
    members := members
    pipefail := pipefail
    group := group
  }
  ({ s with
      jobs := s.jobs ++ [entry]
      nextJobId := id + 1
      lastBgPid := some pid }, id)

def addProcSub (s : ReplState) (pid : Nat) (drains : Bool) : ReplState :=
  let (ended, kept) := (s.jobs.filter (fun j => j.id != 0 || j.pid != pid)).partition (fun j => j.sub && j.aged && !j.foreign && (j.status matches .done _))
  { s with
    x.place.subExits := ended.foldl (fun out j => match j.status with | .done code => (j.pid, code) :: out | _ => out) s.x.place.subExits
    jobs := kept ++ [{ id := 0, pid := pid, cmd := "", status := .running, members := [(pid, none)], sub := true, drains := drains }]
    lastBgPid := some pid }

def updateJobStatusList (id : Nat) (st : JobStatus) : List JobEntry → List JobEntry
  | [] => []
  | j :: rest =>
    if j.id == id then { j with status := st } :: rest
    else j :: updateJobStatusList id st rest

def updateJobStatus (s : ReplState) (id : Nat) (st : JobStatus) : ReplState :=
  { s with jobs := updateJobStatusList id st s.jobs }

def removeJob (s : ReplState) (id : Nat) : ReplState :=
  { s with jobs := s.jobs.filter (fun j => j.id != id) }

def JobStatus.isDone : JobStatus → Bool
  | .done _ => true
  | _ => false

def visibleJobs (s : ReplState) : List JobEntry :=
  s.jobs.filter (·.id != 0)

def currentJob (jobs : List JobEntry) : Option JobEntry :=
  (jobs.reverse.find? (!·.aged)).or jobs.reverse.head?

def detachJobs (s : ReplState) (hide : Bool) : ReplState :=
  { s with jobs := s.jobs.map (fun j => { j with foreign := true, id := if hide then 0 else j.id }), x.place.subExits := [] }

def parseJobSpec (s : ReplState) (spec : String) : Option JobEntry :=
  let own := s.jobs.filter (!·.foreign)
  if spec.startsWith "%" then
    let rest := String.ofList (spec.toList.drop 1)
    if rest.isEmpty || rest == "%" || rest == "+" then
      currentJob (own.filter (·.id != 0))
    else
      match rest.toNat? with
      | some jid => own.find? (fun j => j.id != 0 && j.id == jid)
      | none => none
  else
    match spec.toNat? with
    | some pid => (own.reverse.find? (·.pid == pid)).or ((s.x.place.subExits.lookup pid).map fun code =>
        { id := 0, pid := pid, cmd := "", status := .done code, members := [(pid, some 0)], sub := true, aged := true })
    | none => none

def setLastExit (s : ReplState) (c : Int) : ReplState :=
  { s with lastExit := c }

def setThemeDark (s : ReplState) (d : Bool) : ReplState :=
  { s with themeDark := d }

def maxHistoryEntries : Nat := 512

def HistoryBuf.push (h : HistoryBuf) (cmd : String) : HistoryBuf :=
  if h.curLen < maxHistoryEntries then
    { h with cur := cmd :: h.cur, curLen := h.curLen + 1 }
  else
    { cur := [cmd], prev := h.cur, curLen := 1 }

def HistoryBuf.recentRev (h : HistoryBuf) : List String :=
  if h.prev.isEmpty then h.cur
  else h.cur ++ h.prev.take (maxHistoryEntries - h.curLen)

def HistoryBuf.entries (h : HistoryBuf) : List String :=
  h.recentRev.reverse

def HistoryBuf.ofChronological (xs : List String) : HistoryBuf :=
  { cur := xs.reverse, prev := [], curLen := xs.length }

def pushHistory (s : ReplState) (cmd : String) : ReplState :=
  { s with history := s.history.push cmd }

def historyEntries (s : ReplState) : List String :=
  s.history.entries

def setHistoryEntries (s : ReplState) (chronological : List String) : ReplState :=
  { s with history := HistoryBuf.ofChronological chronological }

abbrev SparseArray := List (Nat × String)

def lookupArrAssoc (k : String) : List (String × SparseArray) → Option SparseArray
  | [] => none
  | (k', v') :: rest => if k == k' then some v' else lookupArrAssoc k rest

def setArrAssoc (k : String) (v : SparseArray) : List (String × SparseArray) → List (String × SparseArray)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest
    else (k', v') :: setArrAssoc k v rest

def unsetArrAssoc (k : String) : List (String × SparseArray) → List (String × SparseArray)
  | [] => []
  | (k', v') :: rest =>
    if k == k' then unsetArrAssoc k rest
    else (k', v') :: unsetArrAssoc k rest

def insertSparseElem (idx : Nat) (val : String) : SparseArray → SparseArray
  | [] => [(idx, val)]
  | (i, v) :: rest =>
    if idx == i then (idx, val) :: rest
    else if idx < i then (idx, val) :: (i, v) :: rest
    else (i, v) :: insertSparseElem idx val rest

def removeSparseElem (idx : Nat) : SparseArray → SparseArray
  | [] => []
  | (i, v) :: rest =>
    if idx == i then rest
    else (i, v) :: removeSparseElem idx rest

def lookupSparseElem (idx : Nat) : SparseArray → Option String
  | [] => none
  | (i, v) :: rest => if idx == i then some v else lookupSparseElem idx rest

def sparseMaxIdx : SparseArray → Option Nat
  | [] => none
  | [(i, _)] => some i
  | _ :: rest => sparseMaxIdx rest

def sparseResolveIdx (arr : SparseArray) (idx : Int) : Option Nat :=
  if idx >= 0 then some idx.toNat
  else
    match sparseMaxIdx arr with
    | none => none
    | some mx =>
      let res : Int := Int.ofNat mx + 1 + idx
      if res >= 0 then some res.toNat else none

def sparseFromList (xs : List String) : SparseArray :=
  (List.range xs.length).zip xs

def sparseValues (arr : SparseArray) : List String :=
  arr.map (·.2)

def sparseKeys (arr : SparseArray) : List String :=
  arr.map (fun (i, _) => toString i)

def shiftCase (up : Bool) (c : Char) : Char :=
  let n := c.toNat
  if n < 0x80 then (if up then c.toUpper else c.toLower)
  else if up then
    if (0xE0 ≤ n && n ≤ 0xFE && n != 0xF7) || (0x3B1 ≤ n && n ≤ 0x3C9 && n != 0x3C2) || (0x430 ≤ n && n ≤ 0x44F) then Char.ofNat (n - 32)
    else if n == 0x3C2 then Char.ofNat 0x3A3
    else if n == 0xFF then Char.ofNat 0x178
    else if paired n && n % 2 == (if odd n then 0 else 1) then Char.ofNat (n - 1)
    else if 0x450 ≤ n && n ≤ 0x45F then Char.ofNat (n - 80)
    else c
  else if (0xC0 ≤ n && n ≤ 0xDE && n != 0xD7) || (0x391 ≤ n && n ≤ 0x3A9 && n != 0x3A2) || (0x410 ≤ n && n ≤ 0x42F) then Char.ofNat (n + 32)
  else if 0x400 ≤ n && n ≤ 0x40F then Char.ofNat (n + 80)
  else if n == 0x178 then Char.ofNat 0xFF
  else if paired n && n % 2 == (if odd n then 1 else 0) then Char.ofNat (n + 1)
  else c
where
  odd (n : Nat) : Bool := (0x139 ≤ n && n ≤ 0x148) || 0x179 ≤ n
  paired (n : Nat) : Bool := 0x100 ≤ n && n ≤ 0x17E && n != 0x130 && n != 0x131 && n != 0x138 && n != 0x149 && n != 0x178

def shaped (s : ReplState) (k v : String) : String :=
  match s.x.caseVars with
  | [] => v
  | cs =>
    match cs.find? (·.1 == refName s k) with
    | some (_, up) => v.map (shiftCase up)
    | none => v

def getArray (s : ReplState) (name0 : String) : Option SparseArray :=
  let name := refName s name0
  match lookupArrAssoc name s.arrays with
  | some a => some a
  | none =>
    if name == "PIPESTATUS" then some (sparseFromList (s.x.pipeStatus.map toString))
    else if name == "FUNCNAME" && s.x.callNames.any (· != "source") then
      some (sparseFromList (s.x.callNames ++ (if s.x.inputFlag.isEmpty then ["main"] else [])))
    else if name == "BASH_SOURCE" || name == "BASH_LINENO" then
      let main := s.x.inputFlag.isEmpty
      let known := fun (file : String) => if !file.isEmpty then file else s.x.place.arg0
      let frames := if s.x.place.on then s.x.place.calls else s.x.callNames.map (fun _ => (0, ""))
      if frames.isEmpty && !main then none
      else some (sparseFromList (if name == "BASH_SOURCE" then frames.map (known ·.2) ++ (if main then [s.x.place.arg0] else [])
        else frames.map (toString ·.1) ++ (if main then ["0"] else [])))
    else if name == "BASH_VERSINFO" then some (sparseFromList ["5", "3", "20", "1", "release", "x86_64-pc-linux-gnu"])
    else none

def setArraySparse (s : ReplState) (name0 : String) (arr : SparseArray) : ReplState :=
  let name := refName s name0
  { s with
    arrays := setArrAssoc name arr s.arrays
    vars := unsetAssoc name s.vars
    env := unsetAssoc name s.env }

def setArrayList (s : ReplState) (name : String) (xs : List String) : ReplState :=
  setArraySparse s name (sparseFromList (if s.x.caseVars.isEmpty then xs else xs.map (shaped s name)))

def getAssocArr (s : ReplState) (name : String) : Option AssocArr :=
  match s.x.assocs with
  | [] => none
  | xs => (xs.find? (·.1 == refName s name)).map (·.2)

def isAssocName (s : ReplState) (name : String) : Bool :=
  (getAssocArr s name).isSome

def setAssocArr (s : ReplState) (name0 : String) (m : AssocArr) : ReplState :=
  let name := refName s name0
  { s with x.assocs := (name, m) :: s.x.assocs.filter (·.1 != name),
           vars := unsetAssoc name s.vars, env := unsetAssoc name s.env,
           arrays := unsetArrAssoc name s.arrays }

def unsetAssocArr (s : ReplState) (name : String) : ReplState :=
  match s.x.assocs with
  | [] => s
  | xs => { s with x.assocs := xs.filter (·.1 != refName s name) }

def arrayVals (s : ReplState) (name : String) : List String :=
  match getAssocArr s name with
  | some m => m.map (·.2.2)
  | none =>
    match getArray s name with
    | some arr => sparseValues arr
    | none => match getShellVar s name with | some v => [v] | none => []

def arrayKeyList (s : ReplState) (name : String) : List String :=
  if name.endsWith "*" then
    let names := s.vars.map (·.1) ++ s.env.map (·.1) ++ s.arrays.map (·.1) ++ s.x.assocs.map (·.1)
    (names.filter (fun n => n.startsWith (name.dropEnd 1).toString && n.toList.all (fun c => c.isAlphanum || c == '_'))).eraseDups.mergeSort (· ≤ ·)
  else
  match getAssocArr s name with
  | some m => m.map (·.2.1)
  | none =>
    match getArray s name with
    | some arr => sparseKeys arr
    | none => if (getShellVar s name).isSome then ["0"] else []

def assignAssocElem (s : ReplState) (name k v : String) : ReplState :=
  setAssocArr s name (assocSet 1024 k v ((getAssocArr s name).getD []))

def arrayBase (s : ReplState) (name : String) : SparseArray :=
  match getArray s name with
  | some arr => arr
  | none => ((getShellVar s name).map (fun v => [(0, v)])).getD []

def appendArrayList (s : ReplState) (name : String) (xs : List String) : ReplState :=
  let cur := arrayBase s name
  let start := match sparseMaxIdx cur with | none => 0 | some mx => mx + 1
  let added := (List.range xs.length).zip xs |>.map (fun (i, v) => (start + i, v))
  setArraySparse s name (cur ++ added)

def setArrayElem (s : ReplState) (name : String) (idx : Int) (val : String) : Option ReplState :=
  let cur := arrayBase s name
  match sparseResolveIdx cur idx with
  | none => none
  | some n => some (setArraySparse s name (insertSparseElem n val cur))

def unsetArray (s : ReplState) (name : String) : ReplState :=
  { s with arrays := unsetArrAssoc (refName s name) s.arrays }

def unsetArrayElem (s : ReplState) (name0 : String) (idx : Int) : ReplState :=
  let name := refName s name0
  match getArray s name with
  | none => s
  | some cur =>
    match sparseResolveIdx cur idx with
    | none => s
    | some n => { s with arrays := setArrAssoc name (removeSparseElem n cur) s.arrays }

def getArrayElem (s : ReplState) (name : String) (idx : Int) : Option String :=
  match getArray s name with
  | some arr =>
    match sparseResolveIdx arr idx with
    | some n => lookupSparseElem n arr
    | none => none
  | none =>
    if idx == 0 then getShellVar s name else none

def getArrayLen (s : ReplState) (name : String) : Nat :=
  match getArray s name with
  | some arr => arr.length
  | none =>
    match getAssocArr s name with
    | some m => m.length
    | none => if (getShellVar s name).isSome then 1 else 0

def dropAttrs (s : ReplState) (names : List String) : ReplState :=
  if s.intVars.isEmpty && s.x.caseVars.isEmpty then s
  else { s with intVars := s.intVars.filter (!names.contains ·), x.caseVars := s.x.caseVars.filter (!names.contains ·.1) }

def restoreAttrs (outer s : ReplState) (names : List String) : ReplState :=
  if outer.intVars.isEmpty && outer.x.caseVars.isEmpty && s.intVars.isEmpty && s.x.caseVars.isEmpty then s
  else
    let bare := dropAttrs s names
    { bare with
      intVars := outer.intVars.filter names.contains ++ bare.intVars
      x.caseVars := outer.x.caseVars.filter (names.contains ·.1) ++ bare.x.caseVars }

def isIntVar (s : ReplState) (k : String) : Bool :=
  s.intVars.contains k

def markIntVar (s : ReplState) (k : String) : ReplState :=
  if s.intVars.contains k then s else { s with intVars := k :: s.intVars }

def setShopt (s : ReplState) (name : String) (on : Bool) : Option ReplState :=
  match name with
  | "nullglob" => some { s with nullglob := on }
  | "dotglob" => some { s with dotglob := on }
  | "pipefail" => setOptName s "pipefail" on
  | "extglob" => some { s with x.extglob := on }
  | "globstar" => some { s with x.globstar := on }
  | "nocasematch" => some { s with x.nocasematch := on }
  | "nocaseglob" => some { s with x.nocaseglob := on }
  | "failglob" => some { s with x.failglob := on }
  | "inherit_errexit" => some { s with x.inheritErrexit := on }
  | _ => none

def getShopt (s : ReplState) (name : String) : Option Bool :=
  match name with
  | "nullglob" => some s.nullglob
  | "dotglob" => some s.dotglob
  | "pipefail" => some s.pipefail
  | "extglob" => some s.x.extglob
  | "globstar" => some s.x.globstar
  | "nocasematch" => some s.x.nocasematch
  | "nocaseglob" => some s.x.nocaseglob
  | "failglob" => some s.x.failglob
  | "inherit_errexit" => some s.x.inheritErrexit
  | _ => none

def allShopts (s : ReplState) : List (String × Bool) :=
  [("dotglob", s.dotglob), ("extglob", s.x.extglob), ("failglob", s.x.failglob), ("globstar", s.x.globstar),
   ("inherit_errexit", s.x.inheritErrexit), ("nocaseglob", s.x.nocaseglob), ("nocasematch", s.x.nocasematch), ("nullglob", s.nullglob), ("pipefail", s.pipefail)]

theorem lookupSparseElem_insertSparseElem_self (idx : Nat) (val : String) (arr : SparseArray) :
    lookupSparseElem idx (insertSparseElem idx val arr) = some val := by
  induction arr with
  | nil => simp [insertSparseElem, lookupSparseElem]
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    unfold insertSparseElem
    by_cases h1 : (idx == i) = true
    · simp [h1, lookupSparseElem]
    · by_cases h2 : idx < i
      · simp [h1, h2, lookupSparseElem]
      · simp [h1, h2, lookupSparseElem, ih]

theorem sparseFromList_length (xs : List String) :
    (sparseFromList xs).length = xs.length := by
  simp [sparseFromList, List.length_zip, List.length_range]

theorem lookupArrAssoc_setArrAssoc_self (k : String) (v : SparseArray) (xs : List (String × SparseArray)) :
    lookupArrAssoc k (setArrAssoc k v xs) = some v := by
  induction xs with
  | nil => simp [setArrAssoc, lookupArrAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    unfold setArrAssoc
    by_cases hk : (k == k') = true
    · simp [hk, lookupArrAssoc]
    · simp [hk, lookupArrAssoc, ih]

theorem getArrayLen_setArrayList (s : ReplState) (name : String) (xs : List String) :
    getArrayLen (setArrayList s name xs) name = xs.length := by
  have hr : refName (setArrayList s name xs) name = refName s name := rfl
  unfold getArrayLen getArray
  rw [hr]
  simp only [setArrayList, setArraySparse, lookupArrAssoc_setArrAssoc_self, sparseFromList_length]
  split <;> simp

theorem assocGet_map_upd (k v : String) (m : AssocArr) (h : m.any (·.2.1 == k) = true) :
    assocGet k (m.map (fun e => if e.2.1 == k then (e.1, k, v) else e)) = some v := by
  induction m with
  | nil => simp at h
  | cons e rest ih =>
    by_cases he : e.2.1 = k
    · simp [assocGet, he]
    · have hr : rest.any (·.2.1 == k) = true := by simpa [he] using h
      have := ih hr
      simp [assocGet] at this
      simp [assocGet, he, this]

theorem assocGet_append_fresh (k v : String) (b : Nat) (pre post : AssocArr)
    (h : ∀ x ∈ pre, x.2.1 ≠ k) : assocGet k (pre ++ (b, k, v) :: post) = some v := by
  induction pre with
  | nil => simp [assocGet]
  | cons e rest ih =>
    have he : e.2.1 ≠ k := h e (by simp)
    have hr : ∀ x ∈ rest, x.2.1 ≠ k := fun x hx => h x (by simp [hx])
    have := ih hr
    simp [assocGet] at this
    simp [assocGet, he, this]

theorem mem_takeWhile_mem {α : Type} (p : α → Bool) (l : List α) (x : α) (h : x ∈ l.takeWhile p) : x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases hp : p a = true
    · simp [List.takeWhile, hp] at h
      rcases h with h | h
      · simp [h]
      · simp [ih h]
    · simp [List.takeWhile, hp] at h

theorem assocGet_assocSet_self (nb : Nat) (k v : String) (m : AssocArr) :
    assocGet k (assocSet nb k v m) = some v := by
  unfold assocSet
  split
  · rename_i h
    exact assocGet_map_upd k v m h
  · rename_i h
    apply assocGet_append_fresh
    intro x hx hxk
    have hm := mem_takeWhile_mem _ m x hx
    exact h (List.any_eq_true.mpr ⟨x, hm, by simp [hxk]⟩)

theorem refName_nil (s : ReplState) (k : String) (h : s.x.namerefs = []) : refName s k = k := by
  simp [refName, h]

theorem sparseResolveIdx_neg_one :
    sparseResolveIdx [(0, "a"), (1, "b"), (5, "c")] (-1) = some 5 := by decide

def resetState (s : ReplState) : ReplState :=
  { s with
    cwd := s.initCwd
    env := s.initEnv
    vars := []
    history := {}
    lastExit := 0
    funcs := []
    posArgs := []
    errexit := false
    nounset := false
    pipefail := false
    xtrace := false
    noglob := false
    traps := []
    readonlyVars := []
    umask := s.x.startUmask
    fds := []
    jobs := []
    nextJobId := 1
    lastBgPid := none
    getoptsPos := 0
    getoptsIdx := 1
    locals := []
    arrays := []
    localArrays := []
    intVars := []
    nullglob := false
    dotglob := false
    x := { s.x with assocs := [], localAssocs := [], namerefs := [], extglob := false, globstar := false, caseVars := [],
                    functrace := false, errtrace := false, noclobber := false, pipeStatus := [0], place.subExits := [], place.plain := [] } }

def transition {α : Type} (s : ReplState) (f : ReplState → Except String (ReplState × α)) :
    ReplState × Except String α :=
  match f s with
  | .ok (s', a) => (s', .ok a)
  | .error e => (s, .error e)

theorem lookupAssoc_setAssoc_self (k v : String) (xs : List (String × String)) :
    lookupAssoc k (setAssoc k v xs) = some v := by
  induction xs with
  | nil => simp [setAssoc, lookupAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    unfold setAssoc
    by_cases h : (k == k') = true
    · simp [h, lookupAssoc]
    · simp [h, lookupAssoc, ih]

theorem setEnvVar_lookup (s : ReplState) (k v : String) :
    getEnvVar (setEnvVar s k v) k = some v := by
  exact lookupAssoc_setAssoc_self k v s.env

theorem setLastExit_get (s : ReplState) (c : Int) :
    (setLastExit s c).lastExit = c := by
  rfl

theorem lookupAssoc_unsetAssoc_self (k : String) (xs : List (String × String)) :
    lookupAssoc k (unsetAssoc k xs) = none := by
  induction xs with
  | nil => simp [unsetAssoc, lookupAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    unfold unsetAssoc
    by_cases h : (k == k') = true
    · simp [h, ih]
    · simp [h, lookupAssoc, ih]

theorem reset_restores_clean (s : ReplState) :
    (resetState s).cwd = s.initCwd ∧
    (resetState s).env = s.initEnv ∧
    (resetState s).vars = [] ∧
    historyEntries (resetState s) = [] := by
  simp [resetState, historyEntries, HistoryBuf.entries, HistoryBuf.recentRev]

def historyInv (s : ReplState) : Prop :=
  s.history.curLen = s.history.cur.length ∧
  s.history.curLen ≤ maxHistoryEntries ∧
  s.history.prev.length ≤ maxHistoryEntries

theorem pushHistory_preserves_inv (s : ReplState) (cmd : String)
    (h : historyInv s) :
    historyInv (pushHistory s cmd) := by
  rcases h with ⟨hlen, hle, hprev⟩
  unfold pushHistory HistoryBuf.push historyInv
  split
  · rename_i hlt
    dsimp only
    refine ⟨?_, ?_, hprev⟩
    · simp [hlen]
    · omega
  · dsimp only
    refine ⟨rfl, ?_, ?_⟩
    · decide
    · rw [← hlen]; exact hle

theorem historyEntries_length_le (s : ReplState) (h : historyInv s) :
    (historyEntries s).length ≤ maxHistoryEntries := by
  rcases h with ⟨hlen, hle, _⟩
  unfold historyEntries HistoryBuf.entries HistoryBuf.recentRev
  simp only [List.length_reverse]
  split
  · omega
  · simp only [List.length_append, List.length_take]
    omega

theorem pushHistory_entries_length_le (s : ReplState) (cmd : String) (h : historyInv s) :
    (historyEntries (pushHistory s cmd)).length ≤ maxHistoryEntries :=
  historyEntries_length_le (pushHistory s cmd) (pushHistory_preserves_inv s cmd h)

theorem pushHistory_chronological_lt (s : ReplState) (cmd : String)
    (hprev : s.history.prev = []) (hlt : s.history.curLen < maxHistoryEntries) :
    historyEntries (pushHistory s cmd) = historyEntries s ++ [cmd] := by
  simp [pushHistory, HistoryBuf.push, hlt, historyEntries, HistoryBuf.entries, HistoryBuf.recentRev, hprev]

theorem historyEntries_setHistoryEntries (s : ReplState) (xs : List String) :
    historyEntries (setHistoryEntries s xs) = xs := by
  simp [historyEntries, HistoryBuf.entries, HistoryBuf.recentRev, setHistoryEntries, HistoryBuf.ofChronological]

theorem reset_clears_historyEntries (s : ReplState) :
    historyEntries (resetState s) = [] := by
  simp [historyEntries, HistoryBuf.entries, HistoryBuf.recentRev, resetState]

theorem reset_preserves_sandbox (s : ReplState) :
    (resetState s).sandboxRoot = s.sandboxRoot := by
  rfl

theorem reset_preserves_pid_ppid (s : ReplState) :
    (resetState s).pid = s.pid ∧ (resetState s).ppid = s.ppid := by
  simp [resetState]

theorem lookupNatAssoc_setNatAssoc_self (k : Nat) (v : String) (xs : List (Nat × String)) :
    lookupNatAssoc k (setNatAssoc k v xs) = some v := by
  induction xs with
  | nil => simp [setNatAssoc, lookupNatAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    unfold setNatAssoc
    by_cases h : (k == k') = true
    · simp [h, lookupNatAssoc]
    · simp [h, lookupNatAssoc, ih]

theorem lookupNatAssoc_unsetNatAssoc_self (k : Nat) (xs : List (Nat × String)) :
    lookupNatAssoc k (unsetNatAssoc k xs) = none := by
  induction xs with
  | nil => simp [unsetNatAssoc, lookupNatAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    unfold unsetNatAssoc
    by_cases h : (k == k') = true
    · simp [h, ih]
    · simp [h, lookupNatAssoc, ih]

theorem setFdPath_lookup (s : ReplState) (fd : Nat) (p : String) :
    lookupFdPath (setFdPath s fd p) fd = some p := by
  exact lookupNatAssoc_setNatAssoc_self fd p s.fds

theorem closeFdPath_lookup (s : ReplState) (fd : Nat) :
    lookupFdPath (closeFdPath s fd) fd = none := by
  exact lookupNatAssoc_unsetNatAssoc_self fd s.fds

theorem markReadonly_isReadonly (s : ReplState) (k : String) :
    isReadonly (markReadonly s k) k = true := by
  unfold markReadonly isReadonly
  by_cases h : k ∈ s.readonlyVars
  · simp [h]
  · simp [h]

theorem assignShellVarChecked_blocks_readonly (s : ReplState) (k v : String)
    (h : isReadonly s k = true) :
    assignShellVarChecked s k v = .error (k ++ ": readonly variable") := by
  simp [assignShellVarChecked, h]

theorem unsetVarChecked_blocks_readonly (s : ReplState) (k : String)
    (h : isReadonly s k = true) :
    unsetVarChecked s k = .error (k ++ ": readonly variable") := by
  simp [unsetVarChecked, h]

theorem setTrap_getTrap (s : ReplState) (sig cmd : String) :
    getTrap (setTrap s sig cmd) sig = some cmd := by
  exact lookupAssoc_setAssoc_self (normTrapSig sig) cmd s.traps

theorem clearTrap_getTrap (s : ReplState) (sig : String) :
    getTrap (clearTrap s sig) sig = none := by
  exact lookupAssoc_unsetAssoc_self (normTrapSig sig) s.traps

theorem setOptChar_errexit (s : ReplState) (on : Bool) :
    setOptChar s 'e' on = some { s with errexit := on } := rfl

theorem setOptChar_nounset (s : ReplState) (on : Bool) :
    setOptChar s 'u' on = some { s with nounset := on } := rfl

theorem setOptChar_noglob (s : ReplState) (on : Bool) :
    setOptChar s 'f' on = some { s with noglob := on } := rfl

theorem setOptChar_xtrace (s : ReplState) (on : Bool) :
    setOptChar s 'x' on = some { s with xtrace := on } := rfl

theorem setOptName_pipefail (s : ReplState) (on : Bool) :
    setOptName s "pipefail" on = some { s with pipefail := on } := rfl

theorem applyOptChars_eu (s : ReplState) :
    applyOptChars s true ['e', 'u'] = some { s with errexit := true, nounset := true } := rfl

theorem parseOctalMask_027 : parseOctalMask "027" = some 23 := by decide

theorem formatUmask_027 : formatUmask 23 = "0027" := by decide

theorem formatUmask_022 : formatUmask 18 = "0022" := by decide

theorem find_updateJobStatusList_self (id : Nat) (st : JobStatus) :
    ∀ (xs : List JobEntry),
      (xs.find? (fun j => j.id == id)).isSome →
      ((updateJobStatusList id st xs).find? (fun j => j.id == id)).map (·.status) = some st
  | [], h => by simp at h
  | j :: rest, h => by
    unfold updateJobStatusList
    by_cases heq : (j.id == id) = true
    · simp [heq]
    · have hrest : (rest.find? (fun x => x.id == id)).isSome := by
        rw [List.find?_cons] at h
        rw [List.find?_isSome]
        simp [heq] at h
        simpa using h
      simp [heq, find_updateJobStatusList_self id st rest hrest]

theorem lookupJob_addJob_self (s : ReplState) (pid : Nat) (cmd : String) (st : JobStatus)
    (members : List (Nat × Option Nat)) (pipefail group : Bool)
    (hfresh : ∀ j ∈ s.jobs, j.id ≠ s.nextJobId) :
    let (s', jid) := addJob s pid cmd st members pipefail group
    (lookupJob s' jid).map (·.pid) = some pid := by
  simp only [addJob, lookupJob, List.find?_append]
  have hnone : s.jobs.find? (fun j => j.id == s.nextJobId) = none := by
    rw [List.find?_eq_none]
    intro j hj
    simp [hfresh j hj]
  rw [hnone]
  simp [List.find?]

def afterLastCloseParen (cs : List Char) : Option (List Char) :=
  let rev := cs.reverse
  let tailRev := rev.takeWhile (· != ')')
  match rev.dropWhile (· != ')') with
  | ')' :: _ => some tailRev.reverse
  | _ => none

def parseNatChars (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | _ =>
    cs.foldl (fun acc c =>
      match acc with
      | some n =>
        if c.isDigit then some (n * 10 + (c.toNat - '0'.toNat))
        else none
      | none => none) (some 0)

def splitProcStatCharFields (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | c :: rest =>
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
        if cur.isEmpty then go [] rest
        else cur.reverse :: go [] rest
      else
        go (c :: cur) rest
  go [] cs

def parseProcStatChars (cs : List Char) : Option (Nat × Nat) :=
  let pidChars := cs.takeWhile Char.isDigit
  let afterPid := cs.dropWhile Char.isDigit
  match afterPid with
  | ' ' :: '(' :: _ =>
    match parseNatChars pidChars, afterLastCloseParen cs with
    | some pid, some tail =>
      match splitProcStatCharFields tail with
      | _ :: ppidChars :: _ =>
        match parseNatChars ppidChars with
        | some ppid => some (pid, ppid)
        | none => none
      | _ => none
    | _, _ => none
  | _ => none

def parseProcStatPidPpid (stat : String) : Option (Nat × Nat) :=
  parseProcStatChars stat.toList

theorem parseProcStatChars_empty :
    parseProcStatChars [] = none := by
  rfl

theorem parseProcStatChars_no_paren :
    parseProcStatChars ['1', '2', '3', ' ', '(', 'a', ' ', 'S', ' ', '9'] = none := by
  decide

theorem parseProcStatChars_parens_spaces :
    parseProcStatChars ['1', '2', '3', '4', ' ', '(', 'a', ' ', '(', 'b', ')', ' ', 'c', ')', ' ', 'S', ' ', '5', '6', '7', ' ', '1', '2', '3', '4', '\n'] = some (1234, 567) := by
  decide

theorem error_preserves_state {α : Type} (s : ReplState)
    (f : ReplState → Except String (ReplState × α)) (e : String)
    (h : f s = .error e) :
    (transition s f).1 = s := by
  simp [transition, h]

theorem error_preserves_cwd_vars_env {α : Type} (s : ReplState)
    (f : ReplState → Except String (ReplState × α)) (e : String)
    (h : f s = .error e) :
    (transition s f).1.cwd = s.cwd ∧
    (transition s f).1.vars = s.vars ∧
    (transition s f).1.env = s.env := by
  have hs := error_preserves_state s f e h
  simp [hs]

end Leash.State

import Leash.Sys

namespace Leash.Proven

open Leash.Sys

abbrev Env := List (String × String)
abbrev Bytes := List UInt8

namespace Head

structure Job where
  count : Nat := 10
  chars : Bool := false
  headers : Option Bool := none
  files : List (Option Bytes) := []
  deriving DecidableEq

def dash : UInt8 := 45

def number (s : Bytes) : Option Nat :=
  if s ≠ [] ∧ ∀ c ∈ s, 48 ≤ c ∧ c ≤ 57 then some (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none

def operand (s : Bytes) : Option Bytes := if s = [dash] then none else some s

inductive Next where
  | word (job : Job)
  | value (chars : Bool) (job : Job)

def letters : Bytes → Job → Option Next
  | [], job => some (.word job)
  | c :: more, job =>
    if c = 113 then letters more { job with headers := some false }
    else if c = 118 then letters more { job with headers := some true }
    else if c = 110 ∨ c = 99 then
      if more = [] then some (.value (c = 99) job)
      else (number more).map fun n => .word { job with count := n, chars := c = 99 }
    else none

def scan : Next → List Bytes → Except Bytes Job
  | .word job, [] => .ok job
  | .value chars _, [] => .error [dash, if chars then 99 else 110]
  | .value chars job, word :: rest => match number word with
    | some n => scan (.word { job with count := n, chars }) rest
    | none => .error word
  | .word job, word :: rest =>
    if word = [dash, dash] then .ok { job with files := job.files ++ rest.map operand }
    else if word.head? = some dash ∧ word ≠ [dash] then match letters word.tail job with
      | some next => scan next rest
      | none => .error word
    else scan (.word { job with files := job.files ++ [operand word] }) rest

def parse (args : List Bytes) : Except Bytes Job := do
  let old := match args with
    | (c :: digits) :: rest => if c = dash then (number digits).map fun n => ({ count := n : Job }, rest) else none
    | _ => none
  let (job, rest) := old.getD ({}, args)
  let job ← scan (.word job) rest
  return if job.files = [] then { job with files := [none] } else job

def ownDescriptor (name : String) : Bool :=
  (name.splitOn "/").any ["stdin", "stdout", "stderr", "fd", "self", "thread-self"].contains

structure Taken (env : Env) (args : List String) : Prop where
  read : ∃ job, parse (args.map (·.toUTF8.toList)) = .ok job ∧ job.files.count none ≤ 1
  ascii : ∀ a ∈ args, ∀ c ∈ a.toUTF8.toList, c < 127
  plain : ∀ a ∈ args, ownDescriptor a = false
  order : env.lookup "POSIXLY_CORRECT" = none

def takes (env : Env) (args : List String) : { yes : Bool // yes = true → Taken env args } :=
  if h : (∀ a ∈ args, ∀ c ∈ a.toUTF8.toList, c < 127) ∧ (∀ a ∈ args, ownDescriptor a = false) ∧ env.lookup "POSIXLY_CORRECT" = none then
    match read : parse (args.map (·.toUTF8.toList)) with
    | .ok job => ⟨job.files.count none ≤ 1, fun once => ⟨⟨job, read, of_decide_eq_true once⟩, h.1, h.2.1, h.2.2⟩⟩
    | .error _ => ⟨false, nofun⟩
  else ⟨false, nofun⟩

end Head

def rules : List (String × (Env → List String → Bool)) :=
  [("head", fun env args => (Head.takes env args).1)]

def Allowed (env : Env) (cmd : String) (args : List String) : Prop :=
  ∃ rule, rules.lookup cmd = some rule ∧ rule env args = true

def compiled (path : String) : IO Bool := do
  try return (← (← IO.FS.Handle.mk path .read).read 4).toList == [127, 69, 76, 70] catch _ => return false

structure Apart where
  private mk ::
  args : List String

def fileStat (page : USize) (fd : UInt32) : IO Bool := do
  if (← Posix.syscall6 5 fd.toUSize page 0 0 0 0) != 0 then return false
  (List.range' 128 16).anyM fun c => return (← Posix.memrchr (page + 25) c.toUInt32 1) != 0

def identity (page : USize) (fd : UInt32) : IO (Option (Array Nat)) := do
  if !(← fileStat page fd) then return none
  let mut bytes := Array.replicate 16 0
  let mut left := 16
  for c in [0:256] do
    if left == 0 then break
    let mut before := 16
    for _ in [0:16] do
      if before == 0 then break
      let found ← Posix.memrchr page c.toUInt32 before.toUSize
      if found == 0 then break
      before := (found - page).toNat
      bytes := bytes.set! before c
      left := left - 1
  return some bytes

def isFile (page : USize) (written : Array Nat) (fd : UInt32) : IO Bool := do
  if !(← fileStat page fd) then return false
  (List.range 16).allM fun i => return (← Posix.memrchr (page + i.toUSize) (written[i]!).toUInt32 1) != 0

def regular (path : String) : IO Bool := do
  try return (← System.FilePath.metadata path).type matches .file catch _ => return false

def apart (args : List String) (at_ : String → IO (Except String String) := fun a => pure (.ok a)) :
    IO { checked : Option Apart // ∀ a, checked = some a → a.args = args } := withPage fun page => do
  for out in [1, 2] do
    let some written ← identity page out | continue
    if ← isFile page written 0 then return ⟨none, nofun⟩
    for name in args do
      let .ok path ← at_ name | continue
      if ← regular path then
        try
          let fd ← openHigh path .read
          try if ← isFile page written fd then return ⟨none, nofun⟩
          finally closeFd fd
        catch _ => pure ()
  return ⟨some ⟨args⟩, fun _ same => Option.some.inj same ▸ rfl⟩

def program (env : Env) (cmd found : String) (args : List String) : IO { path : Option String // path ≠ none → Allowed env cmd args } := do
  match known : rules.lookup cmd, env.lookup "LEASH_PROVEN" with
  | some rule, some dir =>
    if ok : (dir.startsWith "/" ∧ args.all (·.utf8ByteSize ≤ 4096)) ∧ rule env args = true then
      let path := dir ++ "/" ++ cmd
      if (← compiled found) && (← compiled path) && (← apart args).val.isSome then return ⟨some path, fun _ => ⟨rule, known, ok.2⟩⟩
    return ⟨none, nofun⟩
  | _, _ => return ⟨none, nofun⟩

end Leash.Proven

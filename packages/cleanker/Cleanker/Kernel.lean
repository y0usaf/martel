import Cleanker.Batch
import Cleanker.Sys

namespace Cleanker.Kernel

open Cleanker.Save

@[extern "syscall"] opaque _root_.Posix.syscall6 (nr a b c d e f : USize) : BaseIO USize
@[extern "mmap"] opaque _root_.Posix.mmap (addr len : USize) (prot flags fd : UInt32) (off : UInt64) : BaseIO USize

def failed (r : USize) : Bool := r.toUInt64 > 0xFFFFFFFFFFFFF000

def errno (r : USize) : Nat := (0 - r).toNat

def plain (r : USize) : Except Nat Unit := if failed r then .error (errno r) else .ok ()

def extrasOf (r : USize) : Except Nat Bool := if failed r then (if errno r = 95 then .ok false else .error (errno r)) else .ok (r != 0)

theorem failed_iff (r : USize) : failed r = true ↔ 2 ^ 64 - 4095 ≤ r.toUInt64.toNat := by
  simp only [failed, gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  exact Iff.rfl

theorem errno_is_the_negative (r : USize) (h : r ≠ 0) : r.toNat + errno r = 2 ^ System.Platform.numBits := by
  have pos : 0 < r.toNat := Nat.pos_of_ne_zero fun e => h (USize.toNat_inj.1 (by simpa using e))
  have small := r.toNat_lt_two_pow_numBits
  simp only [errno, USize.toNat_sub, USize.toNat_zero, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem plain_iff (r : USize) : (plain r = .ok () ↔ failed r = false) ∧ ∀ e, plain r = .error e ↔ failed r = true ∧ errno r = e := by
  unfold plain
  cases failed r <;> simp

theorem extrasOf_iff (r : USize) : (extrasOf r = .ok false ↔ r = 0 ∧ failed r = false ∨ failed r = true ∧ errno r = 95) ∧
    ∀ e, extrasOf r = .error e ↔ failed r = true ∧ errno r = e ∧ e ≠ 95 := by
  unfold extrasOf
  cases failed r
  · simp
  · by_cases h : errno r = 95 <;> simp [h]

def littleEndian : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * littleEndian bs

def number (b : ByteArray) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! start).toNat + 256 * number b (start + 1) n

theorem number_is_little_endian (b : ByteArray) (n : Nat) : ∀ start, start + n ≤ b.size →
    number b start n = littleEndian ((b.data.toList.drop start).take n) := by
  induction n with
  | zero => intro start _; simp [number, littleEndian]
  | succ n ih =>
    intro start h
    have lt : start < b.data.toList.length := by simp; exact (by omega : start < b.size)
    rw [number, ih (start + 1) (by omega), List.drop_eq_getElem_cons lt, List.take_succ_cons, littleEndian]
    have lt' : start < b.data.size := by simpa using lt
    have : b.get! start = b.data.toList[start] := by
      simp only [ByteArray.get!, Array.getElem_toList]
      exact getElem!_pos b.data start lt'
    rw [this]

def kindOf (mode : Nat) : Kind :=
  if mode &&& 0o170000 = 0o100000 then .regular else if mode &&& 0o170000 = 0o120000 then .link else .other

theorem kindOf_iff (mode : Nat) : (kindOf mode = .regular ↔ mode &&& 0o170000 = 0o100000) ∧ (kindOf mode = .link ↔ mode &&& 0o170000 = 0o120000) := by
  unfold kindOf
  split
  · simp_all
  · split <;> simp_all

def statRights (b : ByteArray) : Rights := ⟨number b 28 4, number b 32 4, number b 24 4 % 4096⟩

def factsOf (stat : ByteArray) (extras : Bool) : Facts := ⟨kindOf (number stat 24 4), statRights stat, extras, number stat 16 8⟩

def field (stat : ByteArray) (start size : Nat) : Nat := littleEndian ((stat.data.toList.drop start).take size)

theorem statRights_fields (b : ByteArray) (h : 56 ≤ b.size) : statRights b = ⟨field b 28 4, field b 32 4, field b 24 4 % 4096⟩ := by
  simp only [statRights, field, number_is_little_endian b 4 _ (by omega : 28 + 4 ≤ b.size), number_is_little_endian b 4 _ (by omega : 32 + 4 ≤ b.size),
    number_is_little_endian b 4 _ (by omega : 24 + 4 ≤ b.size)]

theorem factsOf_fields (b : ByteArray) (extras : Bool) (h : 56 ≤ b.size) :
    factsOf b extras = ⟨kindOf (field b 24 4), ⟨field b 28 4, field b 32 4, field b 24 4 % 4096⟩, extras, field b 16 8⟩ := by
  simp only [factsOf, statRights_fields b h, field, number_is_little_endian b 4 _ (by omega : 24 + 4 ≤ b.size), number_is_little_endian b 8 _ (by omega : 16 + 8 ≤ b.size)]

def nameText (n : Name) : ByteArray := n.1.toUTF8.push 0

theorem encoded_not_zero (c : Char) (h : c.toNat ≠ 0) : 0 ∉ String.utf8EncodeChar c := by
  have h : c.val.toNat ≠ 0 := h
  have big : c.val.toNat < 0x110000 := by
    have := c.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at this
    omega
  have nz : ∀ n, n % 256 ≠ 0 → (0 : UInt8) ≠ UInt8.ofNat n := fun n p e => p (by simpa using (congrArg UInt8.toNat e).symm)
  unfold String.utf8EncodeChar
  simp only
  repeat' split
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' apply And.intro
    all_goals exact nz _ (by omega)

theorem nameText_ends_once (n : Name) : (nameText n).data.toList = n.1.toUTF8.data.toList ++ [0] ∧ 0 ∉ n.1.toUTF8.data.toList := by
  refine ⟨by simp [nameText, ByteArray.push], fun h => ?_⟩
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode, List.data_toByteArray, List.mem_flatMap] at h
  obtain ⟨c, hc, z⟩ := h
  exact encoded_not_zero c (n.2.2.2.2 c hc).2 z

def nameOf (s : String) : { o : Option Name // ∀ n, o = some n ↔ n.1 = s } :=
  if h : s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ ∀ c ∈ s.toList, c ≠ '/' ∧ c.toNat ≠ 0 then ⟨some ⟨s, h⟩, fun n => by simp [Subtype.ext_iff, eq_comm]⟩
  else ⟨none, fun n => ⟨fun g => (nomatch g), fun e => absurd (e ▸ n.2) h⟩⟩

def editOf (path : String) (old new : ByteArray) :
    { o : Option Edit // ∀ e, o = some e → e.folder = Sys.dirName path ∧ e.name.1 = Policy.baseName path ∧ e.old = old ∧ e.new = new } :=
  match nameOf (Policy.baseName path) with
  | ⟨some name, h⟩ => ⟨some ⟨Sys.dirName path, name, old, new⟩, fun e g => by cases g; exact ⟨rfl, (h name).1 rfl, rfl, rfl⟩⟩
  | ⟨none, _⟩ => ⟨none, fun _ g => nomatch g⟩

def hexDigit (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

def hex (b : ByteArray) : String := String.ofList (b.data.toList.flatMap fun x => [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

theorem hex_digits (b : ByteArray) : (hex b).toList.length = 2 * b.size ∧ ∀ c ∈ (hex b).toList, hexDigit c = true := by
  constructor
  · have twice : ∀ (f g : UInt8 → Char) (l : List UInt8), (l.flatMap fun x => [f x, g x]).length = 2 * l.length := fun f g l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
    rw [hex, String.toList_ofList, twice]
    rfl
  · intro c hc
    simp only [hex, String.toList_ofList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨x, _, hc⟩ := hc
    have all : ∀ n : Fin 16, hexDigit (Nat.digitChar n) = true := by decide
    have := x.toNat_lt
    rcases hc with rfl | rfl
    · exact all ⟨x.toNat / 16, by omega⟩
    · exact all ⟨x.toNat % 16, by omega⟩

structure Kit where
  page : USize
  sink : USize
  source : USize
  writer : IO.FS.Handle
  reader : IO.FS.Handle
  run : Name
  count : IO.Ref Nat
  last : IO.Ref (String × Home)
  recent : IO.Ref (Home × USize)
  folders : IO.Ref (List (Home × USize))
  watches : IO.Ref (List (Nat × USize))
  hand : IO.Ref (Option USize)
  broken : IO.Ref Bool
  list : IO.Ref (Option USize)
  left : IO.Ref Bool

def put (k : Kit) (text : ByteArray) : IO Unit := do
  if text.size > 65536 then throw (.userError "too long for one page")
  try
    k.writer.write text
    k.writer.flush
    fill text.size 0 64
  catch e =>
    k.broken.set true
    throw e
where
  fill (size got : Nat) : Nat → IO Unit
    | 0 => throw (.userError "the pipe broke")
    | fuel + 1 => if got ≥ size then pure () else do
      let n ← Posix.syscall6 0 k.source (k.page + USize.ofNat got) (USize.ofNat (size - got)) 0 0 0
      if failed n || n == 0 then throw (.userError "the pipe broke")
      fill size (got + n.toNat) fuel

def get (k : Kit) (start : USize) (size : Nat) : IO ByteArray := do
  try
    let n ← Posix.syscall6 1 k.sink (k.page + start) (USize.ofNat size) 0 0 0
    if n.toNat != size then throw (.userError "the pipe broke")
    drain .empty 64
  catch e =>
    k.broken.set true
    throw e
where
  drain (got : ByteArray) : Nat → IO ByteArray
    | 0 => throw (.userError "the pipe broke")
    | fuel + 1 => if got.size ≥ size then pure got else do
      let more ← k.reader.read (USize.ofNat (size - got.size))
      if more.isEmpty then throw (.userError "the pipe broke")
      drain (if got.isEmpty then more else got ++ more) fuel

def folderOf (k : Kit) (h : Home) : IO USize := do
  let near ← k.recent.get
  if near.1 = h then return near.2 else
    let all ← k.folders.get
    match all.find? (·.1 = h) with
    | some found => do
      k.recent.set found
      return found.2
    | none => throw (.userError "that folder is not open")

def onHand {α : Type} (k : Kit) (use : USize → IO (Except Nat α)) : IO (Except Nat α) := do
  match ← k.hand.get with
  | none => return .error 9
  | some fd => use fd

def onWatch (k : Kit) (drive : Nat) (use : USize → IO USize) : IO (Except Nat Unit) := do
  let all ← k.watches.get
  match all.find? (·.1 = drive) with
  | none => return .error 9
  | some found => return plain (← use found.2)

def Read {α : Type} (r : IO.Ref α) (v : α) : Prop := ∃ s m, (r.get : BaseIO α) s = .mk v m

theorem pure_ok {α : Type} (a : α) (s : Moment) : (pure a : IO α) s = .ok a s := rfl

theorem pure_base {α : Type} (a : α) (s : Moment) : (pure a : BaseIO α) s = .mk a s := rfl

theorem ok_bind {α β : Type} {x : IO α} {f : α → IO β} {s : Moment} {b : β} {e : Moment} (h : (x >>= f) s = .ok b e) :
    ∃ a m, x s = .ok a m ∧ f a m = .ok b e := by
  have g : x >>= f = EST.bind x f := rfl
  rw [g] at h
  simp only [EST.bind] at h
  split at h
  · next a m g => exact ⟨a, m, g, h⟩
  · cases h

theorem ok_lift {α : Type} {x : BaseIO α} {s : Moment} {a : α} {m : Moment} (h : (liftM x : IO α) s = .ok a m) : x s = .mk a m := by
  have g : (liftM x : IO α) = fun s => match x s with | .mk a m => EST.Out.ok a m := rfl
  rw [g] at h
  dsimp only at h
  cases h
  cases x s
  rfl

theorem ok_read {α : Type} {r : IO.Ref α} {s : Moment} {a : α} {m : Moment} (h : (r.get : IO α) s = .ok a m) : Read r a := ⟨s, m, ok_lift h⟩

theorem folderOf_hands_on_the_stored_number (k : Kit) (h : Home) (s : Moment) :
    ∀ fd e, folderOf k h s = .ok fd e ↔ folderOf k h s = .ok fd e ∧ (Read k.recent (h, fd) ∨ ∃ all, Read k.folders all ∧ (h, fd) ∈ all) := by
  have main : ∀ fd e, folderOf k h s = .ok fd e → Read k.recent (h, fd) ∨ ∃ all, Read k.folders all ∧ (h, fd) ∈ all := by
    intro fd e did
    obtain ⟨near, m, g, did⟩ := ok_bind did
    by_cases same : near.1 = h
    · rw [ite_eq_left same] at did; rw [pure_ok] at did
      cases did
      exact Or.inl (ok_read (by rw [← same]; exact g))
    · rw [ite_eq_right same] at did
      obtain ⟨all, n, l, did⟩ := ok_bind did
      cases hfind : all.find? (fun x => decide (x.1 = h)) with
      | none =>
        simp only [hfind] at did
        cases did
      | some found =>
        simp only [hfind] at did
        obtain ⟨_, _, _, did⟩ := ok_bind did
        rw [pure_ok] at did
        cases did
        have hit : found ∈ all := List.mem_of_find?_eq_some hfind
        have fst : found.1 = h := by simpa using List.find?_some hfind
        refine Or.inr ⟨all, ok_read l, ?_⟩
        rw [← fst]; exact hit
  intro fd e
  exact ⟨fun x => ⟨x, main fd e x⟩, fun y => y.1⟩
theorem onHand_uses_the_stored_number {α : Type} (k : Kit) (use : USize → IO (Except Nat α)) (s : Moment) :
    ∀ r e, onHand k use s = .ok r e ↔ onHand k use s = .ok r e ∧ ((Read k.hand none ∧ r = .error 9) ∨ ∃ fd m, Read k.hand (some fd) ∧ use fd m = .ok r e) := by
  have main : ∀ r e, onHand k use s = .ok r e → (Read k.hand none ∧ r = .error 9) ∨ ∃ fd m, Read k.hand (some fd) ∧ use fd m = .ok r e := by
    intro r e did
    obtain ⟨hand, m, g, did⟩ := ok_bind did
    cases hand with
    | none =>
      dsimp only at did
      rw [pure_ok] at did
      cases did
      exact Or.inl ⟨ok_read g, rfl⟩
    | some fd => exact Or.inr ⟨fd, m, ok_read g, did⟩
  intro r e
  exact ⟨fun x => ⟨x, main r e x⟩, fun y => y.1⟩
theorem onWatch_uses_the_stored_number (k : Kit) (drive : Nat) (use : USize → IO USize) (s : Moment) :
    ∀ r e, onWatch k drive use s = .ok r e ↔ onWatch k drive use s = .ok r e ∧ (r = .error 9 ∨ ∃ all fd m n, Read k.watches all ∧ (drive, fd) ∈ all ∧ use fd m = .ok n e ∧ r = plain n) := by
  have main : ∀ r e, onWatch k drive use s = .ok r e → (r = .error 9 ∨ ∃ all fd m n, Read k.watches all ∧ (drive, fd) ∈ all ∧ use fd m = .ok n e ∧ r = plain n) := by
    intro r e did
    obtain ⟨all, n, g, did⟩ := ok_bind did
    cases hfind : all.find? (fun x => decide (x.1 = drive)) with
    | none =>
      simp only [hfind] at did
      rw [pure_ok] at did
      cases did
      exact Or.inl rfl
    | some found =>
      simp only [hfind] at did
      obtain ⟨n', m', u, did⟩ := ok_bind did
      rw [pure_ok] at did
      cases did
      have hit : found ∈ all := List.mem_of_find?_eq_some hfind
      have fst : found.1 = drive := by simpa using List.find?_some hfind
      refine Or.inr ⟨all, found.2, n, n', ok_read g, ?_, u, rfl⟩
      rw [← fst]; exact hit
  intro r e
  exact ⟨fun x => ⟨x, main r e x⟩, fun y => y.1⟩
def extrasAt (k : Kit) (dir : USize) (n : Name) : IO (Except Nat Bool) := do
  let r ← Posix.syscall6 465 dir k.page 0x100 0 0 0
  if failed r && errno r = 38 then
    put k (s!"/proc/self/fd/{dir}/".toUTF8 ++ nameText n)
    return extrasOf (← Posix.syscall6 195 k.page 0 0 0 0 0)
  return extrasOf r

def peek (k : Kit) (p : Place) : IO (Except Nat Facts) := do
  let dir ← folderOf k p.home
  put k (nameText p.name)
  let r ← Posix.syscall6 262 dir k.page (k.page + 32768) 0x100 0 0
  if failed r then return .error (errno r)
  match ← extrasAt k dir p.name with
  | .error e => return .error e
  | .ok extras => return .ok (factsOf (← get k 32768 56) extras)

def readRest (k : Kit) (fd : USize) (got : ByteArray) : Nat → IO (Except Nat ByteArray)
  | 0 => return .error 27
  | fuel + 1 => do
    let n ← Posix.syscall6 0 fd k.page 65536 0 0 0
    if failed n then return .error (errno n)
    if n == 0 then return .ok got
    let more ← get k 0 n.toNat
    readRest k fd (if got.isEmpty then more else got ++ more) fuel

def lookAt (k : Kit) (fd : USize) : IO (Except Nat Seen) := do
  let r ← Posix.syscall6 5 fd k.page 0 0 0 0
  if failed r then return .error (errno r)
  match extrasOf (← Posix.syscall6 196 fd 0 0 0 0 0) with
  | .error e => return .error e
  | .ok extras =>
    let facts := factsOf (← get k 0 56) extras
    if facts.kind ≠ .regular then return .ok ⟨facts, .empty⟩
    return (← readRest k fd .empty 65536).map fun bytes => ⟨facts, bytes⟩

def look (k : Kit) (p : Place) : IO (Except Nat Seen) := do
  put k (nameText p.name)
  let fd ← Posix.syscall6 257 (← folderOf k p.home) k.page 0o2404000 0 0 0
  if failed fd then return .error (errno fd)
  try lookAt k fd finally let _ ← Posix.syscall6 3 fd 0 0 0 0 0

def create (k : Kit) (p : Place) (new : Bool) : IO (Except Nat Unit) := do
  if (← k.hand.get).isSome then return .error 24
  put k (nameText p.name)
  let flags := 0o2400101 ||| if new then 0o200 else 0o1000
  let fd ← Posix.syscall6 257 (← folderOf k p.home) k.page flags (USize.ofNat privateMode) 0 0
  if failed fd then return .error (errno fd)
  k.hand.set (some fd)
  return .ok ()

def writeFrom (k : Kit) (fd : USize) (b : ByteArray) (sent : Nat) : Nat → IO (Except Nat Nat)
  | 0 => return .ok sent
  | fuel + 1 => if sent ≥ b.size then return .ok sent else do
    let part := if b.size ≤ 65536 then b else b.extract sent (sent + 65536)
    if let .error e ← (put k part).toBaseIO then
      if sent = 0 then throw e else return .ok sent
    let n ← Posix.syscall6 1 fd k.page (USize.ofNat part.size) 0 0 0
    if failed n || n == 0 then return if sent = 0 then .error (if n == 0 then 5 else errno n) else .ok sent
    if n.toNat < part.size then return .ok (sent + n.toNat)
    writeFrom k fd b (sent + n.toNat) fuel

def openPath (k : Kit) (dir : USize) (path : String) (flags : USize) : IO USize := do
  put k (path.toUTF8.push 0)
  Posix.syscall6 257 dir k.page flags 0o600 0 0

def flush (k : Kit) : Option Nat → IO (Except Nat Unit)
  | none => onHand k fun fd => return plain (← Posix.syscall6 74 fd 0 0 0 0 0)
  | some drive => onWatch k drive fun fd => Posix.syscall6 306 fd 0 0 0 0 0

def rename (k : Kit) (a b : Place) : IO (Except Nat Unit) := do
  let first := nameText a.name
  put k (first ++ nameText b.name)
  return plain (← Posix.syscall6 264 (← folderOf k a.home) k.page (← folderOf k b.home) (k.page + USize.ofNat first.size) 0 0)

def watch (k : Kit) (h : Home) : IO (Except Nat Unit) := do
  if let .ok _ ← onWatch k h.drive fun _ => pure 0 then return .ok ()
  let fd ← openPath k (← folderOf k h) "." 0o2200000
  if failed fd then return .error (errno fd)
  k.watches.modify ((h.drive, fd) :: ·)
  return .ok ()

def unwatchUse (k : Kit) (v : Nat) (fd : USize) : IO USize := do
  k.watches.modify (·.filter (·.1 ≠ v))
  Posix.syscall6 3 fd 0 0 0 0 0

def unwatch (k : Kit) (v : Nat) : IO (Except Nat Unit) := onWatch k v (unwatchUse k v)

theorem bind_ok {α β : Type} {x : IO α} {f : α → IO β} {s m : Moment} {a : α}
    (h : x s = .ok a m) : (x >>= f) s = f a m := by
  have g : x >>= f = EST.bind x f := rfl
  rw [g]
  simp only [EST.bind, h]

theorem bind_error {α β : Type} {x : IO α} {f : α → IO β} {s m : Moment} {why : IO.Error}
    (h : x s = .error why m) : (x >>= f) s = .error why m := by
  have g : x >>= f = EST.bind x f := rfl
  rw [g]
  simp only [EST.bind, h]

theorem lift_ok {α : Type} {x : BaseIO α} {s m : Moment} {a : α} (h : x s = .mk a m) : (liftM x : IO α) s = .ok a m := by
  have g : (liftM x : IO α) = fun s => match x s with | .mk a m => EST.Out.ok a m := rfl
  rw [g]
  simp only [h]

def WatchesTheFolder (k : Kit) (h : Home) (x : IO (Except Nat Unit)) : Prop :=
  ∀ s no a dir b fd c, onWatch k h.drive (fun _ => pure (0 : USize)) s = .ok (.error no) a → folderOf k h a = .ok dir b → openPath k dir "." 0o2200000 b = .ok fd c →
    (failed fd = true → x s = .ok (.error (errno fd)) c) ∧
    (failed fd = false → ∀ e, (k.watches.modify ((h.drive, fd) :: ·) : BaseIO Unit) c = .mk () e → x s = .ok (.ok ()) e)

theorem watch_answers_from_openat (k : Kit) (h : Home) : WatchesTheFolder k h (watch k h) := by
  intro s no a dir b fd c seen folder did
  have start : watch k h s = (if failed fd then pure (.error (errno fd)) else do
      k.watches.modify ((h.drive, fd) :: ·)
      pure (.ok ()) : IO (Except Nat Unit)) c := (bind_ok seen).trans ((bind_ok folder).trans (bind_ok did))
  constructor
  · intro bad
    exact start.trans (by rw [ite_eq_left bad]; rfl)
  · intro good e kept
    exact start.trans (by rw [ite_eq_right (by simp [good])]; exact bind_ok (lift_ok kept))

def ClosesTheWatch (k : Kit) (v : Nat) (fd : USize) (x : IO USize) : Prop :=
  ∀ s a r e, (k.watches.modify (·.filter (·.1 ≠ v)) : BaseIO Unit) s = .mk () a → (Posix.syscall6 3 fd 0 0 0 0 0 : BaseIO USize) a = .mk r e → x s = .ok r e

theorem unwatchUse_answers_from_close (k : Kit) (v : Nat) (fd : USize) : ClosesTheWatch k v fd (unwatchUse k v fd) :=
  fun _ _ _ _ kept shut => (bind_ok (lift_ok kept)).trans (lift_ok shut)

theorem watch_skips_a_watched_drive (k : Kit) (h : Home) (s : Moment) (m : Moment)
    (watched : onWatch k h.drive (fun _ => pure (0 : USize)) s = .ok (.ok ()) m) :
    watch k h s = .ok (.ok ()) m := by
  unfold watch
  exact (bind_ok watched).trans (pure_ok (Except.ok () : Except Nat Unit) m)

theorem unwatch_uses_the_stored_drive (k : Kit) (v : Nat) (s : Moment) :
    ∀ r e, unwatch k v s = .ok r e ↔ unwatch k v s = .ok r e ∧ (r = .error 9 ∨ ∃ all fd m n, Read k.watches all ∧
        (v, fd) ∈ all ∧ unwatchUse k v fd m = .ok n e ∧ r = plain n) := by
  intro r e
  exact onWatch_uses_the_stored_number k v (unwatchUse k v) s r e

def perform (k : Kit) : (c : Call) → IO (Answer c)
  | .look p => look k p
  | .peek p => peek k p
  | .create p new => create k p new
  | .write b => onHand k fun fd => writeFrom k fd b 0 (b.size / 65536 + 1)
  | .own o g => onHand k fun fd => return plain (← Posix.syscall6 93 fd (USize.ofNat o) (USize.ofNat g) 0 0 0)
  | .mode m => onHand k fun fd => return plain (← Posix.syscall6 91 fd (USize.ofNat m) 0 0 0 0)
  | .fsync => flush k none
  | .close => onHand k fun fd => do k.hand.set none; return plain (← Posix.syscall6 3 fd 0 0 0 0 0)
  | .watch h => watch k h
  | .syncfs v => flush k (some v)
  | .unwatch v => unwatch k v
  | .rename a b => rename k a b
  | .remove p => do put k (nameText p.name); return plain (← Posix.syscall6 263 (← folderOf k p.home) k.page 0 0 0 0)

def findHome : List (Home × USize) → Home → Option (Home × USize)
  | [], _ => none
  | x :: xs, h => if x.1 = h then some x else findHome xs h

theorem findHome_some (all : List (Home × USize)) (h : Home) :
    ∀ p, findHome all h = some p ↔ findHome all h = some p ∧ (p ∈ all ∧ p.1 = h) := by
  have main : ∀ p, findHome all h = some p → (p ∈ all ∧ p.1 = h) := by
    induction all with
    | nil => intro p e; cases e
    | cons x xs ih =>
      intro p e
      simp only [findHome] at e
      split at e
      · next g => cases e; exact ⟨List.mem_cons_self, g⟩
      · obtain ⟨m, h1⟩ := ih p e
        exact ⟨List.mem_cons_of_mem _ m, h1⟩
  intro p
  exact ⟨fun x => ⟨x, main p x⟩, fun y => y.1⟩
def openFolder (k : Kit) (folder : String) : IO (Except Nat Home) := do
  let path := folder.toUTF8.push 0
  if path.size > 65536 then return .error 36
  put k path
  let fd ← Posix.syscall6 257 (0 - 100) k.page 0o2200000 0 0 0
  if failed fd then return .error (errno fd)
  let r ← Posix.syscall6 5 fd k.page 0 0 0 0
  let stat ← if failed r then pure .empty else get k 0 56
  let home : Home := ⟨number stat 0 8, number stat 8 8⟩
  let known := findHome (← k.folders.get) home
  if failed r || known.isSome then let _ ← Posix.syscall6 3 fd 0 0 0 0 0
  if failed r then return .error (errno r)
  if known.isNone then k.folders.modify ((home, fd) :: ·)
  k.recent.set (known.getD (home, fd))
  k.last.set (folder, home)
  return .ok home

def guarded {α : Type} (k : Kit) (no : α) (x : IO α) : BaseIO α := do
  if ← k.broken.get then return no
  match ← x.toBaseIO with
  | .ok r => return r
  | .error _ => do
    k.broken.set true
    return no

theorem mk_bind {α β : Type} {x : BaseIO α} {f : α → BaseIO β} {s : Moment} {b : β} {e : Moment} (h : (x >>= f) s = .mk b e) :
    ∃ a m, x s = .mk a m ∧ f a m = .mk b e := by
  have g : x >>= f = ST.bind x f := rfl
  rw [g] at h
  simp only [ST.bind] at h
  exact ⟨(x s).val, (x s).state, rfl, h⟩

theorem mk_caught {α : Type} {x : IO α} {s : Moment} {a : Except IO.Error α} {m : Moment} (h : x.toBaseIO s = .mk a m) :
    (∃ v, a = .ok v ∧ x s = .ok v m) ∨ ∃ e, a = .error e ∧ x s = .error e m := by
  unfold EIO.toBaseIO at h
  split at h
  · next v n g => cases h; exact .inl ⟨v, rfl, g⟩
  · next e n g => cases h; exact .inr ⟨e, rfl, g⟩

theorem guarded_only {α : Type} (k : Kit) (no : α) (x : IO α) (s : Moment) :
    ∀ r e, guarded k no x s = .mk r e ↔ guarded k no x s = .mk r e ∧
      ((r = no ∧ ∃ m, (k.broken.get : BaseIO Bool) s = .mk true m ∧ e = m) ∨
       ∃ m, (k.broken.get : BaseIO Bool) s = .mk false m ∧
         (x m = .ok r e ∨ r = no ∧ ∃ why n, x m = .error why n ∧ (k.broken.set true : BaseIO Unit) n = .mk () e)) := by
  have main : ∀ r e, guarded k no x s = .mk r e →
      (r = no ∧ ∃ m, (k.broken.get : BaseIO Bool) s = .mk true m ∧ e = m) ∨
      ∃ m, (k.broken.get : BaseIO Bool) s = .mk false m ∧
        (x m = .ok r e ∨ r = no ∧ ∃ why n, x m = .error why n ∧ (k.broken.set true : BaseIO Unit) n = .mk () e) := by
    intro r e did
    obtain ⟨b, m, g, did⟩ := mk_bind did
    cases b with
    | true =>
      rw [ite_eq_left (by decide)] at did
      rw [pure_base] at did
      cases did
      exact Or.inl ⟨rfl, e, g, rfl⟩
    | false =>
      rw [ite_eq_right (by decide)] at did
      obtain ⟨a, n, c, did⟩ := mk_bind did
      rcases mk_caught (x := x) (s := m) c with ⟨v, ha, xc⟩ | ⟨why, ha, xc⟩
      · subst ha; cases did; exact Or.inr ⟨m, g, Or.inl xc⟩
      · subst ha; obtain ⟨_, _, w, did⟩ := mk_bind did; cases did
        exact Or.inr ⟨m, g, Or.inr ⟨rfl, why, n, xc, w⟩⟩
  intro r e
  exact ⟨fun x => ⟨x, main r e x⟩, fun y => y.1⟩
def enter (k : Kit) (folder : String) : BaseIO (Except Nat Home) := do
  let last ← k.last.get
  if last.1 = folder then return .ok last.2 else guarded k (.error 5) (openFolder k folder)

theorem enter_hands_on_the_stored_home (k : Kit) (folder : String) (s : Moment) :
    ∀ home e, enter k folder s = .mk (.ok home) e ↔ enter k folder s = .mk (.ok home) e ∧ (Read k.last (folder, home) ∨ ∃ m, openFolder k folder m = .ok (.ok home) e) := by
  have main : ∀ home e, enter k folder s = .mk (.ok home) e → (Read k.last (folder, home) ∨ ∃ m, openFolder k folder m = .ok (.ok home) e) := by
    intro home e did
    obtain ⟨last, m, g, did⟩ := mk_bind did
    by_cases same : last.1 = folder
    · rw [ite_eq_left same] at did
      rw [pure_base] at did
      cases did
      exact Or.inl ⟨s, e, by rw [← same]; exact g⟩
    · rw [ite_eq_right same] at did
      rcases ((guarded_only k _ _ m _ _).1 did).2 with ⟨h1, _⟩ | ⟨m', _, hok | ⟨h1, _⟩⟩
      · nomatch h1
      · exact Or.inr ⟨m', hok⟩
      · nomatch h1
  intro home e
  exact ⟨fun x => ⟨x, main home e x⟩, fun y => y.1⟩
def lockRun (fd : USize) : IO Bool := do
  let r ← Posix.syscall6 73 fd 6 0 0 0 0
  return !failed r

def listAt (path : String) : IO (Array IO.FS.DirEntry) :=
  System.FilePath.readDir path

def whoAmI : BaseIO Nat := do
  return (← Posix.syscall6 107 0 0 0 0 0 0).toNat

structure Desk where
  hands : Hands
  limit : Limit
  kit : Option Kit

def bytesAt (page : USize) (size : Nat) : IO ByteArray := do
  let m ← Posix.syscall6 319 (page + 32768) 1 0 0 0 0
  let n ← Posix.syscall6 1 m page (USize.ofNat size) 0 0 0
  try
    if failed m || n.toNat != size then throw (.userError "kernel memory failed")
    IO.FS.readBinFile s!"/proc/self/fd/{m}"
  finally let _ ← Posix.syscall6 3 m 0 0 0 0 0

def openKit : IO Kit := do
  let page ← Posix.mmap 0 (USize.ofNat 65536) 3 34 0xFFFFFFFF 0
  if failed page then throw (.userError "kernel memory failed")
  if (← Posix.syscall6 318 page 16 0 0 0 0) != 16 then throw (.userError "kernel memory failed")
  let some run := (nameOf (".cleanker-" ++ hex (← bytesAt page 16))).1 | throw (.userError "kernel memory failed")
  if failed (← Posix.syscall6 293 page 0o2000000 0 0 0 0) then throw (.userError "kernel memory failed")
  let fds ← bytesAt page 8
  let source := (number fds 0 4).toUSize
  let sink := (number fds 4 4).toUSize
  if (← Posix.syscall6 72 sink 1032 0 0 0 0).toNat < 65536 then throw (.userError "kernel memory failed")
  let writer ← IO.FS.Handle.mk s!"/proc/self/fd/{sink}" .write
  let reader ← IO.FS.Handle.mk s!"/proc/self/fd/{source}" .read
  let nowhere : Home := ⟨0, 0⟩
  return ⟨page, sink, source, writer, reader, run, ← IO.mkRef 0, ← IO.mkRef ("", nowhere), ← IO.mkRef (nowhere, 0), ← IO.mkRef [], ← IO.mkRef [],
    ← IO.mkRef none, ← IO.mkRef false, ← IO.mkRef none, ← IO.mkRef false⟩

def named (run : Name) (n : Nat) : Name := ⟨run.1 ++ ("-" ++ n.repr), by
  have dash : '-' ∈ (run.1 ++ ("-" ++ n.repr)).toList := by simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun c hc => ?_⟩
  · simp [h] at dash
  · simp [h] at dash
  · simp [h] at dash
  · simp only [String.toList_append, List.mem_append, Nat.toList_repr] at hc
    rcases hc with hc | hc | hc
    · exact run.2.2.2.2 c hc
    · have : c = '-' := by simpa using hc
      exact this ▸ by decide
    · have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
      constructor
      · rintro rfl; revert this; decide
      · intro z
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at this
        have : 48 ≤ c.toNat := this.1
        omega⟩

theorem named_apart {run : Name} {a b : Nat} (h : named run a = named run b) : a = b := by
  have h : run.1 ++ ("-" ++ a.repr) = run.1 ++ ("-" ++ b.repr) := congrArg Subtype.val h
  have h := congrArg String.toList h
  simp only [String.toList_append] at h
  have h := List.append_cancel_left (List.append_cancel_left h)
  rw [Nat.toList_repr, Nat.toList_repr] at h
  have h := congrArg (Nat.ofDigitChars 10 · 0) h
  simpa only [Nat.ofDigitChars_toDigits (by decide : 1 < 10) (by decide)] using h

structure Drawer (m : Type → Type) where
  held : m (List (Home × USize))
  forget : m Unit
  close : USize → m Unit

def closeEach {m : Type → Type} [Monad m] (d : Drawer m) : List (Home × USize) → m Unit
  | [] => pure ()
  | x :: rest => do
    d.close x.2
    closeEach d rest

def release {m : Type → Type} [Monad m] (d : Drawer m) : m Unit := do
  let all ← d.held
  d.forget
  closeEach d all

structure Paper where
  folders : List (Home × USize)
  closed : List USize

def onPaper : Drawer (StateM Paper) where
  held := return (← getThe Paper).folders
  forget := modify fun p => { p with folders := [] }
  close fd := modify fun p => { p with closed := fd :: p.closed }

def ClosesEachHeldOnce (x : StateM Paper Unit) : Prop :=
  ∀ p : Paper, (x.run p).2.folders = [] ∧ ∀ fd, (x.run p).2.closed.count fd = p.closed.count fd + (p.folders.map (·.2)).count fd

theorem closeEach_on_paper (all : List (Home × USize)) : ∀ p : Paper,
    ((closeEach onPaper all).run p).2 = ⟨p.folders, (all.map (·.2)).reverse ++ p.closed⟩ := by
  induction all with
  | nil => intro p; rfl
  | cons x rest ih =>
    intro p
    refine (ih ⟨p.folders, x.2 :: p.closed⟩).trans ?_
    simp

theorem release_closes_each_held_folder_once : ClosesEachHeldOnce (release onPaper) := by
  intro p
  have all : ((release onPaper).run p).2 = ⟨[], (p.folders.map (·.2)).reverse ++ p.closed⟩ := closeEach_on_paper p.folders ⟨[], p.closed⟩
  rw [all]
  exact ⟨rfl, fun fd => by rw [List.count_append, List.count_reverse, Nat.add_comm]⟩

def drawer (k : Kit) : Drawer BaseIO where
  held := k.folders.get
  forget := do
    k.folders.set []
    k.recent.set (⟨0, 0⟩, 0)
    k.last.set ("", ⟨0, 0⟩)
  close fd := do let _ ← Posix.syscall6 3 fd 0 0 0 0 0

def letGo (k : Kit) : BaseIO Unit := release (drawer k)

def Closes : List USize → Moment → Moment → Prop
  | [], s, e => e = s
  | fd :: rest, s, e => ∃ r m, (Posix.syscall6 3 fd 0 0 0 0 0 : BaseIO USize) s = .mk r m ∧ Closes rest m e

def LetsGo (k : Kit) (x : BaseIO Unit) : Prop :=
  ∀ s, ∃ held m a b c, (k.folders.get : BaseIO (List (Home × USize))) s = .mk held m ∧
    (k.folders.set [] : BaseIO Unit) m = .mk () a ∧ (k.recent.set (⟨0, 0⟩, 0) : BaseIO Unit) a = .mk () b ∧
    (k.last.set ("", ⟨0, 0⟩) : BaseIO Unit) b = .mk () c ∧ Closes (held.map (·.2)) c (x s).state

theorem closeEach_closes (k : Kit) (all : List (Home × USize)) : ∀ s, Closes (all.map (·.2)) s (closeEach (drawer k) all s).state := by
  induction all with
  | nil => intro s; rfl
  | cons x rest ih => intro s; exact ⟨_, _, rfl, ih _⟩

theorem letGo_closes_each_held_folder_once (k : Kit) : LetsGo k (letGo k) :=
  fun _ => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, closeEach_closes k _ _⟩

def hands (k : Kit) : Hands where
  enter := enter k
  fresh := do return named k.run (← k.count.modifyGet fun n => (n, n + 1))
  call := fun c => guarded k (.error 5) (perform k c)
  letGo := letGo k

def RefusesOnceBroken (k : Kit) (h : Hands) : Prop :=
  ∀ s m, (k.broken.get : BaseIO Bool) s = .mk true m → ∀ c, h.call c s = .mk (.error 5) m

theorem hands_refuse_once_broken (k : Kit) : RefusesOnceBroken k (hands k) := by
  intro s m broken c
  change guarded k (.error 5) (perform k c) s = _
  exact (mk_then broken).trans (by rw [ite_eq_left rfl]; rfl)

def AnswersFromTheKernel (k : Kit) (h : Hands) : Prop :=
  ∀ s m, (k.broken.get : BaseIO Bool) s = .mk false m → ∀ c r e, h.call c s = .mk r e →
    perform k c m = .ok r e ∨ r = .error 5 ∧ ∃ why n, perform k c m = .error why n ∧ (k.broken.set true : BaseIO Unit) n = .mk () e

theorem hands_answer_from_the_kernel (k : Kit) : AnswersFromTheKernel k (hands k) := by
  intro s m whole c r e did
  change guarded k (.error 5) (perform k c) s = _ at did
  rcases ((guarded_only k (.error 5) (perform k c) s r e).1 did).2 with ⟨_, n, g, _⟩ | ⟨n, g, all⟩
  · rw [whole] at g; cases g
  · rw [whole] at g; cases g; exact all

def EntersTheFolder (k : Kit) (h : Hands) : Prop :=
  ∀ folder s last m, (k.last.get : BaseIO (String × Home)) s = .mk last m →
    (last.1 = folder → h.enter folder s = .mk (.ok last.2) m) ∧
    (last.1 ≠ folder → (∀ n, (k.broken.get : BaseIO Bool) m = .mk true n → h.enter folder s = .mk (.error 5) n) ∧
      ∀ n, (k.broken.get : BaseIO Bool) m = .mk false n → (∀ r e, openFolder k folder n = .ok r e → h.enter folder s = .mk r e) ∧
        ∀ why o e, openFolder k folder n = .error why o → (k.broken.set true : BaseIO Unit) o = .mk () e → h.enter folder s = .mk (.error 5) e)

theorem guarded_ok {α : Type} {k : Kit} {no r : α} {x : IO α} {s m e : Moment} (whole : (k.broken.get : BaseIO Bool) s = .mk false m)
    (h : x m = .ok r e) : guarded k no x s = .mk r e :=
  (mk_then whole).trans (by
    rw [ite_eq_right (by decide)]
    exact mk_then (show x.toBaseIO m = .mk (.ok r) e by unfold EIO.toBaseIO; rw [h]))

theorem guarded_error {α : Type} {k : Kit} {no : α} {x : IO α} {s m n e : Moment} {why : IO.Error} (whole : (k.broken.get : BaseIO Bool) s = .mk false m)
    (h : x m = .error why n) (marked : (k.broken.set true : BaseIO Unit) n = .mk () e) : guarded k no x s = .mk no e :=
  (mk_then whole).trans (by
    rw [ite_eq_right (by decide)]
    exact (mk_then (show x.toBaseIO m = .mk (.error why) n by unfold EIO.toBaseIO; rw [h])).trans (mk_then marked))

theorem hands_enter_the_folder_asked (k : Kit) : EntersTheFolder k (hands k) := by
  intro folder s last m seen
  have start : (hands k).enter folder s = (if last.1 = folder then pure (.ok last.2) else guarded k (.error 5) (openFolder k folder) : BaseIO _) m := mk_then seen
  constructor
  · intro same
    rw [start, ite_eq_left same]
    rfl
  · intro other
    rw [start, ite_eq_right other]
    exact ⟨fun _ broken => (mk_then broken).trans (by rw [ite_eq_left rfl]; rfl), fun _ whole => ⟨fun _ _ => guarded_ok whole, fun _ _ _ => guarded_error whole⟩⟩

def NamesFromTheRun (k : Kit) (h : Hands) : Prop :=
  ∀ s n e, (k.count.modifyGet fun n => (n, n + 1) : BaseIO Nat) s = .mk n e → h.fresh s = .mk (named k.run n) e

theorem hands_name_each_file_after_the_run (k : Kit) : NamesFromTheRun k (hands k) := fun _ _ _ took => mk_then took

def NamesApart (k : Kit) (h : Hands) : Prop :=
  ∀ s t a d e, h.fresh s = .mk a d → h.fresh t = .mk a e →
    ∃ n, (k.count.modifyGet fun n => (n, n + 1) : BaseIO Nat) s = .mk n d ∧ (k.count.modifyGet fun n => (n, n + 1) : BaseIO Nat) t = .mk n e

theorem hands_name_each_file_apart (k : Kit) : NamesApart k (hands k) := by
  intro s t a d e one two
  obtain ⟨n, m, g, h⟩ := mk_bind one
  obtain ⟨n', m', g', h'⟩ := mk_bind two
  rw [pure_base] at h h'
  cases h
  injection h' with p q
  cases q
  cases named_apart p
  exact ⟨_, g, g'⟩

theorem hands_let_go_of_each_held_folder (k : Kit) : LetsGo k (hands k).letGo := letGo_closes_each_held_folder_once k

def closed (code : Nat) : Hands where
  enter _ := pure (.error code)
  fresh := pure ⟨".cleanker", by decide⟩
  call _ := pure (.error code)
  letGo := pure ()

def TouchesNothingAndSaysWhy (code : Nat) (h : Hands) : Prop :=
  ∀ (save : Saver) (edits : List Edit) (s : Moment), (saveBatch save h edits s).state = s ∧
    ∀ x ∈ (saveBatch save h edits s).val.1, x.2 = .failed (.system code) false

theorem closed_enters_nothing (code : Nat) {all : List Edit} (s : Moment) (es : List Edit) : ∀ done, (∀ x ∈ done.1, x.2 = some code) →
    (enterAll (closed code) (all := all) es done s).state = s ∧ ∀ x ∈ (enterAll (closed code) (all := all) es done s).val.1, x.2 = some code := by
  induction es with
  | nil => intro done h; exact ⟨rfl, fun x hx => h x (List.mem_reverse.1 hx)⟩
  | cons e es ih =>
    intro done h
    refine ih _ fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact h x hx

theorem closed_runs_nothing {α : Type} (code : Nat) (p : Prog α) : ∀ s, (run (closed code).call p s).state = s := by
  induction p with
  | done a => intro s; rfl
  | ask _ _ ih => intro s; exact ih (.error code) s

theorem weave_all_shut (code : Nat) (tries : List (Job × Option Nat)) (os : List Outcome) (h : ∀ x ∈ tries, x.2 = some code) :
    ∀ x ∈ weave tries os [], x.2 = .failed (.system code) false := by
  rw [weave_together]
  induction tries with
  | nil => intro x hx; simp [together] at hx
  | cons t rest ih =>
    obtain ⟨j, n⟩ := t
    cases h (j, n) (by simp)
    intro x hx
    simp only [together, List.reverse_nil, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x (by simpa using hx)

theorem closed_touches_nothing_and_says_why (code : Nat) : TouchesNothingAndSaysWhy code (closed code) := by
  intro save edits s
  obtain ⟨still, shut⟩ := closed_enters_nothing code (all := edits) s edits ⟨[], rfl⟩ (by simp)
  exact ⟨(closed_runs_nothing code (save (opened (enterAll (closed code) (all := edits) edits ⟨[], rfl⟩ s).val.1)).1 _).trans still, weave_all_shut code _ _ shut⟩

def openDesk : BaseIO Desk := do
  let opened ← EIO.toBaseIO do
    let kit ← openKit
    if failed (← Posix.syscall6 302 0 7 0 kit.page 0 0) then throw (.userError "the open file limit cannot be read")
    return Desk.mk (hands kit) ⟨16384, (number (← get kit 0 8) 0 8) / 4, 134217728⟩ (some kit)
  match opened with
  | .ok desk => return desk
  | .error _ => return ⟨closed 5, ⟨16384, 1, 134217728⟩, none⟩

end Cleanker.Kernel

import Martel.Ir

namespace Martel.Semantics

open Martel.Ir

abbrev Word := UInt64

structure Vec512 where
  w0 : Word
  w1 : Word
  w2 : Word
  w3 : Word
  w4 : Word
  w5 : Word
  w6 : Word
  w7 : Word
  deriving BEq, DecidableEq, Inhabited, Repr

def Vec512.words (v : Vec512) : List Word := [v.w0, v.w1, v.w2, v.w3, v.w4, v.w5, v.w6, v.w7]

inductive Val where
  | word (w : Word)
  | vec (v : Vec512)
  | mask (m : Word)
  deriving BEq, DecidableEq, Inhabited, Repr

def Val.regClass : Val → RegClass
  | .word _ => .gpr
  | .vec _ => .vec
  | .mask _ => .mask

inductive Stuck where
  | undefinedRegister
  | wrongClass
  | noDestination
  | badAddress
  | badOperand
  | badLabel
  | badFunction
  | endOfFunction
  | taggedPointer
  | thread
  | badFrame
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Trap where
  | divide
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Resource where
  | memory
  | stack
  deriving BEq, DecidableEq, Inhabited, Repr

inductive Outcome where
  | returned (value : Option Word)
  | exited (status : UInt8)
  | trapped (trap : Trap)
  | exhausted (resource : Resource)
  | replaced
  | stuck (why : Stuck)
  deriving BEq, DecidableEq, Inhabited, Repr

def pageBytes : Nat := 4096

def zeroPage : ByteArray := ⟨Array.replicate pageBytes 0⟩

structure Region where
  base : Nat
  size : Nat
  writable : Bool
  pages : Array ByteArray
  deriving Inhabited

structure Memory where
  regions : Array Region
  stackLow : Nat
  stackHigh : Nat
  frames : List (Nat × Nat)
  deriving Inhabited

def Region.covers (r : Region) (a n : Nat) : Bool := r.base ≤ a && a + n ≤ r.base + r.size

def Region.byte (r : Region) (a : Nat) : UInt8 :=
  let page := arrGetD r.pages ((a - r.base) / pageBytes) ByteArray.empty
  if h : (a - r.base) % pageBytes < page.size then page[(a - r.base) % pageBytes] else 0

def setPageByte (page : ByteArray) (off : Nat) (b : UInt8) : ByteArray :=
  let page := if page.size == pageBytes then page else zeroPage
  if h : off < page.size then page.set off b h else page

def Region.setByte (r : Region) (a : Nat) (b : UInt8) : Region :=
  { r with pages := amod r.pages ((a - r.base) / pageBytes) fun page => setPageByte page ((a - r.base) % pageBytes) b }

def Memory.liveStack (m : Memory) (a n : Nat) : Bool :=
  if m.stackLow ≤ a && a < m.stackHigh then m.frames.any fun (lo, hi) => lo ≤ a && a + n ≤ hi else true

def findRegion (rs : Array Region) (a n : Nat) (i : Nat) : Option Nat :=
  if h : i < rs.size then if rs[i].covers a n then some i else findRegion rs a n (i + 1) else none
  termination_by rs.size - i

def Memory.locate (m : Memory) (a n : Nat) : Option Nat :=
  if m.liveStack a n then findRegion m.regions a n 0 else none

def Region.loadWord (r : Region) (a : Nat) : Nat → Word
  | 0 => 0
  | n + 1 => (r.byte a).toUInt64 ||| (r.loadWord (a + 1) n <<< 8)

def Region.storeWord (r : Region) (a : Nat) (w : Word) : Nat → Region
  | 0 => r
  | n + 1 => (r.setByte a w.toUInt8).storeWord (a + 1) (w >>> 8) n

def Memory.load (m : Memory) (a : Word) (n : Nat) : Option Word :=
  match m.locate a.toNat n with
  | some i => some ((arrGetD m.regions i default).loadWord a.toNat n)
  | none => none

def Memory.store (m : Memory) (a : Word) (n : Nat) (w : Word) : Option Memory :=
  match m.locate a.toNat n with
  | some i =>
    if (arrGetD m.regions i default).writable then
      some { m with regions := amod m.regions i fun r => r.storeWord a.toNat w n }
    else none
  | none => none

def Memory.loadVec (m : Memory) (a : Word) : Option Vec512 :=
  match m.locate a.toNat 64 with
  | some i =>
    let r := arrGetD m.regions i default
    let at_ (k : Nat) := r.loadWord (a.toNat + 8 * k) 8
    some ⟨at_ 0, at_ 1, at_ 2, at_ 3, at_ 4, at_ 5, at_ 6, at_ 7⟩
  | none => none

def Region.storeBytes (r : Region) (a : Nat) (bytes : List UInt8) : Region :=
  match bytes with
  | [] => r
  | b :: rest => (r.setByte a b).storeBytes (a + 1) rest

def pagesFor (size : Nat) : Nat := (size + pageBytes - 1) / pageBytes

def Region.overlaps (r : Region) (base size : Nat) : Bool := base < r.base + r.size && r.base < base + size

def Memory.map (m : Memory) (base : Word) (size : Nat) (writable : Bool) : Option Memory :=
  let size := pagesFor size * pageBytes
  let base := base.toNat
  if base % pageBytes == 0 && base != 0 && size != 0 && base + size ≤ UInt64.size && !m.regions.any (·.overlaps base size) then
    some { m with regions := m.regions.push ⟨base, size, writable, arrReplicate (pagesFor size) ByteArray.empty⟩ }
  else none

def Region.without (r : Region) (base size : Nat) : List Region :=
  if r.overlaps base size then
    let below := base - r.base
    let above := base + size - r.base
    (if r.base < base then [{ r with size := below, pages := r.pages.extract 0 (below / pageBytes) }] else []) ++
      (if above < r.size then
        [{ r with base := base + size, size := r.size - above, pages := r.pages.extract (above / pageBytes) r.pages.size }]
      else [])
  else [r]

def Memory.unmap (m : Memory) (base : Word) (size : Nat) : Memory :=
  let size := pagesFor size * pageBytes
  if base.toNat % pageBytes == 0 then
    { m with regions := m.regions.flatMap fun r => (r.without base.toNat size).toArray }
  else m

inductive Effect where
  | write (address : Word) (bytes : ByteArray)
  | map (address : Word) (size : Nat) (writable : Bool)
  | unmap (address : Word) (size : Nat)
  deriving Inhabited

def Effect.apply (m : Memory) : Effect → Option Memory
  | .write a bytes =>
    match m.locate a.toNat bytes.size with
    | some i => some { m with regions := amod m.regions i fun r => r.storeBytes a.toNat bytes.data.toList }
    | none => none
  | .map a size writable => m.map a size writable
  | .unmap a size => some (m.unmap a size)

def applyEffects (m : Memory) : List Effect → Option Memory
  | [] => some m
  | e :: rest =>
    match e.apply m with
    | some m => applyEffects m rest
    | none => none

inductive Request where
  | syscall (number : Word) (args : Array Word)
  | mmap (bytes : Word)
  | munmap (address bytes : Word)
  deriving BEq, Inhabited, Repr

inductive Reply where
  | returned (value : Word) (effects : List Effect)
  | mapped (address : Word)
  | refused
  | gone
  deriving Inhabited

structure Event where
  memory : Memory
  request : Request
  reply : Reply

inductive Behaviour where
  | stops (events : List Event) (outcome : Outcome)
  | runs (events : Nat → Option Event)

def eventsBefore (events : Nat → Option Event) : Nat → List Event
  | 0 => []
  | n + 1 => eventsBefore events n ++ (events n).toList

def Behaviour.StartsWith : Behaviour → List Event → Prop
  | .stops events _, before => ∃ rest, events = before ++ rest
  | .runs events, before => ∃ n, eventsBefore events n = before

structure FloatOps where
  add : Word → Word → Word
  sub : Word → Word → Word
  mul : Word → Word → Word
  div : Word → Word → Word
  less : Word → Word → Bool
  ofSigned : Word → Word

end Martel.Semantics

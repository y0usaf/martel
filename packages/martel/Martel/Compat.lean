namespace Martel

@[inline] def arrGetD {α : Type} (a : @& Array α) (i : Nat) (d : α) : α :=
  if h : i < a.size then a[i] else d

@[inline] def arrGet! {α : Type} [Inhabited α] (a : @& Array α) (i : Nat) : α :=
  if h : i < a.size then a[i] else default

@[inline] def arrSet {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then
    let n := a.size
    if hn : n == 1 then
      #[v]
    else
      let j := if i == 0 then 1 else 0
      have hj : j < a.size := by
        simp only [j]
        split <;> simp only [beq_iff_eq] at hn <;> omega
      let a0 := a.swap i j h hj
      have ha0 : a0.size = n := by simp [a0, n]
      let a1 := a0.push v
      have ha1 : a1.size = n + 1 := by simp [a1, ha0]
      have hj1 : j < a1.size := by
        simp only [j]
        split <;> simp only [beq_iff_eq] at hn <;> omega
      have hn1 : n < a1.size := by omega
      let a2 := a1.swap j n hj1 hn1
      have ha2 : a2.size = n + 1 := by simp [a2, ha1]
      have hi2 : i < a2.size := by omega
      have hj2 : j < a2.size := by
        simp only [j]
        split <;> simp only [beq_iff_eq] at hn <;> omega
      (a2.swap i j hi2 hj2).pop
  else
    a

@[inline] def arrModify {α : Type} (a : Array α) (i : Nat) (f : α → α) : Array α :=
  if h : i < a.size then
    arrSet a i (f a[i])
  else
    a

def arrReplicate {α : Type} (n : Nat) (v : α) : Array α := Id.run do
  let mut out : Array α := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push v
  return out

def arrMap {α β : Type} (a : Array α) (f : α → β) : Array β := Id.run do
  let mut out : Array β := Array.mkEmpty a.size
  for i in [0:a.size] do
    if h : i < a.size then
      out := out.push (f a[i])
  return out

def arrFilter {α : Type} (a : Array α) (p : α → Bool) : Array α := Id.run do
  let mut out : Array α := #[]
  for i in [0:a.size] do
    if h : i < a.size then
      let x := a[i]
      if p x then out := out.push x
  return out

def arrZipIdx {α : Type} (a : Array α) : Array (α × Nat) := Id.run do
  let mut out : Array (α × Nat) := Array.mkEmpty a.size
  for i in [0:a.size] do
    if h : i < a.size then
      out := out.push (a[i], i)
  return out

def mergeSorted {α : Type} (lt : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if lt y x then y :: mergeSorted lt (x :: xs) ys
    else x :: mergeSorted lt xs (y :: ys)

def splitHalf {α : Type} (xs : List α) : List α × List α :=
  let n := xs.length / 2
  (xs.take n, xs.drop n)

def listMergeSort {α : Type} (lt : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | f + 1, xs =>
    let (l, r) := splitHalf xs
    mergeSorted lt (listMergeSort lt f l) (listMergeSort lt f r)

def arrStableSort {α : Type} (a : Array α) (lt : α → α → Bool) : Array α :=
  let fuel := a.size + 1
  Array.mk (listMergeSort lt fuel a.toList)

@[inline] def u64Not (x : UInt64) : UInt64 := 0xffffffffffffffff ^^^ x
@[inline] def u32Not (x : UInt32) : UInt32 := 0xffffffff ^^^ x
@[inline] def u8Not (x : UInt8) : UInt8 := 0xff ^^^ x

@[inline] def u16Lo (x : UInt16) : UInt8 := (x.toNat &&& 0xff).toUInt8
@[inline] def u16Hi (x : UInt16) : UInt8 := ((x.toNat >>> 8) &&& 0xff).toUInt8
@[inline] def u16OfBytes (lo hi : UInt8) : UInt16 := (lo.toNat ||| (hi.toNat <<< 8)).toUInt16

@[inline] def strIsEmpty (s : String) : Bool := s.utf8ByteSize == 0

def baEqGo (a b : ByteArray) (i : Nat) : Nat → Bool
  | 0 => true
  | f + 1 =>
    if h1 : i < a.size then
      if h2 : i < b.size then
        if a[i] != b[i] then false else baEqGo a b (i + 1) f
      else false
    else true

def baEq (a b : ByteArray) : Bool :=
  if a.size != b.size then false else baEqGo a b 0 a.size

structure I64 where
  bits : UInt64
  deriving BEq, DecidableEq, Inhabited, Repr

namespace I64

@[inline] def ofUInt64 (u : UInt64) : I64 := ⟨u⟩
@[inline] def toUInt64 (x : I64) : UInt64 := x.bits
@[inline] def ofNat (n : Nat) : I64 := ⟨n.toUInt64⟩
@[inline] def ofInt (n : Int) : I64 :=
  if n ≥ 0 then ⟨n.toNat.toUInt64⟩
  else ⟨0 - (-n).toNat.toUInt64⟩
@[inline] def toInt (x : I64) : Int :=
  if x.bits < 0x8000000000000000 then Int.ofNat x.bits.toNat
  else -(Int.ofNat (0 - x.bits).toNat)
@[inline] def toUInt8 (x : I64) : UInt8 := x.bits.toUInt8
@[inline] def toUInt32 (x : I64) : UInt32 := x.bits.toUInt32
@[inline] def toNat (x : I64) : Nat := x.bits.toNat
@[inline] def neg (x : I64) : I64 := ⟨0 - x.bits⟩
@[inline] def add (a b : I64) : I64 := ⟨a.bits + b.bits⟩
@[inline] def sub (a b : I64) : I64 := ⟨a.bits - b.bits⟩
@[inline] def mul (a b : I64) : I64 := ⟨a.bits * b.bits⟩
@[inline] def land (a b : I64) : I64 := ⟨a.bits &&& b.bits⟩
@[inline] def lor (a b : I64) : I64 := ⟨a.bits ||| b.bits⟩
@[inline] def lxor (a b : I64) : I64 := ⟨a.bits ^^^ b.bits⟩
@[inline] def shl (a b : I64) : I64 := ⟨a.bits <<< (b.bits &&& 63)⟩
@[inline] def shrU (a b : I64) : I64 := ⟨a.bits >>> (b.bits &&& 63)⟩
@[inline] def shrS (a b : I64) : I64 :=
  let s := b.bits &&& 63
  if s == 0 then a
  else
    let raw := a.bits >>> s
    if a.bits ≥ 0x8000000000000000 then
      let mask := u64Not (0xffffffffffffffff >>> s)
      ⟨raw ||| mask⟩
    else ⟨raw⟩
@[inline] def slt (a b : I64) : Bool :=
  (a.bits ^^^ 0x8000000000000000) < (b.bits ^^^ 0x8000000000000000)
@[inline] def sle (a b : I64) : Bool :=
  (a.bits ^^^ 0x8000000000000000) ≤ (b.bits ^^^ 0x8000000000000000)
@[inline] def fitsI8 (x : I64) : Bool :=
  let shifted := x.bits + 128
  shifted < 256
@[inline] def fitsI32 (x : I64) : Bool :=
  let shifted := x.bits + 0x80000000
  shifted < 0x100000000
@[inline] def ofInt32Bits (u : UInt32) : I64 :=
  if u ≥ 0x80000000 then ⟨u.toUInt64 ||| 0xffffffff00000000⟩
  else ⟨u.toUInt64⟩

instance (n : Nat) : OfNat I64 n := ⟨ofNat n⟩
instance : Neg I64 := ⟨neg⟩
instance : Add I64 := ⟨add⟩
instance : Sub I64 := ⟨sub⟩
instance : Mul I64 := ⟨mul⟩
instance : AndOp I64 := ⟨land⟩
instance : OrOp I64 := ⟨lor⟩
instance : XorOp I64 := ⟨lxor⟩
instance : ShiftLeft I64 := ⟨shl⟩
instance : ShiftRight I64 := ⟨shrS⟩
instance : LT I64 := ⟨fun a b => slt a b = true⟩
instance : LE I64 := ⟨fun a b => sle a b = true⟩
instance (a b : I64) : Decidable (a < b) := inferInstanceAs (Decidable (slt a b = true))
instance (a b : I64) : Decidable (a ≤ b) := inferInstanceAs (Decidable (sle a b = true))

def toDecString (x : I64) : String :=
  if x.bits < 0x8000000000000000 then toString x.bits.toNat
  else "-" ++ toString (0 - x.bits).toNat

instance : ToString I64 := ⟨toDecString⟩

end I64

structure ByteBuf where
  data : Array UInt8
  deriving Inhabited

namespace ByteBuf

def empty : ByteBuf := ⟨#[]⟩
def withCap (n : Nat) : ByteBuf := ⟨Array.mkEmpty n⟩
@[inline] def size (b : ByteBuf) : Nat := b.data.size
@[inline] def push (b : ByteBuf) (v : UInt8) : ByteBuf := ⟨b.data.push v⟩
@[inline] def pushU16 (b : ByteBuf) (v : UInt16) : ByteBuf :=
  ⟨b.data.push (u16Lo v) |>.push (u16Hi v)⟩
@[inline] def pushU32 (b : ByteBuf) (v : UInt32) : ByteBuf :=
  ⟨b.data
    |>.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8⟩
@[inline] def pushU64 (b : ByteBuf) (v : UInt64) : ByteBuf :=
  ⟨b.data
    |>.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 56).toUInt8⟩
def pushList (b : ByteBuf) (xs : List UInt8) : ByteBuf :=
  ⟨xs.foldl Array.push b.data⟩
def pushBytes (b : ByteBuf) (bs : ByteArray) : ByteBuf := Id.run do
  let mut d := b.data
  for i in [0:bs.size] do
    if h : i < bs.size then
      d := d.push bs[i]
  return ⟨d⟩
def pushZeros (b : ByteBuf) (n : Nat) : ByteBuf := Id.run do
  let mut d := b.data
  for _ in [0:n] do
    d := d.push 0
  return ⟨d⟩
@[inline] def setU8 (b : ByteBuf) (pos : Nat) (v : UInt8) : ByteBuf :=
  ⟨arrSet b.data pos v⟩
@[inline] def setU32 (b : ByteBuf) (pos : Nat) (v : UInt32) : ByteBuf :=
  let d := arrSet b.data pos v.toUInt8
  let d := arrSet d (pos + 1) (v >>> 8).toUInt8
  let d := arrSet d (pos + 2) (v >>> 16).toUInt8
  let d := arrSet d (pos + 3) (v >>> 24).toUInt8
  ⟨d⟩
@[inline] def toByteArray (b : ByteBuf) : ByteArray := ByteArray.mk b.data

end ByteBuf

class FastHash (α : Type) where
  fhash : α → UInt64

def baHash (bs : ByteArray) : UInt64 :=
  bs.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

def strHash (s : String) : UInt64 := baHash s.toUTF8

@[inline] def mix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

instance : FastHash String := ⟨strHash⟩
instance : FastHash ByteArray := ⟨baHash⟩
instance : FastHash Nat := ⟨fun n => mix64 n.toUInt64⟩
instance : FastHash UInt32 := ⟨fun n => mix64 n.toUInt64⟩
instance : FastHash UInt64 := ⟨mix64⟩
instance : FastHash I64 := ⟨fun x => mix64 x.bits⟩

instance : BEq ByteArray := ⟨baEq⟩

structure HMap (κ ν : Type) where
  buckets : Array (Option (κ × ν))
  size : Nat

namespace HMap

def empty {κ ν : Type} : HMap κ ν := ⟨#[], 0⟩

def nextPow2Go (n p : Nat) : Nat → Nat
  | 0 => p
  | f + 1 => if p ≥ n then p else nextPow2Go n (p * 2) f

def nextPow2 (n : Nat) : Nat := nextPow2Go n 8 60

def withCap {κ ν : Type} (cap : Nat) : HMap κ ν :=
  ⟨arrReplicate (nextPow2 (cap * 2)) none, 0⟩

instance {κ ν : Type} : EmptyCollection (HMap κ ν) := ⟨empty⟩
instance {κ ν : Type} : Inhabited (HMap κ ν) := ⟨empty⟩

def getGo {κ ν : Type} [BEq κ] (buckets : Array (Option (κ × ν))) (mask : Nat) (k : κ) :
    Nat → Nat → Option ν
  | 0, _ => none
  | f + 1, idx =>
    match arrGetD buckets idx none with
    | none => none
    | some (k0, v0) =>
      if k0 == k then some v0
      else getGo buckets mask k f ((idx + 1) &&& mask)

def get? {κ ν : Type} [BEq κ] [FastHash κ] (m : HMap κ ν) (k : κ) : Option ν :=
  let cap := m.buckets.size
  if cap == 0 then none
  else
    let mask := cap - 1
    let idx := ((FastHash.fhash k) &&& mask.toUInt64).toNat
    getGo m.buckets mask k cap idx

@[inline] def getD {κ ν : Type} [BEq κ] [FastHash κ] (m : HMap κ ν) (k : κ) (d : ν) : ν :=
  match m.get? k with
  | some v => v
  | none => d

@[inline] def contains {κ ν : Type} [BEq κ] [FastHash κ] (m : HMap κ ν) (k : κ) : Bool :=
  (m.get? k).isSome

def insertGo {κ ν : Type} [BEq κ] (buckets : Array (Option (κ × ν))) (sz mask : Nat)
    (k : κ) (v : ν) : Nat → Nat → Array (Option (κ × ν)) × Nat
  | 0, _ => (buckets, sz)
  | f + 1, idx =>
    match arrGetD buckets idx none with
    | none => (arrSet buckets idx (some (k, v)), sz + 1)
    | some (k0, _) =>
      if k0 == k then (arrSet buckets idx (some (k, v)), sz)
      else insertGo buckets sz mask k v f ((idx + 1) &&& mask)

def insertRaw {κ ν : Type} [BEq κ] [FastHash κ] (buckets : Array (Option (κ × ν))) (sz : Nat)
    (k : κ) (v : ν) : Array (Option (κ × ν)) × Nat :=
  let cap := buckets.size
  let mask := cap - 1
  let idx := ((FastHash.fhash k) &&& mask.toUInt64).toNat
  insertGo buckets sz mask k v cap idx

def rehash {κ ν : Type} [BEq κ] [FastHash κ] (m : HMap κ ν) (newCap : Nat) : HMap κ ν := Id.run do
  let mut nb : Array (Option (κ × ν)) := arrReplicate newCap none
  let mut nsz : Nat := 0
  for i in [0:m.buckets.size] do
    match arrGetD m.buckets i none with
    | none => pure ()
    | some (k, v) =>
      let (nb', nsz') := insertRaw nb nsz k v
      nb := nb'
      nsz := nsz'
  return ⟨nb, nsz⟩

def insert {κ ν : Type} [BEq κ] [FastHash κ] (m : HMap κ ν) (k : κ) (v : ν) : HMap κ ν :=
  let ⟨buckets, sz⟩ :=
    if m.buckets.size == 0 then ⟨arrReplicate 16 none, 0⟩
    else if (m.size + 1) * 2 > m.buckets.size then rehash m (m.buckets.size * 2)
    else m
  let (b, s) := insertRaw buckets sz k v
  ⟨b, s⟩

def eraseFind {κ ν : Type} [BEq κ] (buckets : Array (Option (κ × ν))) (mask : Nat) (k : κ) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, idx =>
    match arrGetD buckets idx none with
    | none => none
    | some (k0, _) =>
      if k0 == k then some idx else eraseFind buckets mask k f ((idx + 1) &&& mask)

def eraseShift {κ ν : Type} [FastHash κ] (cap mask : Nat) :
    Nat → Array (Option (κ × ν)) → Nat → Nat → Array (Option (κ × ν))
  | 0, b, _, _ => b
  | f + 1, b, hole, cur =>
    match arrGetD b cur none with
    | none => b
    | some (k1, v1) =>
      let home := ((FastHash.fhash k1) &&& mask.toUInt64).toNat
      let dCur := (cur + cap - home) &&& mask
      let dHole := (hole + cap - home) &&& mask
      if dHole < dCur then
        let b := arrSet (arrSet b hole (some (k1, v1))) cur none
        eraseShift cap mask f b cur ((cur + 1) &&& mask)
      else
        eraseShift cap mask f b hole ((cur + 1) &&& mask)

def erase {κ ν : Type} [BEq κ] [FastHash κ] (m : HMap κ ν) (k : κ) : HMap κ ν :=
  let ⟨buckets, sz⟩ := m
  let cap := buckets.size
  if cap == 0 then ⟨buckets, sz⟩
  else
    let mask := cap - 1
    let idx := ((FastHash.fhash k) &&& mask.toUInt64).toNat
    match eraseFind buckets mask k cap idx with
    | none => ⟨buckets, sz⟩
    | some hole0 =>
      let b := arrSet buckets hole0 none
      let b := eraseShift cap mask cap b hole0 ((hole0 + 1) &&& mask)
      ⟨b, sz - 1⟩

def fold {κ ν α : Type} (m : HMap κ ν) (f : α → κ → ν → α) (init : α) : α := Id.run do
  let mut acc := init
  for i in [0:m.buckets.size] do
    match arrGetD m.buckets i none with
    | none => pure ()
    | some (k, v) => acc := f acc k v
  return acc

def toArray {κ ν : Type} (m : HMap κ ν) : Array (κ × ν) := Id.run do
  let mut out : Array (κ × ν) := Array.mkEmpty m.size
  for i in [0:m.buckets.size] do
    match arrGetD m.buckets i none with
    | none => pure ()
    | some kv => out := out.push kv
  return out

end HMap

structure HSet (κ : Type) where
  inner : HMap κ Unit

namespace HSet

def empty {κ : Type} : HSet κ := ⟨HMap.empty⟩
instance {κ : Type} : EmptyCollection (HSet κ) := ⟨empty⟩
instance {κ : Type} : Inhabited (HSet κ) := ⟨empty⟩
@[inline] def contains {κ : Type} [BEq κ] [FastHash κ] (s : HSet κ) (k : κ) : Bool :=
  s.inner.contains k
@[inline] def insert {κ : Type} [BEq κ] [FastHash κ] (s : HSet κ) (k : κ) : HSet κ :=
  ⟨s.inner.insert k ()⟩
@[inline] def size {κ : Type} (s : HSet κ) : Nat := s.inner.size

end HSet


def arrZip {α β : Type} (a : Array α) (b : Array β) : Array (α × β) := Id.run do
  let n := Nat.min a.size b.size
  let mut out : Array (α × β) := Array.mkEmpty n
  for i in [0:n] do
    if h1 : i < a.size then
      if h2 : i < b.size then
        out := out.push (a[i], b[i])
  return out

def strMatchAt (s pat : String) (off j : Nat) : Nat → Bool
  | 0 => true
  | f + 1 =>
    let p1 : String.Pos.Raw := ⟨off + j⟩
    let p2 : String.Pos.Raw := ⟨j⟩
    if h1 : p1 < s.rawEndPos then
      if h2 : p2 < pat.rawEndPos then
        if s.getUTF8Byte p1 h1 != pat.getUTF8Byte p2 h2 then false
        else strMatchAt s pat off (j + 1) f
      else false
    else false

def strContainsGo (s sub : String) (m i : Nat) : Nat → Bool
  | 0 => false
  | f + 1 =>
    if strMatchAt s sub i 0 m then true
    else strContainsGo s sub m (i + 1) f

def strContains (s sub : String) : Bool :=
  let n := s.utf8ByteSize
  let m := sub.utf8ByteSize
  if m == 0 then true
  else if m > n then false
  else strContainsGo s sub m 0 (n - m + 1)

def strEndsWith (s suf : String) : Bool :=
  let n := s.utf8ByteSize
  let m := suf.utf8ByteSize
  if m > n then false
  else strMatchAt s suf (n - m) 0 m

def strStartsWith (s pre : String) : Bool :=
  let n := s.utf8ByteSize
  let m := pre.utf8ByteSize
  if m > n then false
  else strMatchAt s pre 0 0 m

def u32ArrHash (a : Array UInt32) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for i in [0:a.size] do
    h := (h ^^^ (arrGetD a i 0).toUInt64) * 1099511628211
  return h

instance : FastHash (Array UInt32) := ⟨u32ArrHash⟩

def HMap.isEmpty {κ ν : Type} (m : HMap κ ν) : Bool := m.size == 0

def HSet.fold {κ α : Type} (s : HSet κ) (f : α → κ → α) (init : α) : α :=
  s.inner.fold (fun a k _ => f a k) init

def HSet.isEmpty {κ : Type} (s : HSet κ) : Bool := s.inner.size == 0


structure I32 where
  bits : UInt32
  deriving BEq, DecidableEq, Inhabited, Repr

namespace I32

@[inline] def ofUInt32 (u : UInt32) : I32 := ⟨u⟩
@[inline] def toUInt32 (x : I32) : UInt32 := x.bits
@[inline] def ofNat (n : Nat) : I32 := ⟨n.toUInt32⟩
@[inline] def ofInt (n : Int) : I32 :=
  if n ≥ 0 then ⟨n.toNat.toUInt32⟩
  else ⟨0 - (-n).toNat.toUInt32⟩
@[inline] def toInt (x : I32) : Int :=
  if x.bits < 0x80000000 then Int.ofNat x.bits.toNat
  else -(Int.ofNat (0 - x.bits).toNat)
@[inline] def toI64 (x : I32) : I64 := I64.ofInt32Bits x.bits
@[inline] def ofI64 (x : I64) : I32 := ⟨x.bits.toUInt32⟩
@[inline] def neg (x : I32) : I32 := ⟨0 - x.bits⟩
@[inline] def add (a b : I32) : I32 := ⟨a.bits + b.bits⟩
@[inline] def sub (a b : I32) : I32 := ⟨a.bits - b.bits⟩
@[inline] def mul (a b : I32) : I32 := ⟨a.bits * b.bits⟩
@[inline] def slt (a b : I32) : Bool :=
  (a.bits ^^^ 0x80000000) < (b.bits ^^^ 0x80000000)
@[inline] def sle (a b : I32) : Bool :=
  (a.bits ^^^ 0x80000000) ≤ (b.bits ^^^ 0x80000000)

instance (n : Nat) : OfNat I32 n := ⟨ofNat n⟩
instance : Neg I32 := ⟨neg⟩
instance : Add I32 := ⟨add⟩
instance : Sub I32 := ⟨sub⟩
instance : Mul I32 := ⟨mul⟩
instance : LT I32 := ⟨fun a b => slt a b = true⟩
instance : LE I32 := ⟨fun a b => sle a b = true⟩
instance (a b : I32) : Decidable (a < b) := inferInstanceAs (Decidable (slt a b = true))
instance (a b : I32) : Decidable (a ≤ b) := inferInstanceAs (Decidable (sle a b = true))

def toDecString (x : I32) : String :=
  if x.bits < 0x80000000 then toString x.bits.toNat
  else "-" ++ toString (0 - x.bits).toNat

instance : ToString I32 := ⟨toDecString⟩

end I32

structure I16 where
  bits : UInt16
  deriving BEq, DecidableEq, Inhabited, Repr

namespace I16

@[inline] def ofNat (n : Nat) : I16 := ⟨n.toUInt16⟩
@[inline] def ofInt (n : Int) : I16 :=
  if n ≥ 0 then ⟨(n.toNat &&& 0xffff).toUInt16⟩
  else ⟨((65536 - ((-n).toNat &&& 0xffff)) &&& 0xffff).toUInt16⟩
@[inline] def toInt (x : I16) : Int :=
  let v := x.bits.toNat
  if v < 32768 then Int.ofNat v
  else -(Int.ofNat (65536 - v))
@[inline] def toI32 (x : I16) : I32 := I32.ofInt x.toInt
@[inline] def toI64 (x : I16) : I64 := I64.ofInt x.toInt
@[inline] def ofI64 (x : I64) : I16 := ⟨(x.bits.toNat &&& 0xffff).toUInt16⟩
@[inline] def neg (x : I16) : I16 := ofInt (-x.toInt)

instance (n : Nat) : OfNat I16 n := ⟨ofNat n⟩
instance : Neg I16 := ⟨neg⟩

def toDecString (x : I16) : String := toString x.toInt
instance : ToString I16 := ⟨toDecString⟩

end I16

@[inline] def I64.toI32 (x : I64) : I32 := I32.ofI64 x
@[inline] def I64.toI16 (x : I64) : I16 := I16.ofI64 x
@[inline] def I32.toInt64 (x : I32) : I64 := x.toI64

def ByteBuf.appendBuf (a b : ByteBuf) : ByteBuf := Id.run do
  let mut d := a.data
  for i in [0:b.data.size] do
    if h : i < b.data.size then
      d := d.push b.data[i]
  return ⟨d⟩

def ByteBuf.orU8 (b : ByteBuf) (pos : Nat) (v : UInt8) : ByteBuf :=
  ⟨arrSet b.data pos (arrGetD b.data pos 0 ||| v)⟩

def ByteBuf.getU8 (b : ByteBuf) (pos : Nat) : UInt8 :=
  arrGetD b.data pos 0

end Martel

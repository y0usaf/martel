import Martel.Prim

namespace Martel

@[inline] def arrModify {α : Type} (a : Array α) (i : Nat) (f : α → α) : Array α :=
  if h : i < a.size then
    arrSet a i (f a[i])
  else
    a

def arrMap {α β : Type} (a : Array α) (f : α → β) : Array β := Id.run do
  let mut out : Array β := Array.mkEmpty a.size
  for i in [0:a.size] do
    if h : i < a.size then
      out := out.push (f a[i])
  return out

def arrZipIdx {α : Type} (a : Array α) : Array (α × Nat) := Id.run do
  let mut out : Array (α × Nat) := Array.mkEmpty a.size
  for i in [0:a.size] do
    if h : i < a.size then
      out := out.push (a[i], i)
  return out

def mergeRunGo {α : Type} (lt : α → α → Bool) (src : Array α) (i iEnd j jEnd : Nat) (out : Array α) : Array α :=
  if h1 : i < iEnd then
    if hi : i < src.size then
      if h2 : j < jEnd then
        if hj : j < src.size then
          let x := src[i]
          let y := src[j]
          if lt y x then mergeRunGo lt src i iEnd (j + 1) jEnd (out.push y)
          else mergeRunGo lt src (i + 1) iEnd j jEnd (out.push x)
        else out
      else mergeRunGo lt src (i + 1) iEnd j jEnd (out.push src[i])
    else out
  else if h2 : j < jEnd then
    if hj : j < src.size then mergeRunGo lt src i iEnd (j + 1) jEnd (out.push src[j]) else out
  else out
  termination_by (iEnd - i) + (jEnd - j)

def mergePassGo {α : Type} (lt : α → α → Bool) (src : Array α) (w start : Nat) (out : Array α) : Array α :=
  if hw : w = 0 then out
  else if hs : start < src.size then
    let mid := Nat.min (start + w) src.size
    let e := Nat.min (start + 2 * w) src.size
    mergePassGo lt src w (start + 2 * w) (mergeRunGo lt src start mid mid e out)
  else out
  termination_by src.size - start

def stableSortGo {α : Type} (lt : α → α → Bool) (a : Array α) (w : Nat) : Nat → Array α
  | 0 => a
  | f + 1 => if w < a.size then stableSortGo lt (mergePassGo lt a w 0 (Array.mkEmpty a.size)) (2 * w) f else a

def arrStableSort {α : Type} (a : Array α) (lt : α → α → Bool) : Array α :=
  stableSortGo lt a 1 (a.size + 1)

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
def pushZeros (b : ByteBuf) (n : Nat) : ByteBuf := Id.run do
  let mut d := b.data
  for _ in [0:n] do
    d := d.push 0
  return ⟨d⟩
@[inline] def toByteArray (b : ByteBuf) : ByteArray := ByteArray.mk b.data

end ByteBuf

class FastHash (α : Type) where
  fhash : α → UInt64

@[inline] def mix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

instance : FastHash String := ⟨String.hash⟩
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

@[inline] def strByteAt (s : String) (i : Nat) : UInt8 :=
  if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then s.getUTF8Byte ⟨i⟩ h else 0

def strContainsGo (s sub : String) (b : UInt8) (m i : Nat) : Nat → Bool
  | 0 => false
  | f + 1 =>
    if strByteAt s i == b && strMatchAt s sub i 0 m then true
    else strContainsGo s sub b m (i + 1) f

def strContains (s sub : String) : Bool :=
  let n := s.utf8ByteSize
  let m := sub.utf8ByteSize
  if m == 0 then true
  else if m > n then false
  else strContainsGo s sub (strByteAt sub 0) m 0 (n - m + 1)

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

def u32ArrHash (a : Array UInt32) : UInt64 :=
  a.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) 14695981039346656037

instance : FastHash (Array UInt32) := ⟨u32ArrHash⟩

def HMap.isEmpty {κ ν : Type} (m : HMap κ ν) : Bool := m.size == 0

def HSet.fold {κ α : Type} (s : HSet κ) (f : α → κ → α) (init : α) : α :=
  s.inner.fold (fun a k _ => f a k) init

def HSet.isEmpty {κ : Type} (s : HSet κ) : Bool := s.inner.size == 0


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
def ByteBuf.appendBuf (a b : ByteBuf) : ByteBuf := Id.run do
  let mut d := a.data
  for i in [0:b.data.size] do
    if h : i < b.data.size then
      d := d.push b.data[i]
  return ⟨d⟩

end Martel

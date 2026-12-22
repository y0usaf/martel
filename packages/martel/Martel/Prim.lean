namespace Martel

@[inline] def arrGetD {α : Type} (a : @& Array α) (i : Nat) (d : α) : α :=
  if h : i < a.size then a[i] else d

@[inline] def arrSet {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then a.set i v h else a

@[inline] def arrReplicate {α : Type} (n : Nat) (v : α) : Array α := Array.replicate n v

@[inline] def aset {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then a.set i v h else a

@[inline] def amod {α : Type} (a : Array α) (i : Nat) (f : α → α) : Array α :=
  a.modify i f

@[inline] def u64Not (x : UInt64) : UInt64 := 0xffffffffffffffff ^^^ x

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

structure I32 where
  bits : UInt32
  deriving BEq, DecidableEq, Inhabited, Repr

namespace I32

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

end Martel

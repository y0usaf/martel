import Martel.Compat

namespace Martel

@[inline] def aset {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  let n := a.size
  if h : i < n then
    let a1 := a.push v
    have h1 : i < a1.size := by simp [a1, Array.size_push]; omega
    have h2 : n < a1.size := by simp [a1, n, Array.size_push]
    (a1.swap i n h1 h2).pop
  else a

@[inline] def amod {α : Type} (a : Array α) (i : Nat) (f : α → α) : Array α :=
  if h : i < a.size then aset a i (f a[i]) else a

structure Bits where
  words : Array UInt64
  deriving BEq, Inhabited

namespace Bits

def empty (n : Nat) : Bits := ⟨arrReplicate ((n + 63) / 64) 0⟩

def test (b : Bits) (i : Nat) : Bool :=
  ((arrGetD b.words (i / 64) 0 >>> (i % 64).toUInt64) &&& 1) != 0

def set (b : Bits) (i : Nat) : Bits :=
  let m := (1 : UInt64) <<< (i % 64).toUInt64
  let w := arrGetD b.words (i / 64) 0
  if (w &&& m) != 0 then b else ⟨aset b.words (i / 64) (w ||| m)⟩

def clear (b : Bits) (i : Nat) : Bits :=
  ⟨amod b.words (i / 64) (· &&& u64Not ((1 : UInt64) <<< (i % 64).toUInt64))⟩

def union (a b : Bits) : Bits := Id.run do
  let mut w := a.words
  for i in [0:w.size] do
    w := aset w i (arrGetD w i 0 ||| arrGetD b.words i 0)
  return ⟨w⟩

def gen (u d o : Bits) : Bits := Id.run do
  let mut w := u.words
  for i in [0:w.size] do
    w := aset w i (arrGetD w i 0 ||| (arrGetD o.words i 0 &&& u64Not (arrGetD d.words i 0)))
  return ⟨w⟩

def isEmptyGo (w : Array UInt64) (i : Nat) : Nat → Bool
  | 0 => true
  | f + 1 => if arrGetD w i 0 != 0 then false else isEmptyGo w (i + 1) f

def isEmpty (b : Bits) : Bool := isEmptyGo b.words 0 b.words.size

def foldSet {α : Type} (b : Bits) (f : α → Nat → α) (init : α) : α := Id.run do
  let mut acc := init
  for wi in [0:b.words.size] do
    let w := arrGetD b.words wi 0
    if w != 0 then
      for k in [0:64] do
        if ((w >>> k.toUInt64) &&& 1) != 0 then
          acc := f acc (wi * 64 + k)
  return acc

end Bits

structure SparseSet where
  pos : Array Nat
  list : Array Nat

namespace SparseSet

def new (n : Nat) : SparseSet := ⟨arrReplicate n 0, #[]⟩

@[inline] def contains (ls : SparseSet) (v : Nat) : Bool := arrGetD ls.pos v 0 != 0

def add (ls : SparseSet) (v : Nat) : SparseSet :=
  if v < ls.pos.size && arrGetD ls.pos v 0 == 0 then
    ⟨aset ls.pos v (ls.list.size + 1), ls.list.push v⟩
  else ls

def remove (ls : SparseSet) (v : Nat) : SparseSet :=
  let p := arrGetD ls.pos v 0
  if p == 0 then ls
  else
    let last := arrGetD ls.list (ls.list.size - 1) 0
    let list := aset ls.list (p - 1) last
    let pos := aset ls.pos last p
    ⟨aset pos v 0, list.pop⟩

def addAll (ls : SparseSet) (xs : Array Nat) : SparseSet := Id.run do
  let mut s := ls
  for x in xs do
    s := s.add x
  return s

def clear (ls : SparseSet) : SparseSet := Id.run do
  let mut pos := ls.pos
  for x in ls.list do
    pos := aset pos x 0
  return ⟨pos, #[]⟩

end SparseSet

end Martel

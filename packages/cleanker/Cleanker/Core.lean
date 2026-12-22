import Cleanker.Arr

namespace Cleanker.Core

abbrev Bytes := List UInt8

@[inline] def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

@[inline] def isAlpha (b : UInt8) : Bool := (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122)

@[inline] def isDigit (b : UInt8) : Bool := b ≥ 48 && b ≤ 57

@[inline] def isIdent (b : UInt8) : Bool := isAlpha b || isDigit b || b == 95 || b ≥ 128

@[inline] def byte (d : ByteArray) (i : Nat) : UInt8 := if h : i < d.size then d[i] else 0

theorem byte_eq {d : ByteArray} {i} (h : i < d.size) : byte d i = d[i] := by simp [byte, h]

theorem byte_out {d : ByteArray} {i} (h : d.size ≤ i) : byte d i = 0 := by simp [byte, Nat.not_lt.mpr h]

structure StrSpec where
  op : Bytes
  cl : Bytes
  esc : Bytes := []
  dbl : Bool := false
  multi : Bool := false

structure BlockSpec where
  op : Bytes
  cl : Bytes
  nested : Bool := false

structure IM where
  cl : Bytes
  esc : Bool := true
  lits : List (Bytes × Nat) := []
  opens : List (Bytes × Nat) := []
  ob : UInt8 := 123
  cb : UInt8 := 125
  multi : Bool := true

structure ISpec where
  op : Bytes
  m : IM
  word : Nat := 0

structure Spec where
  line : List Bytes := []
  blocks : List BlockSpec := []
  strs : List StrSpec := []
  chars : List Bytes := []
  lineStrs : List Bytes := []
  escape : Bytes := []
  here : List (Bytes × Bytes) := []
  heredoc : Bool := false
  longBracket : Bool := false
  cdata : List (Bytes × Bytes) := []
  dollar : Bool := false
  url : Bool := false
  tabsRecipe : Bool := false
  lineStartOnly : Bool := false
  hashWord : Bool := false
  shebang : Bool := true
  charLit : Bool := false
  charIdent : Bool := false
  rawStr : Bool := false
  cppRaw : Bool := false
  lineCont : Bool := false
  regex : Bool := false
  hsDash : Bool := false
  yaml : Bool := false
  php : Bool := false
  qmark : Bool := false
  sigils : Bool := false
  rubyDoc : Bool := false
  hashNoBracket : Bool := false
  istrs : List ISpec := []

inductive Kind where
  | code
  | lit
  | com
  deriving DecidableEq, Inhabited

structure Mode where
  php : Bool := false
  recipe : Bool := false
  yblk : Option Nat := none
  ip : List (Nat × IM) := []
  sig : UInt8 := 0
  wordFrom : Nat := 0
  wordTo : Nat := 0
  inWord : Bool := false

structure Tok where
  kind : Kind
  stop : Nat
  recipe : Bool := false
  php : Option Bool := none
  yblk : Option (Option Nat) := none
  ip : Option (List (Nat × IM)) := none

def lower (b : UInt8) : UInt8 := if b ≥ 65 && b ≤ 90 then b + 32 else b

def utf8Len (b : UInt8) : Nat :=
  if b < 128 then 1 else if b < 224 then 2 else if b < 240 then 3 else 4

def hsSym (b : UInt8) : Bool := [33, 35, 36, 37, 38, 42, 43, 46, 47, 60, 61, 62, 63, 64, 92, 94, 124, 126, 58].contains b

def sigilClose (o : UInt8) : UInt8 :=
  if o == 40 then 41 else if o == 91 then 93 else if o == 123 then 125 else if o == 60 then 62 else o

end Cleanker.Core

namespace Leash.Bytes

def rawBase : Nat := 0x10FF00

def rawChar (b : UInt8) : Char := Char.ofNat (rawBase + b.toNat)

def isRaw (c : Char) : Bool := c.toNat ≥ rawBase

def hasRaw (s : String) : Bool := s.toList.any isRaw

def contByte (b : ByteArray) (i : Nat) : Option Nat :=
  if i < b.size then
    let x := (b.get! i).toNat
    if x ≥ 0x80 && x < 0xC0 then some (x - 0x80) else none
  else none

def decodeAt (b : ByteArray) (i : Nat) : Option (Char × Nat) :=
  let x := (b.get! i).toNat
  if x < 0x80 then some (Char.ofNat x, 1)
  else if x < 0xC2 then none
  else if x < 0xE0 then
    match contByte b (i + 1) with
    | some a => some (Char.ofNat ((x - 0xC0) * 64 + a), 2)
    | none => none
  else if x < 0xF0 then
    match contByte b (i + 1), contByte b (i + 2) with
    | some a, some c =>
      let v := (x - 0xE0) * 4096 + a * 64 + c
      if v < 0x800 || (v ≥ 0xD800 && v < 0xE000) then none else some (Char.ofNat v, 3)
    | _, _ => none
  else if x < 0xF5 then
    match contByte b (i + 1), contByte b (i + 2), contByte b (i + 3) with
    | some a, some c, some d =>
      let v := (x - 0xF0) * 262144 + a * 4096 + c * 64 + d
      if v < 0x10000 || v ≥ rawBase then none else some (Char.ofNat v, 4)
    | _, _, _ => none
  else none

def decodeSlow (b : ByteArray) : Nat → Nat → String → String
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if i ≥ b.size then acc
    else
      match decodeAt b i with
      | some (c, n) => decodeSlow b fuel (i + n) (acc.push c)
      | none => decodeSlow b fuel (i + 1) (acc.push (rawChar (b.get! i)))

def mayHoldRaw (b : ByteArray) : Bool := b.foldl (fun found x => found || x == 0xF4) false

def decode (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => if mayHoldRaw b then decodeSlow b (b.size + 1) 0 "" else s
  | none => decodeSlow b (b.size + 1) 0 ""

def encode (s : String) : ByteArray :=
  let u := s.toUTF8
  if !mayHoldRaw u then u
  else s.foldl (fun acc c =>
    if isRaw c then acc.push (UInt8.ofNat (c.toNat - rawBase))
    else acc ++ (String.singleton c).toUTF8) ByteArray.empty

def normalize (s : String) : String := if hasRaw s then decode (encode s) else s

def printable (s : String) : String :=
  if hasRaw s then s.map (fun c => if isRaw c then '\uFFFD' else c) else s

def dropNul (b : ByteArray) : ByteArray :=
  if b.foldl (fun found x => found || x == 0) false then
    b.foldl (fun acc x => if x == 0 then acc else acc.push x) ByteArray.empty
  else b

end Leash.Bytes

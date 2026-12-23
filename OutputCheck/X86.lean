namespace OutputCheck

def m64 : Nat := 18446744073709551615

def mw (w : Nat) : Nat :=
  match w with
  | 1 => 255
  | 2 => 65535
  | 4 => 4294967295
  | 8 => 18446744073709551615
  | _ => 2 ^ (8 * w) - 1

def mh (w : Nat) : Nat :=
  match w with
  | 1 => 128
  | 2 => 32768
  | 4 => 2147483648
  | 8 => 9223372036854775808
  | _ => 2 ^ (8 * w - 1)

def sx8 (v : Nat) : Nat := if v ≥ 128 then v + 18446744073709551616 - 256 else v

def sx32 (v : Nat) : Nat := if v ≥ 2147483648 then v + 18446744073709551616 - 4294967296 else v

inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Inhabited, Repr

def Reg.idx : Reg → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
  | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def regOf (i : Nat) : Reg :=
  match i % 16 with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

structure Fl where
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving Repr

structure MemOp where
  base : Option Reg
  index : Option Reg
  scale : Nat
  disp : Nat
  ripNext : Nat
  deriving Repr

inductive Op where
  | reg (r : Reg)
  | imm (v : Nat)
  | mem (m : MemOp)
  deriving Repr

inductive Cc where
  | e | ne | a | ae | b | be | l | g | le | ge
  deriving Repr

inductive Alu where
  | add | sub | and | xor | or | cmp
  deriving Repr

inductive Ins where
  | mov (w : Nat) (dst src : Op)
  | movzx (sw : Nat) (dst src : Op)
  | lea (dst : Reg) (m : MemOp)
  | alu (op : Alu) (w : Nat) (dst src : Op)
  | test (w : Nat) (dst src : Op)
  | shr (w : Nat) (dst : Op) (n : Nat)
  | shl (w : Nat) (dst : Op) (n : Nat)
  | inc (w : Nat) (dst : Op)
  | dec (w : Nat) (dst : Op)
  | jcc (cc : Cc) (target : Nat)
  | jmp (target : Nat)
  | call (target : Nat)
  | callReg (r : Reg)
  | ret
  | push (src : Op)
  | pop (dst : Op)
  | syscall
  | hint
  | xchg32 (a b : Reg)
  | setcc (cc : Cc) (dst : Op)
  deriving Repr

def leN (rd : Nat → Nat) (i n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => rd i ||| (leN rd (i + 1) k <<< 8)

def decodeRM (rd : Nat → Nat) (i : Nat) (rexR rexB rexX : Bool) (addr : Nat) :
    Option (Nat × Op × Nat) :=
  let mm := rd i
  let md := mm >>> 6
  let reg := ((mm >>> 3) &&& 7) ||| (if rexR then 8 else 0)
  let rmLow := mm &&& 7
  let rm := rmLow ||| (if rexB then 8 else 0)
  if md = 3 then
    some (reg, .reg (regOf rm), i + 1)
  else if rmLow = 4 then
    let sib := rd (i + 1)
    let sc := 2 ^ (sib >>> 6)
    let idxLow := (sib >>> 3) &&& 7
    let index := if idxLow == 4 && !rexX then none else some (regOf (idxLow ||| (if rexX then 8 else 0)))
    let baseLow := sib &&& 7
    let base := baseLow ||| (if rexB then 8 else 0)
    if md = 0 && baseLow = 5 then
      some (reg, .mem ⟨none, index, sc, sx32 (leN rd (i + 2) 4), 0⟩, i + 6)
    else if md = 1 then
      some (reg, .mem ⟨some (regOf base), index, sc, sx8 (rd (i + 2)), 0⟩, i + 3)
    else if md = 2 then
      some (reg, .mem ⟨some (regOf base), index, sc, sx32 (leN rd (i + 2) 4), 0⟩, i + 6)
    else
      some (reg, .mem ⟨some (regOf base), index, sc, 0, 0⟩, i + 2)
  else if md = 0 && rmLow = 5 then
    some (reg, .mem ⟨none, none, 1, sx32 (leN rd (i + 1) 4), addr + i + 5⟩, i + 5)
  else if md = 0 then
    some (reg, .mem ⟨some (regOf rm), none, 1, 0, 0⟩, i + 1)
  else if md = 1 then
    some (reg, .mem ⟨some (regOf rm), none, 1, sx8 (rd (i + 1)), 0⟩, i + 2)
  else
    some (reg, .mem ⟨some (regOf rm), none, 1, sx32 (leN rd (i + 1) 4), 0⟩, i + 5)

def addRip (k : Nat) : Op → Op
  | .mem m => if m.ripNext = 0 then .mem m else .mem { m with ripNext := m.ripNext + k }
  | o => o

def highByte (rex : Option Nat) : Op → Bool
  | .reg r => rex.isNone && r.idx ≥ 4 && r.idx ≤ 7
  | _ => false

def ccKnown (n : Nat) : Bool := (n ≥ 2 && n ≤ 7) || n ≥ 12

def ccOf (n : Nat) : Cc :=
  match n with
  | 4 => .e | 5 => .ne | 7 => .a | 3 => .ae
  | 2 => .b | 6 => .be | 12 => .l | 15 => .g
  | 14 => .le | _ => .ge

def isRex (b : Nat) : Bool := b ≥ 64 && b ≤ 79

def decodeOp (rd : Nat → Nat) (addr : Nat) (has66 : Bool) (rex : Option Nat) (i0 op : Nat) :
    Option (Ins × Nat) :=
  let ati := fun k => rd (addr + k)
  let wFlag := match rex with | some r => (r &&& 8) != 0 | none => false
  let rexR := match rex with | some r => (r &&& 4) != 0 | none => false
  let rexB := match rex with | some r => (r &&& 1) != 0 | none => false
  let rexX := match rex with | some r => (r &&& 2) != 0 | none => false
  let sz := if wFlag then 8 else if has66 then 2 else 4
  let dm := decodeRM ati (i0 + 1) rexR rexB rexX addr
  if has66 && ((op ≥ 0x50 && op ≤ 0x7F) || (op ≥ 0x91 && op ≤ 0x97) || (op ≥ 0xB8 && op ≤ 0xBF) ||
      op = 0xC3 || op = 0xE8 || op = 0xE9 || op = 0xEB || op = 0x0F) then none
  else if op = 0x0F then
    let op2 := ati (i0 + 1)
    if op2 = 0x05 then some (.syscall, i0 + 2)
    else if op2 = 0x18 then do
      let (_, _, ni) ← decodeRM ati (i0 + 2) rexR rexB rexX addr
      some (.hint, ni)
    else if op2 ≥ 0x80 && op2 ≤ 0x8F && ccKnown (op2 &&& 15) then
      let d := leN ati (i0 + 2) 4
      some (.jcc (ccOf (op2 &&& 15)) ((addr + i0 + 6 + sx32 d) &&& m64), i0 + 6)
    else if op2 ≥ 0x90 && op2 ≤ 0x9F && ccKnown (op2 &&& 15) then do
      let (_, rmo, ni) ← decodeRM ati (i0 + 2) rexR rexB rexX addr
      if highByte rex rmo then none else some (.setcc (ccOf (op2 &&& 15)) rmo, ni)
    else if op2 = 0xB6 || op2 = 0xB7 then do
      let (reg, src, ni) ← decodeRM ati (i0 + 2) rexR rexB rexX addr
      let sw := if op2 = 0xB6 then 1 else 2
      if sw = 1 && highByte rex src then none else some (.movzx sw (.reg (regOf reg)) src, ni)
    else none
  else if op ≥ 0x70 && op ≤ 0x7F && ccKnown (op &&& 15) then
    let d := sx8 (ati (i0 + 1))
    some (.jcc (ccOf (op &&& 15)) ((addr + i0 + 2 + d) &&& m64), i0 + 2)
  else if op ≥ 0x50 && op ≤ 0x57 then
    some (.push (.reg (regOf ((op - 0x50) ||| (if rexB then 8 else 0)))), i0 + 1)
  else if op ≥ 0x58 && op ≤ 0x5F then
    some (.pop (.reg (regOf ((op - 0x58) ||| (if rexB then 8 else 0)))), i0 + 1)
  else if op ≥ 0xB8 && op ≤ 0xBF then
    let reg := (op - 0xB8) ||| (if rexB then 8 else 0)
    if wFlag then
      let v := leN ati (i0 + 1) 8
      some (.mov 8 (.reg (regOf reg)) (.imm v), i0 + 9)
    else
      let v := leN ati (i0 + 1) 4
      some (.mov 4 (.reg (regOf reg)) (.imm v), i0 + 5)
  else if op = 0x01 || op = 0x03 then do
    let (reg, rmo, ni) ← dm
    if op = 0x01 then some (.alu .add sz rmo (.reg (regOf reg)), ni)
    else some (.alu .add sz (.reg (regOf reg)) rmo, ni)
  else if op = 0x21 || op = 0x23 then do
    let (reg, rmo, ni) ← dm
    if op = 0x21 then some (.alu .and sz rmo (.reg (regOf reg)), ni)
    else some (.alu .and sz (.reg (regOf reg)) rmo, ni)
  else if op = 0x09 || op = 0x0B then do
    let (reg, rmo, ni) ← dm
    if op = 0x09 then some (.alu .or sz rmo (.reg (regOf reg)), ni)
    else some (.alu .or sz (.reg (regOf reg)) rmo, ni)
  else if op = 0x29 || op = 0x2B then do
    let (reg, rmo, ni) ← dm
    if op = 0x29 then some (.alu .sub sz rmo (.reg (regOf reg)), ni)
    else some (.alu .sub sz (.reg (regOf reg)) rmo, ni)
  else if op = 0x39 || op = 0x3B then do
    let (reg, rmo, ni) ← dm
    if op = 0x39 then some (.alu .cmp sz rmo (.reg (regOf reg)), ni)
    else some (.alu .cmp sz (.reg (regOf reg)) rmo, ni)
  else if op = 0xC6 then do
    let (reg, rmo, ni) ← dm
    if reg &&& 7 ≠ 0 || highByte rex rmo then none else some (.mov 1 (addRip 1 rmo) (.imm (ati ni)), ni + 1)
  else if op = 0xFF then do
    let (reg, rmo, ni) ← dm
    if reg &&& 7 = 0 then some (.inc sz rmo, ni)
    else if reg &&& 7 = 1 then some (.dec sz rmo, ni)
    else if reg &&& 7 = 2 && !has66 then
      match rmo with
      | .reg r => some (.callReg r, ni)
      | _ => none
    else none
  else if op = 0x89 || op = 0x8B then do
    let (reg, rmo, ni) ← dm
    if op = 0x89 then some (.mov sz rmo (.reg (regOf reg)), ni)
    else some (.mov sz (.reg (regOf reg)) rmo, ni)
  else if op = 0x8D then do
    let (reg, rmo, ni) ← dm
    match rmo with
    | .mem m => if !wFlag then none else some (.lea (regOf reg) m, ni)
    | _ => none
  else if op = 0x88 then do
    let (reg, rmo, ni) ← dm
    if highByte rex rmo || highByte rex (.reg (regOf reg)) then none else some (.mov 1 rmo (.reg (regOf reg)), ni)
  else if op = 0x8A then do
    let (reg, rmo, ni) ← dm
    if highByte rex rmo || highByte rex (.reg (regOf reg)) then none else some (.mov 1 (.reg (regOf reg)) rmo, ni)
  else if op = 0x31 || op = 0x33 then do
    let (reg, rmo, ni) ← dm
    if op = 0x31 then some (.alu .xor sz rmo (.reg (regOf reg)), ni)
    else some (.alu .xor sz (.reg (regOf reg)) rmo, ni)
  else if op = 0x81 then do
    let (reg, rmo, ni) ← dm
    let w := if sz = 2 then 2 else 4
    let raw := leN ati ni w
    let v := if w = 2 then raw else sx32 raw
    let k := reg &&& 7
    if k = 7 then some (.alu .cmp sz (addRip w rmo) (.imm v), ni + w)
    else if k = 0 then some (.alu .add sz (addRip w rmo) (.imm v), ni + w)
    else if k = 4 then some (.alu .and sz (addRip w rmo) (.imm v), ni + w)
    else if k = 5 then some (.alu .sub sz (addRip w rmo) (.imm v), ni + w)
    else if k = 1 then some (.alu .or sz (addRip w rmo) (.imm v), ni + w)
    else if k = 6 then some (.alu .xor sz (addRip w rmo) (.imm v), ni + w)
    else none
  else if op = 0x83 then do
    let (reg, rmo, ni) ← dm
    let v := sx8 (ati ni)
    if reg &&& 7 = 7 then some (.alu .cmp sz (addRip 1 rmo) (.imm v), ni + 1)
    else if reg &&& 7 = 0 then some (.alu .add sz (addRip 1 rmo) (.imm v), ni + 1)
    else if reg &&& 7 = 4 then some (.alu .and sz (addRip 1 rmo) (.imm v), ni + 1)
    else if reg &&& 7 = 5 then some (.alu .sub sz (addRip 1 rmo) (.imm v), ni + 1)
    else if reg &&& 7 = 1 then some (.alu .or sz (addRip 1 rmo) (.imm v), ni + 1)
    else if reg &&& 7 = 6 then some (.alu .xor sz (addRip 1 rmo) (.imm v), ni + 1)
    else none
  else if op = 0x85 then do
    let (reg, rmo, ni) ← dm
    some (.test sz rmo (.reg (regOf reg)), ni)
  else if op = 0xA8 then
    some (.test 1 (.reg .rax) (.imm (ati (i0 + 1))), i0 + 2)
  else if op = 0xF6 then do
    let (reg, rmo, ni) ← dm
    if reg &&& 7 ≠ 0 || highByte rex rmo then none else some (.test 1 (addRip 1 rmo) (.imm (ati ni)), ni + 1)
  else if op = 0xD1 then do
    let (reg, rmo, ni) ← dm
    if reg &&& 7 = 4 then some (.shl sz rmo 1, ni)
    else if reg &&& 7 = 5 then some (.shr sz rmo 1, ni)
    else none
  else if op = 0xC1 then do
    let (reg, rmo, ni) ← dm
    if sz = 2 && (ati ni &&& 31) ≥ 16 then none
    else if reg &&& 7 = 4 then some (.shl sz (addRip 1 rmo) (ati ni), ni + 1)
    else if reg &&& 7 = 5 then some (.shr sz (addRip 1 rmo) (ati ni), ni + 1)
    else none
  else if op = 0xC7 then do
    let (reg, rmo, ni) ← dm
    let w := if sz = 2 then 2 else 4
    let raw := leN ati ni w
    let v := if w = 2 then raw else sx32 raw
    if reg &&& 7 ≠ 0 then none else some (.mov sz (addRip w rmo) (.imm v), ni + w)
  else if op = 0xE8 then
    let d := sx32 (leN ati (i0 + 1) 4)
    some (.call ((addr + i0 + 5 + d) &&& m64), i0 + 5)
  else if op = 0xE9 then
    let d := sx32 (leN ati (i0 + 1) 4)
    some (.jmp ((addr + i0 + 5 + d) &&& m64), i0 + 5)
  else if op = 0xEB then
    let d := sx8 (ati (i0 + 1))
    some (.jmp ((addr + i0 + 2 + d) &&& m64), i0 + 2)
  else if op = 0xC3 then
    some (.ret, i0 + 1)
  else if op = 0x6A then
    some (.push (.imm (sx8 (ati (i0 + 1)))), i0 + 2)
  else if op ≥ 0x90 && op ≤ 0x97 && op ≠ 0x90 && rex.isNone then
    some (.xchg32 .rax (regOf (op - 0x90)), i0 + 1)
  else none

def decode (rd : Nat → Nat) (addr : Nat) : Option (Ins × Nat) :=
  let b0 := rd addr
  if b0 = 0x66 then
    let b1 := rd (addr + 1)
    if isRex b1 then
      let b2 := rd (addr + 2)
      if b2 = 0x66 then
        none
      else
        decodeOp rd addr true (some (b1 - 64)) 2 b2
    else if b1 = 0x66 then
      let b2 := rd (addr + 2)
      if isRex b2 then
        decodeOp rd addr true (some (b2 - 64)) 3 (rd (addr + 3))
      else
        decodeOp rd addr true none 2 b2
    else
      decodeOp rd addr true none 1 b1
  else if isRex b0 then
    let b1 := rd (addr + 1)
    if b1 = 0x66 then
      none
    else
      decodeOp rd addr false (some (b0 - 64)) 1 b1
  else
    decodeOp rd addr false none 0 b0

end OutputCheck

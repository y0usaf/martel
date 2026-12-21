import Martel.Bits
import Martel.Compat
import Martel.Elf

namespace Martel.X86

open Martel.Elf

namespace R
def rax : UInt8 := 0
def rcx : UInt8 := 1
def rdx : UInt8 := 2
def rbx : UInt8 := 3
def rsp : UInt8 := 4
def rbp : UInt8 := 5
def rsi : UInt8 := 6
def rdi : UInt8 := 7
def r8 : UInt8 := 8
def r9 : UInt8 := 9
def r10 : UInt8 := 10
def r11 : UInt8 := 11
def r12 : UInt8 := 12
def r13 : UInt8 := 13
def r14 : UInt8 := 14
def r15 : UInt8 := 15
end R

namespace CC
def o : UInt8 := 0x0
def b : UInt8 := 0x2
def ae : UInt8 := 0x3
def e : UInt8 := 0x4
def ne : UInt8 := 0x5
def be : UInt8 := 0x6
def a : UInt8 := 0x7
def p : UInt8 := 0xa
def np : UInt8 := 0xb
def l : UInt8 := 0xc
def ge : UInt8 := 0xd
def le : UInt8 := 0xe
def g : UInt8 := 0xf
end CC

def abiGprArgs : List UInt8 := [7, 6, 2, 1, 8, 9]

inductive FixKind where
  | rt
  | func
  | ro
  | bss
  deriving DecidableEq, Repr, Inhabited

structure Fixup where
  pos : Nat
  kind : FixKind
  val : UInt32
  trail : Nat
  deriving Repr, Inhabited

structure LocalBranch where
  pos : Nat
  target : Nat
  short : Bool
  deriving Repr, Inhabited

structure FuncStat where
  fidx : Nat
  start : Nat
  size : Nat
  short : Nat
  long : Nat
  passes : Nat
  deriving Repr, Inhabited

inductive Scale where
  | s1
  | s2
  | s4
  | s8
  deriving DecidableEq, Repr, Inhabited

def Scale.bits : Scale → UInt8
  | .s1 => 0
  | .s2 => 1
  | .s4 => 2
  | .s8 => 3

def Scale.ofNat? : Nat → Option Scale
  | 1 => some .s1
  | 2 => some .s2
  | 4 => some .s4
  | 8 => some .s8
  | _ => none

structure Mem where
  base : UInt8
  index : Option UInt8 := none
  scale : Scale := .s1
  disp : Int := 0
  deriving Repr, Inhabited

def Mem.at (b : UInt8) (d : Int := 0) : Mem := { base := b, disp := d }

def Mem.idx (b i : UInt8) (s : Scale := .s1) (d : Int := 0) : Mem :=
  { base := b, index := some i, scale := s, disp := d }

def Mem.idxReg (m : Mem) : UInt8 := m.index.getD 0

def Mem.idxHigh (m : Mem) : Bool := m.index.any (· ≥ 8)

structure Asm where
  code : ByteBuf
  base : Nat
  rtLabels : Array (Option Nat)
  funcLabels : Array (Option Nat)
  fixups : Array Fixup
  localLabels : Array (Option Nat)
  localBranches : Array LocalBranch
  longBranches : Array Bool
  stats : Array FuncStat
  retSites : Array (Nat × Nat) := #[]

def Asm.new (nRt nFuncs : Nat) (cap : Nat := 4096) : Asm :=
  { code := ByteBuf.withCap cap
    base := 0
    rtLabels := arrReplicate nRt none
    funcLabels := arrReplicate nFuncs none
    fixups := Array.emptyWithCapacity (nFuncs * 3 + 64)
    localLabels := #[]
    localBranches := #[]
    longBranches := #[]
    stats := #[] }

abbrev AsmM := EStateM String Asm

def AsmM.exec (m : AsmM α) (a : Asm) : Except String (α × Asm) :=
  match m.run a with
  | .ok v s => .ok (v, s)
  | .error e _ => .error e

def toU8 (v : Int) : UInt8 := (v.emod 256).toNat.toUInt8
def toU16 (v : Int) : UInt16 := (v.emod 65536).toNat.toUInt16
def toU32 (v : Int) : UInt32 := (v.emod 4294967296).toNat.toUInt32
def toU64 (v : Int) : UInt64 := (v.emod 18446744073709551616).toNat.toUInt64

def fitsI8 (v : Int) : Bool := decide (-128 ≤ v ∧ v ≤ 127)
def fitsI32 (v : Int) : Bool := decide (-2147483648 ≤ v ∧ v ≤ 2147483647)

def flag (c : Bool) (v : UInt8) : UInt8 := if c then v else 0

def here : AsmM Nat := do
  let a ← get
  return a.base + a.code.size

def emit (b : UInt8) : AsmM Unit := modify fun a => { a with code := a.code.push b }

def emitList (bs : List UInt8) : AsmM Unit := modify fun a => { a with code := a.code.pushList bs }

def emit2 (x y : UInt8) : AsmM Unit := modify fun a => { a with code := ⟨a.code.data.push x |>.push y⟩ }

def emitBytes (bs : ByteArray) : AsmM Unit := modify fun a => { a with code := a.code.pushBytes bs }

def emitU16 (v : UInt16) : AsmM Unit := modify fun a => { a with code := a.code.pushU16 v }

def emitU32 (v : UInt32) : AsmM Unit := modify fun a => { a with code := a.code.pushU32 v }

def emitU64 (v : UInt64) : AsmM Unit := do
  emitU32 v.toUInt32
  emitU32 (v >>> 32).toUInt32

def emitI32 (v : Int) : AsmM Unit := emitU32 (toU32 v)

def patch8 (p : Nat) (b : UInt8) : AsmM Unit :=
  modify fun a => { a with code := ⟨aset a.code.data (p - a.base) b⟩ }

def patchOr8 (p : Nat) (b : UInt8) : AsmM Unit :=
  modify fun a =>
    let i := p - a.base
    { a with code := ⟨amod a.code.data i (· ||| b)⟩ }

def patch32 (p : Nat) (v : UInt32) : AsmM Unit := do
  patch8 p v.toUInt8
  patch8 (p + 1) (v >>> 8).toUInt8
  patch8 (p + 2) (v >>> 16).toUInt8
  patch8 (p + 3) (v >>> 24).toUInt8

def alignTo (n : Nat) : AsmM Unit := do
  let r := (← here) % n
  if r != 0 then emitList (List.replicate (n - r) 0x90)

def label (id : Nat) : AsmM Unit := do
  let p ← here
  let ok ← modifyGet fun a =>
    if id < a.rtLabels.size then (true, { a with rtLabels := aset a.rtLabels id (some p) }) else (false, a)
  if !ok then throw s!"runtime label #{id} out of range"

def addFixup (kind : FixKind) (val : UInt32) (trail : Nat := 0) : AsmM Unit := do
  let p ← here
  modify fun a => { a with fixups := a.fixups.push { pos := p, kind, val, trail } }

def rex (w : Bool) (r x b : UInt8) : AsmM Unit := do
  let byte := 0x40 ||| flag w 8 ||| flag (r ≥ 8) 4 ||| flag (x ≥ 8) 2 ||| flag (b ≥ 8) 1
  if byte != 0x40 || w then emit byte

def rexForce (w : Bool) (r x b : UInt8) : AsmM Unit :=
  emit (0x40 ||| flag w 8 ||| flag (r ≥ 8) 4 ||| flag (x ≥ 8) 2 ||| flag (b ≥ 8) 1)

def modrmReg (reg rm : UInt8) : AsmM Unit := emit ((0xc0 : UInt8) ||| ((reg &&& 7) <<< 3) ||| (rm &&& 7))

def modrmMem (reg : UInt8) (m : Mem) (dispScale : Int := 1) : AsmM Unit := do
  let r := reg &&& 7
  let b := m.base &&& 7
  let (md, dlen) : UInt8 × Nat :=
    if m.disp == 0 && b != 5 then (0, 0)
    else if m.disp % dispScale == 0 && fitsI8 (m.disp / dispScale) then (1, 1)
    else (2, 4)
  match m.index with
  | some idx => emit2 ((md <<< 6) ||| (r <<< 3) ||| 4) ((m.scale.bits <<< 6) ||| ((idx &&& 7) <<< 3) ||| b)
  | none =>
    if b == 4 then emit2 ((md <<< 6) ||| (r <<< 3) ||| 4) 0x24
    else emit ((md <<< 6) ||| (r <<< 3) ||| b)
  if dlen == 1 then emit (toU8 (m.disp / dispScale))
  else if dlen == 4 then emitI32 m.disp

def evexRR (mm pp w ll reg vvvv rm op : UInt8) : AsmM Unit := do
  emitList
    [ 0x62
    , flag (reg &&& 8 == 0) 0x80 ||| flag (rm &&& 16 == 0) 0x40 ||| flag (rm &&& 8 == 0) 0x20 |||
        flag (reg &&& 16 == 0) 0x10 ||| (mm &&& 3)
    , ((w &&& 1) <<< 7) ||| (((u8Not vvvv) &&& 0xf) <<< 3) ||| 4 ||| (pp &&& 3)
    , ((ll &&& 3) <<< 5) ||| flag (vvvv &&& 16 == 0) 8
    , op ]
  modrmReg reg rm

def evexRRK (mm pp w ll reg vvvv rm aaa op : UInt8) : AsmM Unit := do
  let s ← here
  evexRR mm pp w ll reg vvvv rm op
  patchOr8 (s + 3) (aaa &&& 7)

def evexMem (mm pp w ll : UInt8) (bcst : Bool) (reg vvvv : UInt8) (m : Mem) (dispScale : Int)
    (op : UInt8) : AsmM Unit := do
  let idx := m.idxReg
  emitList
    [ 0x62
    , flag (reg &&& 8 == 0) 0x80 ||| flag (idx &&& 8 == 0) 0x40 ||| flag (m.base &&& 8 == 0) 0x20 |||
        flag (reg &&& 16 == 0) 0x10 ||| (mm &&& 3)
    , ((w &&& 1) <<< 7) ||| (((u8Not vvvv) &&& 0xf) <<< 3) ||| 4 ||| (pp &&& 3)
    , ((ll &&& 3) <<< 5) ||| flag bcst 0x10 ||| flag (vvvv &&& 16 == 0) 8
    , op ]
  modrmMem reg m dispScale

def evexMemK (mm pp w ll reg vvvv : UInt8) (m : Mem) (dispScale : Int) (k op : UInt8) : AsmM Unit := do
  let s ← here
  evexMem mm pp w ll false reg vvvv m dispScale op
  patchOr8 (s + 3) (k &&& 7)

def push (r : UInt8) : AsmM Unit := do
  if r ≥ 8 then emit 0x41
  emit (0x50 + (r &&& 7))

def pop (r : UInt8) : AsmM Unit := do
  if r ≥ 8 then emit 0x41
  emit (0x58 + (r &&& 7))

def ret : AsmM Unit := emit 0xc3

def syscall : AsmM Unit := emitList [0x0f, 0x05]

def cqo : AsmM Unit := emitList [0x48, 0x99]

def xchgEaxEdi : AsmM Unit := emit 0x97

def zeroEdx : AsmM Unit := emitList [0x31, 0xd2]

def movRR (d s : UInt8) : AsmM Unit := do
  if d != s then
    rex true s 0 d
    emit 0x89
    modrmReg s d

def movRR32 (d s : UInt8) : AsmM Unit := do
  rex false s 0 d
  emit 0x89
  modrmReg s d

def bswap32 (d : UInt8) : AsmM Unit := do
  rex false 0 0 d
  emit2 0x0f (0xc8 ||| (d &&& 7))

def movImm64 (d : UInt8) (v : Int) : AsmM Unit := do
  if v == 0 then
    if d ≥ 8 then rex false d 0 d
    emit 0x31
    modrmReg d d
  else if d != 4 && fitsI8 v then
    emit 0x6a
    emit (toU8 v)
    if d ≥ 8 then emit 0x41
    emit (0x58 + (d &&& 7))
  else if v > 0 && v ≤ 4294967295 then
    if d ≥ 8 then emit 0x41
    emit (0xb8 + (d &&& 7))
    emitU32 (toU32 v)
  else if fitsI32 v then
    rex true 0 0 d
    emit 0xc7
    modrmReg 0 d
    emitI32 v
  else
    rex true 0 0 d
    emit (0xb8 + (d &&& 7))
    emitU64 (toU64 v)

def aluRR (op d s : UInt8) : AsmM Unit := do
  rex true s 0 d
  emit op
  modrmReg s d

def addRR (d s : UInt8) : AsmM Unit := aluRR 0x01 d s
def orRR (d s : UInt8) : AsmM Unit := aluRR 0x09 d s
def andRR (d s : UInt8) : AsmM Unit := aluRR 0x21 d s
def subRR (d s : UInt8) : AsmM Unit := aluRR 0x29 d s
def xorRR (d s : UInt8) : AsmM Unit := aluRR 0x31 d s
def cmpRR (a b : UInt8) : AsmM Unit := aluRR 0x39 a b
def testRR (a b : UInt8) : AsmM Unit := aluRR 0x85 a b

def imulRR (d s : UInt8) : AsmM Unit := do
  rex true d 0 s
  emitList [0x0f, 0xaf]
  modrmReg d s

def imulRRI (d s : UInt8) (imm : Int) : AsmM Unit := do
  rex true d 0 s
  if fitsI8 imm then
    emit 0x6b
    modrmReg d s
    emit (toU8 imm)
  else
    emit 0x69
    modrmReg d s
    emitI32 imm

def aluRI (ext d : UInt8) (imm : Int) : AsmM Unit := do
  rex true 0 0 d
  if fitsI8 imm then
    emit 0x83
    modrmReg ext d
    emit (toU8 imm)
  else
    emit 0x81
    modrmReg ext d
    emitI32 imm

def orRI (d : UInt8) (imm : Int) : AsmM Unit := aluRI 1 d imm
def xorRI (d : UInt8) (imm : Int) : AsmM Unit := aluRI 6 d imm

def addMI (m : Mem) (imm : Int) : AsmM Unit := do
  if imm != 0 then
    rex true 0 0 m.base
    if fitsI8 imm then
      emit 0x83
      modrmMem 0 m
      emit (toU8 imm)
    else
      emit 0x81
      modrmMem 0 m
      emitI32 imm

def addRI (d : UInt8) (imm : Int) : AsmM Unit := do
  if imm == 1 || imm == -1 then
    rex true 0 0 d
    emit 0xff
    modrmReg (flag (imm < 0) 1) d
  else if imm != 0 then aluRI 0 d imm

def subRI (d : UInt8) (imm : Int) : AsmM Unit := do
  if imm == 1 then
    rex true 0 0 d
    emit 0xff
    modrmReg 1 d
  else if imm != 0 then aluRI 5 d imm

def cmpRI (a : UInt8) (imm : Int) : AsmM Unit :=
  if imm == 0 then testRR a a else aluRI 7 a imm

def andRI (d : UInt8) (imm : Int) : AsmM Unit := do
  if imm ≥ 0 then
    if d ≥ 8 then rex false 0 0 d
    if imm ≤ 127 then
      emit 0x83
      modrmReg 4 d
      emit (toU8 imm)
    else if d == 0 then
      emit 0x25
      emitI32 imm
    else
      emit 0x81
      modrmReg 4 d
      emitI32 imm
  else aluRI 4 d imm

def movzxRR (op2 d s : UInt8) : AsmM Unit := do
  if d ≥ 8 || (op2 == 0xb6 && s ≥ 4) || s ≥ 8 then rexForce false d 0 s
  emit2 0x0f op2
  modrmReg d s

def movsxRR (op2 d s : UInt8) : AsmM Unit := do
  rex true d 0 s
  emit2 0x0f op2
  modrmReg d s

def movsxdRR (d s : UInt8) : AsmM Unit := do
  rex true d 0 s
  emit 0x63
  modrmReg d s

def testRI (a : UInt8) (imm : Int) : AsmM Unit := do
  if 0 ≤ imm && imm ≤ 0xff then
    if a == 0 then emit2 0xa8 (toU8 imm)
    else
      if a ≥ 4 then rexForce false 0 0 a
      emit 0xf6
      modrmReg 0 a
      emit (toU8 imm)
  else
    if imm < 0 then rex true 0 0 a
    else if a ≥ 8 then rex false 0 0 a
    if a == 0 then emit 0xa9
    else
      emit 0xf7
      modrmReg 0 a
    emitI32 imm

def shiftRI (ext d imm : UInt8) : AsmM Unit := do
  rex true 0 0 d
  if imm == 1 then
    emit 0xd1
    modrmReg ext d
  else
    emit 0xc1
    modrmReg ext d
    emit imm

def shlRI (d imm : UInt8) : AsmM Unit := shiftRI 4 d imm
def shrRI (d imm : UInt8) : AsmM Unit := shiftRI 5 d imm
def sarRI (d imm : UInt8) : AsmM Unit := shiftRI 7 d imm

def unaryR (op ext r : UInt8) : AsmM Unit := do
  rex true 0 0 r
  emit op
  modrmReg ext r

def shiftCL (ext r : UInt8) : AsmM Unit := unaryR 0xd3 ext r
def notR (r : UInt8) : AsmM Unit := unaryR 0xf7 2 r
def negR (r : UInt8) : AsmM Unit := unaryR 0xf7 3 r
def divR (r : UInt8) : AsmM Unit := unaryR 0xf7 6 r
def idivR (r : UInt8) : AsmM Unit := unaryR 0xf7 7 r

def unaryM (op ext : UInt8) (m : Mem) : AsmM Unit := do
  rex true 0 m.idxReg m.base
  emit op
  modrmMem ext m

def divM (m : Mem) : AsmM Unit := unaryM 0xf7 6 m
def idivM (m : Mem) : AsmM Unit := unaryM 0xf7 7 m

def not32 (d : UInt8) : AsmM Unit := do
  rex false 0 0 d
  emit 0xf7
  modrmReg 2 d

def ror32RI (d imm : UInt8) : AsmM Unit := do
  rex false 0 0 d
  emit 0xc1
  modrmReg 1 d
  emit imm

def btrRI (d imm : UInt8) : AsmM Unit := do
  rex true 0 0 d
  emitList [0x0f, 0xba]
  modrmReg 6 d
  emit imm

def setcc (cc d : UInt8) : AsmM Unit := do
  if d ≥ 4 then rexForce false 0 0 d
  emit2 0x0f (0x90 + cc)
  modrmReg 0 d
  movzxRR 0xb6 d d

def cmovRR (cc d s : UInt8) : AsmM Unit := do
  rex true d 0 s
  emit2 0x0f (0x40 + cc)
  modrmReg d s

def memOp (w : Bool) (ops : List UInt8) (reg : UInt8) (m : Mem) : AsmM Unit := do
  rex w reg m.idxReg m.base
  emitList ops
  modrmMem reg m

def movRM64 (d : UInt8) (m : Mem) : AsmM Unit := memOp true [0x8b] d m
def movMR64 (m : Mem) (s : UInt8) : AsmM Unit := memOp true [0x89] s m
def leaM (d : UInt8) (m : Mem) : AsmM Unit := memOp true [0x8d] d m

def loadU8 (d : UInt8) (m : Mem) : AsmM Unit := memOp false [0x0f, 0xb6] d m
def loadU16 (d : UInt8) (m : Mem) : AsmM Unit := memOp false [0x0f, 0xb7] d m
def loadU32 (d : UInt8) (m : Mem) : AsmM Unit := memOp false [0x8b] d m
def loadI8 (d : UInt8) (m : Mem) : AsmM Unit := memOp true [0x0f, 0xbe] d m
def loadI16 (d : UInt8) (m : Mem) : AsmM Unit := memOp true [0x0f, 0xbf] d m
def loadI32 (d : UInt8) (m : Mem) : AsmM Unit := memOp true [0x63] d m

def loadU32Be (d : UInt8) (m : Mem) : AsmM Unit := do
  loadU32 d m
  bswap32 d

def byteRegOp (op : UInt8) (m : Mem) (s : UInt8) : AsmM Unit := do
  if s ≥ 4 || m.base ≥ 8 || m.idxHigh then rexForce false s m.idxReg m.base
  emit op
  modrmMem s m

def movMR8 (m : Mem) (s : UInt8) : AsmM Unit := byteRegOp 0x88 m s
def orMR8 (m : Mem) (s : UInt8) : AsmM Unit := byteRegOp 0x08 m s

def storeU8 (m : Mem) (s : UInt8) : AsmM Unit := movMR8 m s

def storeU16 (m : Mem) (s : UInt8) : AsmM Unit := do
  emit 0x66
  memOp false [0x89] s m

def storeU32 (m : Mem) (s : UInt8) : AsmM Unit := memOp false [0x89] s m

def storeImm8 (m : Mem) (imm : Int) : AsmM Unit := do
  memOp false [0xc6] 0 m
  emit (toU8 imm)

def storeImm16 (m : Mem) (imm : Int) : AsmM Unit := do
  emit 0x66
  memOp false [0xc7] 0 m
  emitU16 (toU16 imm)

def storeImm32 (m : Mem) (imm : Int) : AsmM Unit := do
  memOp false [0xc7] 0 m
  emitI32 imm

def storeImm64 (m : Mem) (imm : Int) : AsmM Unit := do
  memOp true [0xc7] 0 m
  emitI32 imm

def leaNoBase (d index : UInt8) (scale : Scale) (disp : Int) : AsmM Unit := do
  rex true d index 0
  emitList [0x8d, ((d &&& 7) <<< 3) ||| 4, (scale.bits <<< 6) ||| ((index &&& 7) <<< 3) ||| 5]
  emitI32 disp

def memRip (w : Bool) (ops : List UInt8) (reg : UInt8) (kind : FixKind) (val : UInt32)
    (trail : Nat := 0) : AsmM Unit := do
  rex w reg 0 0
  emitList ops
  emit (((reg &&& 7) <<< 3) ||| 5)
  addFixup kind val trail
  emitI32 0

def leaRip (d : UInt8) (kind : FixKind) (val : UInt32) : AsmM Unit := memRip true [0x8d] d kind val

def leaFunc (d : UInt8) (id : UInt32) : AsmM Unit := leaRip d .func id
def leaRodata (d : UInt8) (off : UInt32) : AsmM Unit := leaRip d .ro off
def leaBss (d : UInt8) (off : UInt32) : AsmM Unit := leaRip d .bss off

def cmpRipI8 (w : Bool) (kind : FixKind) (val : UInt32) (imm : Int) : AsmM Unit := do
  memRip w [0x83] 7 kind val 1
  emit (toU8 imm)

def emitRel32 (ops : List UInt8) (kind : FixKind) (val : UInt32) : AsmM Unit := do
  emitList ops
  addFixup kind val
  emitI32 0

def jcc (cc : UInt8) (l : UInt32) : AsmM Unit := emitRel32 [0x0f, 0x80 + cc] .rt l
def jmpLabel (l : UInt32) : AsmM Unit := emitRel32 [0xe9] .rt l
def callLabel (l : UInt32) : AsmM Unit := emitRel32 [0xe8] .rt l
def callFunc (id : UInt32) : AsmM Unit := emitRel32 [0xe8] .func id
def jmpFunc (id : UInt32) : AsmM Unit := emitRel32 [0xe9] .func id

def callR (r : UInt8) : AsmM Unit := do
  if r ≥ 8 then emit 0x41
  emit 0xff
  modrmReg 2 r

def jmpBack (target : Nat) : AsmM Unit := do
  let p ← here
  let rel8 : Int := (target : Int) - (p + 2)
  if fitsI8 rel8 then emit2 0xeb (toU8 rel8)
  else
    emit 0xe9
    emitI32 ((target : Int) - (p + 5))

def lockXaddMem (s : UInt8) (m : Mem) : AsmM Unit := do
  emit 0xf0
  rex true s m.idxReg m.base
  emitList [0x0f, 0xc1]
  modrmMem s m

def lockCmpxchgMem (s : UInt8) (m : Mem) : AsmM Unit := do
  emit 0xf0
  rex true s m.idxReg m.base
  emitList [0x0f, 0xb1]
  modrmMem s m

def localLabel (id : Nat) : AsmM Unit := do
  let p ← here
  modify fun a =>
    let ls := if id < a.localLabels.size then a.localLabels
      else a.localLabels ++ arrReplicate (id + 1 - a.localLabels.size) none
    { a with localLabels := aset ls id (some p) }

def branchLocal (shortOp : UInt8) (longOps : List UInt8) (target : Nat) : AsmM Unit := do
  let a ← get
  let isShort := !(a.longBranches.getD a.localBranches.size false)
  if isShort then emit shortOp else emitList longOps
  let p ← here
  if isShort then emit 0 else emitU32 0
  modify fun a => { a with localBranches := a.localBranches.push { pos := p, target, short := isShort } }

def jmpLocal (target : Nat) : AsmM Unit := branchLocal 0xeb [0xe9] target
def jccLocal (cc : UInt8) (target : Nat) : AsmM Unit := branchLocal (0x70 + cc) [0x0f, 0x80 + cc] target

def patchLocal (fidx : Nat) : AsmM Bool := do
  let a ← get
  let branches := a.localBranches
  let labels := a.localLabels
  let mut longs := a.longBranches
  if longs.size < branches.size then
    longs := longs ++ arrReplicate (branches.size - longs.size) false
  let mut ovf := false
  let mut i := 0
  for b in branches do
    let tgt ← match labels[b.target]? with
      | some (some t) => pure t
      | _ => throw s!"unresolved local label L_{fidx}_{b.target}"
    let rel : Int := (tgt : Int) - (b.pos + if b.short then 1 else 4)
    if b.short then
      if fitsI8 rel then patch8 b.pos (toU8 rel)
      else
        longs := aset longs i true
        ovf := true
    else
      if !fitsI32 rel then throw "rel32 overflow"
      patch32 b.pos (toU32 rel)
    i := i + 1
  modify fun s => { s with longBranches := longs }
  return ovf

def recordRet (p len : Nat) : AsmM Unit :=
  modify fun a => { a with retSites := a.retSites.push (p, len) }

structure RItem where
  start : Nat
  len1 : Nat
  br : Bool
  op : UInt8
  target : Nat
  deriving Inhabited

def mergeItems (brs : Array LocalBranch) (fn : Array UInt8) (fnStart : Nat) (rets : Array (Nat × Nat))
    (i j : Nat) (out : Array RItem) : Array RItem :=
  if hi : i < brs.size then
    let b := brs[i]
    let bi : RItem := { start := b.pos - 1, len1 := 2, br := true, op := arrGetD fn (b.pos - 1 - fnStart) 0,
                        target := b.target }
    if hj : j < rets.size then
      let r := rets[j]
      if r.1 < bi.start then
        mergeItems brs fn fnStart rets i (j + 1) (out.push { start := r.1, len1 := r.2, br := false, op := 0, target := 0 })
      else mergeItems brs fn fnStart rets (i + 1) j (out.push bi)
    else mergeItems brs fn fnStart rets (i + 1) j (out.push bi)
  else if hj : j < rets.size then
    let r := rets[j]
    mergeItems brs fn fnStart rets i (j + 1) (out.push { start := r.1, len1 := r.2, br := false, op := 0, target := 0 })
  else out
  termination_by (brs.size - i) + (rets.size - j)

def simGo (items : Array RItem) (longs : Array Bool) (eLen : Nat) (i k prevOldEnd prevNewEnd epi : Nat)
    (hasEpi : Bool) (starts lens : Array Nat) (kinds : Array UInt8) (eps : Array Nat) :
    Array Nat × Array Nat × Array UInt8 × Array Nat :=
  if h : i < items.size then
    let it := items[i]
    let p := prevNewEnd + (it.start - prevOldEnd)
    let oe := it.start + it.len1
    if it.br then
      let lg := arrGetD longs k false
      let len := if lg then (if it.op == 0xeb then 5 else 6) else 2
      simGo items longs eLen (i + 1) (k + 1) oe (p + len) epi hasEpi (starts.push p) (lens.push len)
        (kinds.push (if lg then 1 else 0)) (eps.push 0)
    else if hasEpi && eLen > 2 && p + 2 - epi ≤ 128 then
      simGo items longs eLen (i + 1) k oe (p + 2) epi hasEpi (starts.push p) (lens.push 2) (kinds.push 2) (eps.push epi)
    else if hasEpi && eLen > 5 then
      simGo items longs eLen (i + 1) k oe (p + 5) epi hasEpi (starts.push p) (lens.push 5) (kinds.push 3) (eps.push epi)
    else
      simGo items longs eLen (i + 1) k oe (p + eLen) p true (starts.push p) (lens.push eLen) (kinds.push 4) (eps.push p)
  else (starts, lens, kinds, eps)
  termination_by items.size - i

def countBelow (items : Array RItem) (q lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if (arrGetD items mid default).start < q then countBelow items q (mid + 1) hi fuel
      else countBelow items q lo mid fuel
    else lo

@[inline] def mapPos (items : Array RItem) (starts lens : Array Nat) (q : Nat) : Nat :=
  let c := countBelow items q 0 items.size 64
  if c == 0 then q
  else
    let it := arrGetD items (c - 1) default
    arrGetD starts (c - 1) 0 + arrGetD lens (c - 1) 0 + (q - (it.start + it.len1))

def checkGo (fidx : Nat) (items : Array RItem) (brIdx : Array Nat) (labels : Array (Option Nat))
    (starts lens : Array Nat) (k : Nat) (longs : Array Bool) (ovf : Bool) (rels : Array Int) :
    Except String (Array Bool × Bool × Array Int) :=
  if h : k < brIdx.size then
    let ii := brIdx[k]
    let it := arrGetD items ii default
    let short := !arrGetD longs k false
    let relPos := arrGetD starts ii 0 + (if short then 1 else if it.op == 0xeb then 1 else 2)
    match labels[it.target]? with
    | some (some t) =>
      let tgt := mapPos items starts lens t
      let rel : Int := (tgt : Int) - (relPos + if short then 1 else 4)
      if short then
        if fitsI8 rel then checkGo fidx items brIdx labels starts lens (k + 1) longs ovf (rels.push rel)
        else checkGo fidx items brIdx labels starts lens (k + 1) (aset longs k true) true (rels.push rel)
      else if !fitsI32 rel then .error "rel32 overflow"
      else checkGo fidx items brIdx labels starts lens (k + 1) longs ovf (rels.push rel)
    | _ => .error s!"unresolved local label L_{fidx}_{it.target}"
  else .ok (longs, ovf, rels)
  termination_by brIdx.size - k

def copySeg (src : Array UInt8) (i stop : Nat) (out : Array UInt8) : Array UInt8 :=
  if h : i < stop then
    if h2 : i < src.size then copySeg src (i + 1) stop (out.push src[i]) else out
  else out
  termination_by stop - i

@[inline] def pushU32LE (out : Array UInt8) (v : UInt32) : Array UInt8 :=
  out.push v.toUInt8 |>.push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8

def genGo (fn : Array UInt8) (fnStart : Nat) (items : Array RItem) (starts lens : Array Nat) (kinds : Array UInt8)
    (eps : Array Nat) (rels : Array Int) (eBytes : Array UInt8) (i k prevOldEnd : Nat) (out : Array UInt8) :
    Array UInt8 :=
  if h : i < items.size then
    let it := items[i]
    let out := copySeg fn (prevOldEnd - fnStart) (it.start - fnStart) out
    let p := arrGetD starts i 0
    let kind := arrGetD kinds i 0
    let oe := it.start + it.len1
    if it.br then
      let rel := arrGetD rels k 0
      let out := if kind == 0 then (out.push it.op).push (toU8 rel)
        else if it.op == 0xeb then pushU32LE (out.push 0xe9) (toU32 rel)
        else pushU32LE ((out.push 0x0f).push (it.op + 0x10)) (toU32 rel)
      genGo fn fnStart items starts lens kinds eps rels eBytes (i + 1) (k + 1) oe out
    else
      let ep := arrGetD eps i 0
      let out := if kind == 2 then (out.push 0xeb).push (toU8 ((ep : Int) - (p + 2)))
        else if kind == 3 then pushU32LE (out.push 0xe9) (toU32 ((ep : Int) - (p + 5)))
        else copySeg eBytes 0 eBytes.size out
      genGo fn fnStart items starts lens kinds eps rels eBytes (i + 1) k oe out
  else copySeg fn (prevOldEnd - fnStart) fn.size out
  termination_by items.size - i

def lensMatch (items : Array RItem) (lens : Array Nat) (i : Nat) : Bool :=
  if h : i < items.size then
    if items[i].len1 == arrGetD lens i 0 then lensMatch items lens (i + 1) else false
  else true
  termination_by items.size - i

def relaxSim (fidx : Nat) (items : Array RItem) (brIdx : Array Nat) (labels : Array (Option Nat)) (eLen fnStart : Nat)
    (longs : Array Bool) (passes : Nat) :
    Nat → Except String (Array Bool × Nat × Array Nat × Array Nat × Array UInt8 × Array Nat × Array Int)
  | 0 => .error s!"branch relaxation of fn #{fidx} did not converge"
  | fuel + 1 =>
    let (starts, lens, kinds, eps) := simGo items longs eLen 0 0 fnStart fnStart 0 false #[] #[] #[] #[]
    match checkGo fidx items brIdx labels starts lens 0 longs false #[] with
    | .error e => .error e
    | .ok (longs', ovf, rels) =>
      if ovf then relaxSim fidx items brIdx labels eLen fnStart longs' (passes + 1) fuel
      else .ok (longs', passes, starts, lens, kinds, eps, rels)

def fixShift (items : Array RItem) (starts lens : Array Nat) (k n : Nat) (fx : Array Fixup) : Array Fixup :=
  if h : k < n then
    let f := arrGetD fx k default
    fixShift items starts lens (k + 1) n (aset fx k { f with pos := mapPos items starts lens f.pos })
  else fx
  termination_by n - k

def popTo (d : Array UInt8) (n : Nat) : Nat → Array UInt8
  | 0 => d
  | fuel + 1 => if n < d.size then popTo d.pop n fuel else d

def relaxVirtual (fidx start fstart : Nat) (a : Asm) : Option (Except String Nat) × Asm :=
  match a with
  | ⟨code, base, rtLabels, funcLabels, fixups, localLabels, localBranches, longBranches, stats, retSites⟩ =>
    let fnOff := start - base
    let fn := code.data.extract fnOff code.data.size
    let items := mergeItems localBranches fn start retSites 0 0 #[]
    let firstRet := items.find? (fun it => !it.br)
    let eLen := match firstRet with
      | some it => it.len1
      | none => 0
    let eBytes := match firstRet with
      | some it => fn.extract (it.start - start) (it.start - start + it.len1)
      | none => #[]
    let (_, lens0, _, _) := simGo items #[] eLen 0 0 start start 0 false #[] #[] #[] #[]
    let brIdx := (arrZipIdx items).foldl (fun acc (it, i) => if it.br then acc.push i else acc) #[]
    if !lensMatch items lens0 0 || brIdx.size != localBranches.size then
      (none, ⟨code, base, rtLabels, funcLabels, fixups, localLabels, localBranches, longBranches, stats, retSites⟩)
    else
      match relaxSim fidx items brIdx localLabels eLen start longBranches 2 (localBranches.size + 1) with
      | .error e =>
        (some (.error e), ⟨code, base, rtLabels, funcLabels, fixups, localLabels, localBranches, longBranches, stats, retSites⟩)
      | .ok (longs, passes, starts, lens, kinds, eps, rels) =>
        let out := genGo fn start items starts lens kinds eps rels eBytes 0 0 start (popTo code.data fnOff code.data.size)
        let fixups := fixShift items starts lens fstart fixups.size fixups
        let lbs := (arrZipIdx localBranches).foldl (fun acc (b, k) =>
          acc.push { b with short := !arrGetD longs k false }) (Array.mkEmpty localBranches.size)
        (some (.ok passes), ⟨⟨out⟩, base, rtLabels, funcLabels, fixups, localLabels, lbs, longs, stats, retSites⟩)

def resetPass (fstart : Nat) : AsmM Unit :=
  modify fun a =>
    { a with code := ByteBuf.withCap a.code.size, fixups := a.fixups.shrink fstart,
             localLabels := #[], localBranches := #[] }

def truncBuf (b : ByteBuf) (n : Nat) : ByteBuf := Id.run do
  let mut d := b.data
  for _ in [n:d.size] do
    d := d.pop
  return ⟨d⟩

def resetPassTo (start fstart : Nat) : AsmM Unit :=
  modify fun a =>
    { a with code := truncBuf a.code (start - a.base), fixups := a.fixups.shrink fstart,
             localLabels := #[], localBranches := #[] }

def relaxLoop (fidx fstart : Nat) (body : AsmM Unit) : Nat → Nat → AsmM Nat
  | 0, _ => throw s!"branch relaxation of fn #{fidx} did not converge"
  | fuel + 1, passes => do
    resetPass fstart
    body
    if ← patchLocal fidx then relaxLoop fidx fstart body fuel (passes + 1)
    else return passes

def emitFunc (fidx : Nat) (body : AsmM Unit) : AsmM Unit := do
  let (outer, start, fstart, ok) ← modifyGet fun a =>
    if fidx ≥ a.funcLabels.size then ((ByteBuf.empty, 0, 0, false), a) else
    let outer := a.code
    let start := a.base + outer.size
    ((outer, start, a.fixups.size, true),
      { a with code := ByteBuf.withCap 256, base := start,
               funcLabels := aset a.funcLabels fidx (some start), longBranches := #[],
               localLabels := #[], localBranches := #[] })
  if !ok then throw s!"fn #{fidx} out of range"
  body
  let passes ← if ← patchLocal fidx then
      relaxLoop fidx fstart body ((← get).localBranches.size + 1) 2
    else pure 1
  modify fun s =>
    let nShort := (s.localBranches.filter (·.short)).size
    let st : FuncStat :=
      { fidx, start, size := s.code.size, short := nShort, long := s.localBranches.size - nShort, passes }
    { s with code := outer.appendBuf s.code, base := 0, stats := s.stats.push st,
             localLabels := #[], localBranches := #[], longBranches := #[] }

def vmovupsZmmRR (d s : UInt8) : AsmM Unit := do
  if d != s then evexRR 1 0 0 2 d 0 s 0x10

def vmovupsZmmLoad (dst : UInt8) (m : Mem) : AsmM Unit := evexMem 1 0 0 2 false dst 0 m 64 0x10
def vmovupsZmmStore (m : Mem) (src : UInt8) : AsmM Unit := evexMem 1 0 0 2 false src 0 m 64 0x11
def vmovdqu64Load (dst : UInt8) (m : Mem) : AsmM Unit := evexMem 1 2 1 2 false dst 0 m 64 0x6f
def vmovdqu64Store (m : Mem) (src : UInt8) : AsmM Unit := evexMem 1 2 1 2 false src 0 m 64 0x7f
def vbroadcastssLoad (dst : UInt8) (m : Mem) : AsmM Unit := evexMem 2 1 0 2 false dst 0 m 4 0x18
def vpbroadcastdLoad (dst : UInt8) (m : Mem) : AsmM Unit := evexMem 2 1 0 2 false dst 0 m 4 0x58
def vpbroadcastbZG (dst gpr : UInt8) : AsmM Unit := evexRR 2 1 0 2 dst 0 gpr 0x7a
def vpbroadcastdZG (dst gpr : UInt8) : AsmM Unit := evexRR 2 1 0 2 dst 0 gpr 0x7c
def vpcmpeqbK (k a b : UInt8) : AsmM Unit := evexRR 1 1 0 2 k a b 0x74

def kmovqGprK (gpr k : UInt8) : AsmM Unit := do
  emitList [0xc4, if gpr ≥ 8 then 0x61 else 0xe1, 0xfb, 0x93]
  modrmReg gpr k

def kmovqKGpr (k gpr : UInt8) : AsmM Unit := do
  emitList [0xc4, if gpr ≥ 8 then 0xc1 else 0xe1, 0xfb, 0x92]
  modrmReg k gpr

def bitcntRR (op d s : UInt8) : AsmM Unit := do
  emit 0xf3
  rex true d 0 s
  emit2 0x0f op
  modrmReg d s

def popcnt (d s : UInt8) : AsmM Unit := bitcntRR 0xb8 d s
def tzcnt (d s : UInt8) : AsmM Unit := bitcntRR 0xbc d s

def blsrRR (d s : UInt8) : AsmM Unit := do
  emitList [0xc4, (0xc2 : UInt8) ||| flag (s < 8) 0x20, (0x80 : UInt8) ||| (((u8Not d) &&& 0xf) <<< 3), 0xf3]
  modrmReg 1 s

def vhsum16f (dst src tmp : UInt8) : AsmM Unit := do
  vmovupsZmmRR dst src
  evexRR 3 1 0 2 dst 0 tmp 0x1b
  emit 1
  evexRR 1 0 0 1 dst dst tmp 0x58
  evexRR 3 1 0 1 dst 0 tmp 0x19
  emit 1
  evexRR 1 0 0 0 dst dst tmp 0x58
  evexRR 1 2 0 0 tmp 0 dst 0x16
  evexRR 1 0 0 0 dst dst tmp 0x58
  evexRR 1 0 0 0 tmp tmp dst 0x12
  evexRR 1 2 0 0 dst dst tmp 0x58

def sx (r : UInt8) : UInt8 := if r ≥ 30 then r - 16 else r

def sseRR (pfx : Option UInt8) (ops : List UInt8) (dst src : UInt8) (imm : Option UInt8) : AsmM Unit := do
  if let some p := pfx then emit p
  if dst ≥ 8 || src ≥ 8 then rex false dst 0 src
  emitList ops
  modrmReg dst src
  if let some i := imm then emit i

def sseMem (pfx : UInt8) (ops : List UInt8) (reg base : UInt8) (disp : Int) : AsmM Unit := do
  emit pfx
  if reg ≥ 8 || base ≥ 8 then rex false reg 0 base
  emitList ops
  modrmMem reg (Mem.at base disp)

def sseRRExt (pfx : Option UInt8) (w : Bool) (ops : List UInt8) (reg rm : UInt8) (imm : Option UInt8) :
    AsmM Unit := do
  if let some p := pfx then emit p
  if w || reg ≥ 8 || rm ≥ 8 then rex w reg 0 rm
  emitList ops
  modrmReg reg rm
  if let some i := imm then emit i

def sseMemOpt (pfx : Option UInt8) (w : Bool) (ops : List UInt8) (reg : UInt8) (m : Mem)
    (dispScale : Int := 1) : AsmM Unit := do
  if let some p := pfx then emit p
  if w || reg ≥ 8 || m.base ≥ 8 || m.idxHigh then rex w reg m.idxReg m.base
  emitList ops
  modrmMem reg m dispScale

def fpPfx (f64 : Bool) : UInt8 := if f64 then 0xf2 else 0xf3

def movsdRR (d s : UInt8) : AsmM Unit := sseRRExt (some 0xf2) false [0x0f, 0x10] d s none
def movsdLoad (d : UInt8) (m : Mem) : AsmM Unit := sseMemOpt (some 0xf2) false [0x0f, 0x10] d m
def movsdStore (m : Mem) (s : UInt8) : AsmM Unit := sseMemOpt (some 0xf2) false [0x0f, 0x11] s m
def movssLoad (d : UInt8) (m : Mem) : AsmM Unit := sseMemOpt (some 0xf3) false [0x0f, 0x10] d m
def movssStore (m : Mem) (s : UInt8) : AsmM Unit := sseMemOpt (some 0xf3) false [0x0f, 0x11] s m
def fpBinRR (f64 : Bool) (opc d s : UInt8) : AsmM Unit := sseRRExt (some (fpPfx f64)) false [0x0f, opc] d s none
def fpBinRM (f64 : Bool) (opc d : UInt8) (m : Mem) : AsmM Unit := sseMemOpt (some (fpPfx f64)) false [0x0f, opc] d m
def addsd (d s : UInt8) : AsmM Unit := fpBinRR true 0x58 d s
def mulsd (d s : UInt8) : AsmM Unit := fpBinRR true 0x59 d s
def subsd (d s : UInt8) : AsmM Unit := fpBinRR true 0x5c d s
def minsd (d s : UInt8) : AsmM Unit := fpBinRR true 0x5d d s
def divsd (d s : UInt8) : AsmM Unit := fpBinRR true 0x5e d s
def maxsd (d s : UInt8) : AsmM Unit := fpBinRR true 0x5f d s
def sqrtsd (d s : UInt8) : AsmM Unit := fpBinRR true 0x51 d s
def ucomisd (a b : UInt8) : AsmM Unit := sseRRExt (some 0x66) false [0x0f, 0x2e] a b none
def ucomiss (a b : UInt8) : AsmM Unit := sseRRExt none false [0x0f, 0x2e] a b none
def cvtsi2sd (d s : UInt8) : AsmM Unit := sseRRExt (some 0xf2) true [0x0f, 0x2a] d s none
def cvtsi2ss (d s : UInt8) : AsmM Unit := sseRRExt (some 0xf3) true [0x0f, 0x2a] d s none
def cvttsd2si (d s : UInt8) : AsmM Unit := sseRRExt (some 0xf2) true [0x0f, 0x2c] d s none
def cvttss2si (d s : UInt8) : AsmM Unit := sseRRExt (some 0xf3) true [0x0f, 0x2c] d s none
def cvtss2sd (d s : UInt8) : AsmM Unit := sseRRExt (some 0xf3) false [0x0f, 0x5a] d s none
def cvtsd2ss (d s : UInt8) : AsmM Unit := sseRRExt (some 0xf2) false [0x0f, 0x5a] d s none
def movqXG (x g : UInt8) : AsmM Unit := sseRRExt (some 0x66) true [0x0f, 0x6e] x g none
def movdXG (x g : UInt8) : AsmM Unit := sseRRExt (some 0x66) false [0x0f, 0x6e] x g none
def xorpd (d s : UInt8) : AsmM Unit := sseRRExt (some 0x66) false [0x0f, 0x57] d s none

def movupsRR (d s : UInt8) : AsmM Unit := do
  if d != s then sseRRExt none false [0x0f, 0x10] d s none

def movupsLoad (d base : UInt8) (disp : Int) : AsmM Unit :=
  sseMemOpt none false [0x0f, 0x10] d (Mem.at base disp)

def movupsStore (base : UInt8) (disp : Int) (s : UInt8) : AsmM Unit :=
  sseMemOpt none false [0x0f, 0x11] s (Mem.at base disp)

def resolveFixups (rodataLen bssLen : Nat) : AsmM Unit := do
  let a ← get
  if a.base != 0 then throw "resolveFixups inside emitFunc"
  let n := a.code.size
  let fixups := a.fixups
  let rtLabels := a.rtLabels
  let funcLabels := a.funcLabels
  let roBase := if rodataLen > 0 then rodataVaddr n bssLen else 0
  let bssBase := if bssLen > 0 then bssVaddr n rodataLen else 0
  let codeBase := codeVaddr bssLen
  for f in fixups do
    let target ← match f.kind with
      | .rt => match rtLabels[f.val.toNat]? with
        | some (some o) => pure (codeBase + o)
        | _ => throw s!"unresolved rt label #{f.val}"
      | .func => match funcLabels[f.val.toNat]? with
        | some (some o) => pure (codeBase + o)
        | _ => throw s!"unresolved fn #{f.val}"
      | .ro => pure (roBase + f.val.toNat)
      | .bss => pure (bssBase + f.val.toNat)
    let rel : Int := (target : Int) - (codeBase + f.pos + 4 + f.trail)
    if !fitsI32 rel then throw "rel32 overflow"
    patch32 f.pos (toU32 rel)

def finish (entryLabel : Nat) (rodataLen bssLen : Nat) : AsmM (ByteArray × Nat) := do
  resolveFixups rodataLen bssLen
  let a ← get
  match a.rtLabels[entryLabel]? with
  | some (some e) => return (a.code.toByteArray, e)
  | _ => throw s!"unresolved entry label #{entryLabel}"

end Martel.X86

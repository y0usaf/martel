namespace LeanOS.X86

inductive Reg where
  | rax
  | rcx
  | rdx
  | rbx
  | rsp
  | rbp
  | rsi
  | rdi
  | r8
  | r9
  | r10
  | r11
  | r12
  | r13
  | r14
  | r15
  deriving DecidableEq, Repr, BEq

def regCode : Reg → UInt8
  | .rax => 0
  | .rcx => 1
  | .rdx => 2
  | .rbx => 3
  | .rsp => 4
  | .rbp => 5
  | .rsi => 6
  | .rdi => 7
  | .r8  => 8
  | .r9  => 9
  | .r10 => 10
  | .r11 => 11
  | .r12 => 12
  | .r13 => 13
  | .r14 => 14
  | .r15 => 15

def regOfCode : UInt8 → Option Reg
  | 0  => some .rax
  | 1  => some .rcx
  | 2  => some .rdx
  | 3  => some .rbx
  | 4  => some .rsp
  | 5  => some .rbp
  | 6  => some .rsi
  | 7  => some .rdi
  | 8  => some .r8
  | 9  => some .r9
  | 10 => some .r10
  | 11 => some .r11
  | 12 => some .r12
  | 13 => some .r13
  | 14 => some .r14
  | 15 => some .r15
  | _  => none

def regLo (r : Reg) : UInt8 :=
  regCode r &&& 7

def regHi (r : Reg) : UInt8 :=
  (regCode r >>> 3) &&& 1

theorem regOfCode_regCode (r : Reg) : regOfCode (regCode r) = some r := by
  cases r <;> rfl

theorem regOfCode_combine (r : Reg) :
    regOfCode (((regHi r) <<< 3) ||| regLo r) = some r := by
  cases r <;> rfl

inductive Xmm where
  | xmm0
  | xmm1
  | xmm2
  | xmm3
  | xmm4
  | xmm5
  | xmm6
  | xmm7
  deriving DecidableEq, Repr, BEq

def xmmCode : Xmm → UInt8
  | .xmm0 => 0
  | .xmm1 => 1
  | .xmm2 => 2
  | .xmm3 => 3
  | .xmm4 => 4
  | .xmm5 => 5
  | .xmm6 => 6
  | .xmm7 => 7

def xmmOfCode : UInt8 → Option Xmm
  | 0 => some .xmm0
  | 1 => some .xmm1
  | 2 => some .xmm2
  | 3 => some .xmm3
  | 4 => some .xmm4
  | 5 => some .xmm5
  | 6 => some .xmm6
  | 7 => some .xmm7
  | _ => none

theorem xmmOfCode_xmmCode (x : Xmm) : xmmOfCode (xmmCode x) = some x := by
  cases x <;> rfl

inductive Instr where
  | movImm64 (dst : Reg) (imm : UInt64)
  | movImm32 (dst : Reg) (imm : UInt32)
  | movReg (dst src : Reg)
  | addReg (dst src : Reg)
  | subReg (dst src : Reg)
  | xorReg (dst src : Reg)
  | andReg (dst src : Reg)
  | orReg (dst src : Reg)
  | cmpReg (a b : Reg)
  | testReg (a b : Reg)
  | addImm8 (dst : Reg) (imm : Int8)
  | subImm8 (dst : Reg) (imm : Int8)
  | andImm8 (dst : Reg) (imm : Int8)
  | cmpImm8 (dst : Reg) (imm : Int8)
  | incReg (dst : Reg)
  | decReg (dst : Reg)
  | shlImm8 (dst : Reg) (imm : UInt8)
  | shrImm8 (dst : Reg) (imm : UInt8)
  | divReg (src : Reg)
  | bsfReg (dst src : Reg)
  | jzRel8 (d : Int8)
  | jnzRel8 (d : Int8)
  | jbRel8 (d : Int8)
  | jaeRel8 (d : Int8)
  | jmpRel8 (d : Int8)
  | jmpRel32 (d : Int32)
  | jzRel32 (d : Int32)
  | jnzRel32 (d : Int32)
  | pushReg (r : Reg)
  | popReg (r : Reg)
  | movLoad64Disp8 (dst base : Reg) (disp : Int8)
  | movLoad32Disp8 (dst base : Reg) (disp : Int8)
  | movLoad64RspDisp8 (dst : Reg) (disp : Int8)
  | leaRspDisp8 (dst : Reg) (disp : Int8)
  | movLoad8 (dst base : Reg)
  | movStore8 (base src : Reg)
  | movStore64 (base src : Reg)
  | leaRipRel (dst : Reg) (disp : Int32)
  | movqToXmm (dst : Xmm) (src : Reg)
  | punpcklbw (dst src : Xmm)
  | punpcklwd (dst src : Xmm)
  | pshufd (dst src : Xmm) (imm : UInt8)
  | movdquLoad (dst : Xmm) (base : Reg)
  | movdqaReg (dst src : Xmm)
  | por (dst src : Xmm)
  | pcmpeqb (dst src : Xmm)
  | pmovmskb (dst : Reg) (src : Xmm)
  | syscall
  | nop
  | ret
  deriving DecidableEq, Repr, BEq

structure MachineState where
  regs : Reg → UInt64
  zf : Bool
  cf : Bool
  halted : Bool
  exitCode : Option UInt64
  outBytes : List UInt8
  mem : UInt64 → UInt8

def readMemSlice (mem : UInt64 → UInt8) (addr : UInt64) : Nat → List UInt8
  | 0 => []
  | n + 1 => mem addr :: readMemSlice mem (addr + 1) n

theorem readMemSlice_length (mem : UInt64 → UInt8) (addr : UInt64) (n : Nat) :
    (readMemSlice mem addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp [readMemSlice, ih]

def setReg (s : MachineState) (r : Reg) (v : UInt64) : MachineState :=
  { s with regs := fun r' => if r' = r then v else s.regs r' }

@[simp]
theorem setReg_same (s : MachineState) (r : Reg) (v : UInt64) :
    (setReg s r v).regs r = v := by
  simp [setReg]

@[simp]
theorem setReg_other (s : MachineState) (r r' : Reg) (v : UInt64) (h : r' ≠ r) :
    (setReg s r v).regs r' = s.regs r' := by
  simp [setReg, h]

def stepInstr (s : MachineState) (i : Instr) : MachineState :=
  if s.halted then s
  else
    match i with
    | .movImm64 dst imm =>
      setReg s dst imm
    | .movImm32 dst imm =>
      setReg s dst imm.toUInt64
    | .movReg dst src =>
      setReg s dst (s.regs src)
    | .addReg dst src =>
      let a := s.regs dst
      let b := s.regs src
      let r := a + b
      { setReg s dst r with zf := r == 0, cf := r < a }
    | .subReg dst src =>
      let a := s.regs dst
      let b := s.regs src
      let r := a - b
      { setReg s dst r with zf := r == 0, cf := a < b }
    | .xorReg dst src =>
      let r := s.regs dst ^^^ s.regs src
      { setReg s dst r with zf := r == 0, cf := false }
    | .andReg dst src =>
      let r := s.regs dst &&& s.regs src
      { setReg s dst r with zf := r == 0, cf := false }
    | .orReg dst src =>
      let r := s.regs dst ||| s.regs src
      { setReg s dst r with zf := r == 0, cf := false }
    | .cmpReg a b =>
      let va := s.regs a
      let vb := s.regs b
      let r := va - vb
      { s with zf := r == 0, cf := va < vb }
    | .testReg a b =>
      let r := s.regs a &&& s.regs b
      { s with zf := r == 0, cf := false }
    | .addImm8 dst imm =>
      let a := s.regs dst
      let b := imm.toInt64.toUInt64
      let r := a + b
      { setReg s dst r with zf := r == 0, cf := r < a }
    | .subImm8 dst imm =>
      let a := s.regs dst
      let b := imm.toInt64.toUInt64
      let r := a - b
      { setReg s dst r with zf := r == 0, cf := a < b }
    | .andImm8 dst imm =>
      let r := s.regs dst &&& imm.toInt64.toUInt64
      { setReg s dst r with zf := r == 0, cf := false }
    | .cmpImm8 dst imm =>
      let va := s.regs dst
      let vb := imm.toInt64.toUInt64
      let r := va - vb
      { s with zf := r == 0, cf := va < vb }
    | .incReg dst =>
      let r := s.regs dst + 1
      { setReg s dst r with zf := r == 0 }
    | .decReg dst =>
      let r := s.regs dst - 1
      { setReg s dst r with zf := r == 0 }
    | .shlImm8 dst imm =>
      setReg s dst (s.regs dst <<< (imm &&& 63).toUInt64)
    | .shrImm8 dst imm =>
      setReg s dst (s.regs dst >>> (imm &&& 63).toUInt64)
    | .divReg src =>
      let d := s.regs src
      if d == 0 then s
      else
        let q := s.regs .rax / d
        let rem := s.regs .rax % d
        setReg (setReg s .rax q) .rdx rem
    | .movLoad8 dst base =>
      setReg s dst (s.mem (s.regs base)).toUInt64
    | .movStore8 base src =>
      let addr := s.regs base
      let b := (s.regs src).toUInt8
      { s with mem := fun a => if a = addr then b else s.mem a }
    | .leaRipRel dst disp =>
      setReg s dst disp.toInt64.toUInt64
    | .leaRspDisp8 dst disp =>
      setReg s dst (s.regs .rsp + disp.toInt64.toUInt64)
    | .pushReg _ =>
      let sp := s.regs .rsp - 8
      setReg s .rsp sp
    | .popReg _ =>
      let sp := s.regs .rsp + 8
      setReg s .rsp sp
    | .syscall =>
      if s.regs .rax == 1 then
        if s.regs .rdi == 1 then
          { setReg s .rax (s.regs .rdx) with
            outBytes := s.outBytes ++ readMemSlice s.mem (s.regs .rsi) (s.regs .rdx).toNat }
        else
          s
      else if s.regs .rax == 60 then
        { s with halted := true, exitCode := some (s.regs .rdi) }
      else
        s
    | .nop =>
      s
    | .ret =>
      { s with halted := true }
    | _ =>
      s

def execProg : MachineState → List Instr → MachineState
  | s, [] => s
  | s, i :: rest => execProg (stepInstr s i) rest

theorem execProg_nil (s : MachineState) : execProg s [] = s := rfl

theorem execProg_cons (s : MachineState) (i : Instr) (rest : List Instr) :
    execProg s (i :: rest) = execProg (stepInstr s i) rest := rfl

theorem execProg_append (s : MachineState) (p1 p2 : List Instr) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i rest ih => simp [execProg, ih]

end LeanOS.X86

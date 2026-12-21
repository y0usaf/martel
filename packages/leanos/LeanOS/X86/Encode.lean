import LeanOS.X86.ISA

namespace LeanOS.X86

def le16 (v : UInt16) : List UInt8 :=
  [ v.toUInt8
  , (v >>> 8).toUInt8
  ]

def le32 (v : UInt32) : List UInt8 :=
  [ v.toUInt8
  , (v >>> 8).toUInt8
  , (v >>> 16).toUInt8
  , (v >>> 24).toUInt8
  ]

def le64 (v : UInt64) : List UInt8 :=
  [ v.toUInt8
  , (v >>> 8).toUInt8
  , (v >>> 16).toUInt8
  , (v >>> 24).toUInt8
  , (v >>> 32).toUInt8
  , (v >>> 40).toUInt8
  , (v >>> 48).toUInt8
  , (v >>> 56).toUInt8
  ]

def decodeLe32 : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v : UInt32 :=
      b0.toUInt32 |||
      (b1.toUInt32 <<< 8) |||
      (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)
    some (v, rest)
  | _ => none

def decodeLe64 : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let v : UInt64 :=
      b0.toUInt64 |||
      (b1.toUInt64 <<< 8) |||
      (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) |||
      (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) |||
      (b7.toUInt64 <<< 56)
    some (v, rest)
  | _ => none

def encodeInt32 (v : Int32) : List UInt8 :=
  le32 v.toUInt32

def decodeInt32 (bs : List UInt8) : Option (Int32 × List UInt8) :=
  match decodeLe32 bs with
  | some (v, rest) => some (v.toInt32, rest)
  | none => none

private theorem byteLane (w : Nat) (x : BitVec w) (n i : Nat) (hi : i < w) :
    (BitVec.setWidth w (BitVec.setWidth 8 (x >>> n)) <<< n)[i] =
      if n ≤ i ∧ i < n + 8 then x[i] else false := by
  rw [BitVec.getElem_shiftLeft hi]
  by_cases h1 : i < n
  · simp [h1]
    omega
  · simp only [h1, decide_false, Bool.not_false, Bool.true_and]
    rw [BitVec.getElem_setWidth w _ (i - n) (by omega), BitVec.getLsbD_setWidth]
    by_cases h2 : i - n < 8
    · have hi2 : n + (i - n) = i := by omega
      simp [h2, show n ≤ i ∧ i < n + 8 by omega, BitVec.getLsbD_ushiftRight, hi2,
        BitVec.getLsbD_eq_getElem, hi]
    · simp [h2, show ¬(n ≤ i ∧ i < n + 8) by omega]

private theorem byteLane0 (w : Nat) (x : BitVec w) (i : Nat) (hi : i < w) :
    (BitVec.setWidth w (BitVec.setWidth 8 x))[i] =
      if i < 8 then x[i] else false := by
  rw [BitVec.getElem_setWidth w _ i hi, BitVec.getLsbD_setWidth]
  by_cases h : i < 8
  · simp [h, BitVec.getLsbD_eq_getElem, hi]
  · simp [h]

private theorem reassemble_le32 (v : UInt32) :
    v.toUInt8.toUInt32 |||
    ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt32 <<< 16) |||
    ((v >>> 24).toUInt8.toUInt32 <<< 24) = v := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_toUInt8,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_shiftRight, BitVec.getElem_or]
  have s8 : ∀ a : BitVec 32, a <<< (UInt32.toBitVec 8 % 32) = a <<< (8 : Nat) := fun _ => rfl
  have r8 : ∀ a : BitVec 32, a >>> (UInt32.toBitVec 8 % 32) = a >>> (8 : Nat) := fun _ => rfl
  have s16 : ∀ a : BitVec 32, a <<< (UInt32.toBitVec 16 % 32) = a <<< (16 : Nat) := fun _ => rfl
  have r16 : ∀ a : BitVec 32, a >>> (UInt32.toBitVec 16 % 32) = a >>> (16 : Nat) := fun _ => rfl
  have s24 : ∀ a : BitVec 32, a <<< (UInt32.toBitVec 24 % 32) = a <<< (24 : Nat) := fun _ => rfl
  have r24 : ∀ a : BitVec 32, a >>> (UInt32.toBitVec 24 % 32) = a >>> (24 : Nat) := fun _ => rfl
  simp only [s8, r8, s16, r16, s24, r24]
  rw [byteLane0 32 v.toBitVec i hi,
    byteLane 32 v.toBitVec 8 i hi,
    byteLane 32 v.toBitVec 16 i hi,
    byteLane 32 v.toBitVec 24 i hi]
  by_cases h0 : i < 8
  · simp [h0, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega]
      · simp [h0, h1, h2, show 24 ≤ i by omega, show i < 32 by omega]

theorem decode_encode_le32 (v : UInt32) (rest : List UInt8) :
    decodeLe32 (le32 v ++ rest) = some (v, rest) := by
  simp only [le32, List.cons_append, List.nil_append, decodeLe32, reassemble_le32]

private theorem reassemble_le64 (v : UInt64) :
    v.toUInt8.toUInt64 |||
    ((v >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((v >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((v >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((v >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((v >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_toUInt8,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_shiftRight, BitVec.getElem_or]
  have s8 : ∀ a : BitVec 64, a <<< (UInt64.toBitVec 8 % 64) = a <<< (8 : Nat) := fun _ => rfl
  have r8 : ∀ a : BitVec 64, a >>> (UInt64.toBitVec 8 % 64) = a >>> (8 : Nat) := fun _ => rfl
  have s16 : ∀ a : BitVec 64, a <<< (UInt64.toBitVec 16 % 64) = a <<< (16 : Nat) := fun _ => rfl
  have r16 : ∀ a : BitVec 64, a >>> (UInt64.toBitVec 16 % 64) = a >>> (16 : Nat) := fun _ => rfl
  have s24 : ∀ a : BitVec 64, a <<< (UInt64.toBitVec 24 % 64) = a <<< (24 : Nat) := fun _ => rfl
  have r24 : ∀ a : BitVec 64, a >>> (UInt64.toBitVec 24 % 64) = a >>> (24 : Nat) := fun _ => rfl
  have s32 : ∀ a : BitVec 64, a <<< (UInt64.toBitVec 32 % 64) = a <<< (32 : Nat) := fun _ => rfl
  have r32 : ∀ a : BitVec 64, a >>> (UInt64.toBitVec 32 % 64) = a >>> (32 : Nat) := fun _ => rfl
  have s40 : ∀ a : BitVec 64, a <<< (UInt64.toBitVec 40 % 64) = a <<< (40 : Nat) := fun _ => rfl
  have r40 : ∀ a : BitVec 64, a >>> (UInt64.toBitVec 40 % 64) = a >>> (40 : Nat) := fun _ => rfl
  have s48 : ∀ a : BitVec 64, a <<< (UInt64.toBitVec 48 % 64) = a <<< (48 : Nat) := fun _ => rfl
  have r48 : ∀ a : BitVec 64, a >>> (UInt64.toBitVec 48 % 64) = a >>> (48 : Nat) := fun _ => rfl
  have s56 : ∀ a : BitVec 64, a <<< (UInt64.toBitVec 56 % 64) = a <<< (56 : Nat) := fun _ => rfl
  have r56 : ∀ a : BitVec 64, a >>> (UInt64.toBitVec 56 % 64) = a >>> (56 : Nat) := fun _ => rfl
  simp only [s8, r8, s16, r16, s24, r24, s32, r32, s40, r40, s48, r48, s56, r56]
  rw [byteLane0 64 v.toBitVec i hi,
    byteLane 64 v.toBitVec 8 i hi,
    byteLane 64 v.toBitVec 16 i hi,
    byteLane 64 v.toBitVec 24 i hi,
    byteLane 64 v.toBitVec 32 i hi,
    byteLane 64 v.toBitVec 40 i hi,
    byteLane 64 v.toBitVec 48 i hi,
    byteLane 64 v.toBitVec 56 i hi]
  by_cases h0 : i < 8
  · simp [h0, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
      show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  · by_cases h1 : i < 16
    · simp [h0, h1, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · by_cases h2 : i < 24
      · simp [h0, h1, h2, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
      · by_cases h3 : i < 32
        · simp [h0, h1, h2, h3, show 24 ≤ i by omega,
            show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
        · by_cases h4 : i < 40
          · simp [h0, h1, h2, h3, h4, show 32 ≤ i by omega,
              show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases h5 : i < 48
            · simp [h0, h1, h2, h3, h4, h5, show 40 ≤ i by omega,
                show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
            · by_cases h6 : i < 56
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 ≤ i by omega, show ¬(56 ≤ i) by omega]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 ≤ i by omega, show i < 64 by omega]

theorem decode_encode_le64 (v : UInt64) (rest : List UInt8) :
    decodeLe64 (le64 v ++ rest) = some (v, rest) := by
  simp only [le64, List.cons_append, List.nil_append, decodeLe64, reassemble_le64]

theorem decode_encode_int32 (v : Int32) (rest : List UInt8) :
    decodeInt32 (encodeInt32 v ++ rest) = some (v, rest) := by
  simp [decodeInt32, encodeInt32, decode_encode_le32]

private theorem int8_toInt32_toInt8 (d : Int8) : d.toInt32.toInt8 = d := by
  cases d with
  | ofUInt8 b =>
    apply congrArg Int8.ofUInt8
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (BitVec.signExtend 8 (BitVec.signExtend 32 b.toBitVec)).getLsbD i = b.toBitVec.getLsbD i
    simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
      show i < 32 by omega, ↓reduceIte]

def rexByte (w r b : UInt8) : UInt8 :=
  (0x40 : UInt8) ||| (w <<< 3) ||| (r <<< 2) ||| b

def modRmReg (regField rmField : Reg) : UInt8 :=
  (0xC0 : UInt8) ||| (regLo regField <<< 3) ||| regLo rmField

def modRmExt (ext : UInt8) (rmField : Reg) : UInt8 :=
  (0xC0 : UInt8) ||| (ext <<< 3) ||| regLo rmField

def modRmXmm (dst src : Xmm) : UInt8 :=
  (0xC0 : UInt8) ||| (xmmCode dst <<< 3) ||| xmmCode src

def modRmRip (dst : Reg) : UInt8 :=
  (regLo dst <<< 3) ||| (0x05 : UInt8)

def encodeAluRR (op : UInt8) (regField rmField : Reg) : List UInt8 :=
  [ rexByte 1 (regHi regField) (regHi rmField)
  , op
  , modRmReg regField rmField
  ]

def encodeModRmMem0 (regLoField : UInt8) (base : Reg) : List UInt8 :=
  if regLo base == 4 then
    [(0x04 : UInt8) ||| (regLoField <<< 3), 0x24]
  else if regLo base == 5 then
    [(0x45 : UInt8) ||| (regLoField <<< 3), 0x00]
  else
    [(regLoField <<< 3) ||| regLo base]

def encodeModRmDisp8 (regLoField : UInt8) (base : Reg) (disp : Int8) : List UInt8 :=
  if regLo base == 4 then
    [(0x44 : UInt8) ||| (regLoField <<< 3), 0x24, disp.toUInt8]
  else
    [(0x40 : UInt8) ||| (regLoField <<< 3) ||| regLo base, disp.toUInt8]

def encodeInstr : Instr → List UInt8
  | .movImm64 dst imm =>
    [rexByte 1 0 (regHi dst), 0xB8 + regLo dst] ++ le64 imm
  | .movImm32 dst imm =>
    if regHi dst == 0 then
      [0xB8 + regLo dst] ++ le32 imm
    else
      [0x41, 0xB8 + regLo dst] ++ le32 imm
  | .movReg dst src =>
    encodeAluRR 0x89 src dst
  | .addReg dst src =>
    encodeAluRR 0x01 src dst
  | .subReg dst src =>
    encodeAluRR 0x29 src dst
  | .xorReg dst src =>
    encodeAluRR 0x31 src dst
  | .andReg dst src =>
    encodeAluRR 0x21 src dst
  | .orReg dst src =>
    encodeAluRR 0x09 src dst
  | .cmpReg a b =>
    encodeAluRR 0x39 b a
  | .testReg a b =>
    encodeAluRR 0x85 b a
  | .addImm8 dst imm =>
    [rexByte 1 0 (regHi dst), 0x83, modRmExt 0 dst, imm.toUInt8]
  | .andImm8 dst imm =>
    [rexByte 1 0 (regHi dst), 0x83, modRmExt 4 dst, imm.toUInt8]
  | .subImm8 dst imm =>
    [rexByte 1 0 (regHi dst), 0x83, modRmExt 5 dst, imm.toUInt8]
  | .cmpImm8 dst imm =>
    [rexByte 1 0 (regHi dst), 0x83, modRmExt 7 dst, imm.toUInt8]
  | .incReg dst =>
    [rexByte 1 0 (regHi dst), 0xFF, modRmExt 0 dst]
  | .decReg dst =>
    [rexByte 1 0 (regHi dst), 0xFF, modRmExt 1 dst]
  | .shlImm8 dst imm =>
    [rexByte 1 0 (regHi dst), 0xC1, modRmExt 4 dst, imm]
  | .shrImm8 dst imm =>
    [rexByte 1 0 (regHi dst), 0xC1, modRmExt 5 dst, imm]
  | .divReg src =>
    [rexByte 1 0 (regHi src), 0xF7, modRmExt 6 src]
  | .bsfReg dst src =>
    [rexByte 1 (regHi dst) (regHi src), 0x0F, 0xBC, modRmReg dst src]
  | .jbRel8 d =>
    [0x72, d.toUInt8]
  | .jaeRel8 d =>
    [0x73, d.toUInt8]
  | .jzRel8 d =>
    [0x74, d.toUInt8]
  | .jnzRel8 d =>
    [0x75, d.toUInt8]
  | .jmpRel8 d =>
    [0xEB, d.toUInt8]
  | .jmpRel32 d =>
    0xE9 :: encodeInt32 d
  | .jzRel32 d =>
    0x0F :: 0x84 :: encodeInt32 d
  | .jnzRel32 d =>
    0x0F :: 0x85 :: encodeInt32 d
  | .pushReg r =>
    if regHi r == 0 then [0x50 + regLo r] else [0x41, 0x50 + regLo r]
  | .popReg r =>
    if regHi r == 0 then [0x58 + regLo r] else [0x41, 0x58 + regLo r]
  | .movLoad64Disp8 dst base disp =>
    if base == .rsp then
      [rexByte 1 (regHi dst) 0, 0x8B, (0x84 : UInt8) ||| (regLo dst <<< 3), 0x24] ++ encodeInt32 disp.toInt32
    else
      [rexByte 1 (regHi dst) (regHi base), 0x8B] ++ encodeModRmDisp8 (regLo dst) base disp
  | .movLoad32Disp8 dst base disp =>
    if regHi dst == 0 && regHi base == 0 then
      0x8B :: encodeModRmDisp8 (regLo dst) base disp
    else
      rexByte 0 (regHi dst) (regHi base) :: 0x8B :: encodeModRmDisp8 (regLo dst) base disp
  | .movLoad64RspDisp8 dst disp =>
    [rexByte 1 (regHi dst) 0, 0x8B, (0x44 : UInt8) ||| (regLo dst <<< 3), 0x24, disp.toUInt8]
  | .leaRspDisp8 dst disp =>
    [rexByte 1 (regHi dst) 0, 0x8D, (0x44 : UInt8) ||| (regLo dst <<< 3), 0x24, disp.toUInt8]
  | .movLoad8 dst base =>
    if regHi dst == 0 && regHi base == 0 then
      0x0F :: 0xB6 :: encodeModRmMem0 (regLo dst) base
    else
      rexByte 0 (regHi dst) (regHi base) :: 0x0F :: 0xB6 :: encodeModRmMem0 (regLo dst) base
  | .movStore8 base src =>
    rexByte 0 (regHi src) (regHi base) :: 0x88 :: encodeModRmMem0 (regLo src) base
  | .movStore64 base src =>
    rexByte 1 (regHi src) (regHi base) :: 0x89 :: encodeModRmMem0 (regLo src) base
  | .leaRipRel dst disp =>
    [rexByte 1 (regHi dst) 0, 0x8D, modRmRip dst] ++ encodeInt32 disp
  | .movqToXmm dst src =>
    [0x66, rexByte 1 0 (regHi src), 0x0F, 0x6E, (0xC0 : UInt8) ||| (xmmCode dst <<< 3) ||| regLo src]
  | .punpcklbw dst src =>
    [0x66, 0x0F, 0x60, modRmXmm dst src]
  | .punpcklwd dst src =>
    [0x66, 0x0F, 0x61, modRmXmm dst src]
  | .pshufd dst src imm =>
    [0x66, 0x0F, 0x70, modRmXmm dst src, imm]
  | .movdquLoad dst base =>
    if regHi base == 0 then
      0xF3 :: 0x0F :: 0x6F :: encodeModRmMem0 (xmmCode dst) base
    else
      0xF3 :: 0x41 :: 0x0F :: 0x6F :: encodeModRmMem0 (xmmCode dst) base
  | .movdqaReg dst src =>
    [0x66, 0x0F, 0x6F, modRmXmm dst src]
  | .por dst src =>
    [0x66, 0x0F, 0xEB, modRmXmm dst src]
  | .pcmpeqb dst src =>
    [0x66, 0x0F, 0x74, modRmXmm dst src]
  | .pmovmskb dst src =>
    if regHi dst == 0 then
      [0x66, 0x0F, 0xD7, (0xC0 : UInt8) ||| (regLo dst <<< 3) ||| xmmCode src]
    else
      [0x66, 0x44, 0x0F, 0xD7, (0xC0 : UInt8) ||| (regLo dst <<< 3) ||| xmmCode src]
  | .syscall =>
    [0x0F, 0x05]
  | .nop =>
    [0x90]
  | .ret =>
    [0xC3]

def decodeRegPair (rex modrm : UInt8) : Option (Reg × Reg) :=
  if (modrm &&& 0xC0) == 0xC0 then
    let rHi := (rex >>> 2) &&& 1
    let bHi := rex &&& 1
    let rLo := (modrm >>> 3) &&& 7
    let bLo := modrm &&& 7
    match regOfCode ((rHi <<< 3) ||| rLo), regOfCode ((bHi <<< 3) ||| bLo) with
    | some regField, some rmField => some (regField, rmField)
    | _, _ => none
  else
    none

def decodeModRmMem0 : List UInt8 → Option (UInt8 × UInt8 × List UInt8)
  | modrm :: rest =>
    let rLo := (modrm >>> 3) &&& 7
    let bLo := modrm &&& 7
    if (modrm &&& 0xC0) == 0x00 then
      if bLo == 4 then
        match rest with
        | 0x24 :: rest' => some (rLo, 4, rest')
        | _ => none
      else if bLo == 5 then
        none
      else
        some (rLo, bLo, rest)
    else if (modrm &&& 0xC0) == 0x40 && bLo == 5 then
      match rest with
      | 0x00 :: rest' => some (rLo, 5, rest')
      | _ => none
    else
      none
  | [] => none

def decodeModRmDisp8 : List UInt8 → Option (UInt8 × UInt8 × Int8 × List UInt8)
  | modrm :: rest =>
    if (modrm &&& 0xC0) == 0x40 then
      let rLo := (modrm >>> 3) &&& 7
      let bLo := modrm &&& 7
      if bLo == 4 then
        match rest with
        | 0x24 :: d :: rest' => some (rLo, 4, d.toInt8, rest')
        | _ => none
      else
        match rest with
        | d :: rest' => some (rLo, bLo, d.toInt8, rest')
        | _ => none
    else
      none
  | [] => none

def decodeAluOp (op : UInt8) (rex : UInt8) : List UInt8 → Option (Instr × List UInt8)
  | modrm :: rest' =>
    match decodeRegPair rex modrm with
    | some (regField, rmField) =>
      match op with
      | 0x89 => some (.movReg rmField regField, rest')
      | 0x01 => some (.addReg rmField regField, rest')
      | 0x29 => some (.subReg rmField regField, rest')
      | 0x31 => some (.xorReg rmField regField, rest')
      | 0x21 => some (.andReg rmField regField, rest')
      | 0x09 => some (.orReg rmField regField, rest')
      | 0x39 => some (.cmpReg rmField regField, rest')
      | 0x85 => some (.testReg rmField regField, rest')
      | _ => none
    | none =>
      if op == 0x89 then
        let rHi := (rex >>> 2) &&& 1
        let bHi := rex &&& 1
        match decodeModRmMem0 (modrm :: rest') with
        | some (rl, bl, rest'') =>
          match regOfCode ((bHi <<< 3) ||| bl), regOfCode ((rHi <<< 3) ||| rl) with
          | some base, some src => some (.movStore64 base src, rest'')
          | _, _ => none
        | none => none
      else
        none
  | [] => none

def decodeLea (rex : UInt8) : List UInt8 → Option (Instr × List UInt8)
  | modrm :: rest' =>
    let rHi := (rex >>> 2) &&& 1
    let rLo := (modrm >>> 3) &&& 7
    if (modrm &&& 0xC7) == 0x05 then
      match regOfCode ((rHi <<< 3) ||| rLo), decodeInt32 rest' with
      | some dst, some (disp, rest'') => some (.leaRipRel dst disp, rest'')
      | _, _ => none
    else if (modrm &&& 0xC7) == 0x44 then
      match rest' with
      | 0x24 :: d :: rest'' =>
        match regOfCode ((rHi <<< 3) ||| rLo) with
        | some dst => some (.leaRspDisp8 dst d.toInt8, rest'')
        | none => none
      | _ => none
    else
      none
  | [] => none

def decodeMovLoad64 (rex : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  let rHi := (rex >>> 2) &&& 1
  let bHi := rex &&& 1
  match rest with
  | modrm :: rest' =>
    let rLo := (modrm >>> 3) &&& 7
    if bHi == 0 && (modrm &&& 0xC7) == 0x44 then
      match rest' with
      | 0x24 :: d :: rest'' =>
        match regOfCode ((rHi <<< 3) ||| rLo) with
        | some dst => some (.movLoad64RspDisp8 dst d.toInt8, rest'')
        | none => none
      | _ => none
    else if bHi == 0 && (modrm &&& 0xC7) == 0x84 then
      match rest' with
      | 0x24 :: rest'' =>
        match regOfCode ((rHi <<< 3) ||| rLo), decodeInt32 rest'' with
        | some dst, some (disp, rest''') => some (.movLoad64Disp8 dst .rsp disp.toInt8, rest''')
        | _, _ => none
      | _ => none
    else
      match decodeModRmDisp8 (modrm :: rest') with
      | some (rl, bl, d, rest'') =>
        match regOfCode ((rHi <<< 3) ||| rl), regOfCode ((bHi <<< 3) ||| bl) with
        | some dst, some base => some (.movLoad64Disp8 dst base d, rest'')
        | _, _ => none
      | none => none
  | [] => none

def decodeMovImm64 (rex op : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  let bHi := rex &&& 1
  match regOfCode ((bHi <<< 3) ||| (op - 0xB8)), decodeLe64 rest with
  | some dst, some (imm, rest') => some (.movImm64 dst imm, rest')
  | _, _ => none

def decodeMovImm32NoRex (op : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  match regOfCode (op - 0xB8), decodeLe32 rest with
  | some dst, some (imm, rest') => some (.movImm32 dst imm, rest')
  | _, _ => none

def decodeMovImm32RexB (op : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  if 0xB8 ≤ op && op ≤ 0xBF then
    match regOfCode (8 + (op - 0xB8)), decodeLe32 rest with
    | some dst, some (imm, rest') => some (.movImm32 dst imm, rest')
    | _, _ => none
  else
    none

def decodeAluImm8 (rex : UInt8) : List UInt8 → Option (Instr × List UInt8)
  | modrm :: imm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      let bHi := rex &&& 1
      let ext := (modrm >>> 3) &&& 7
      let bLo := modrm &&& 7
      match regOfCode ((bHi <<< 3) ||| bLo) with
      | some dst =>
        match ext with
        | 0 => some (.addImm8 dst imm.toInt8, rest)
        | 4 => some (.andImm8 dst imm.toInt8, rest)
        | 5 => some (.subImm8 dst imm.toInt8, rest)
        | 7 => some (.cmpImm8 dst imm.toInt8, rest)
        | _ => none
      | none => none
    else
      none
  | _ => none

def decodeShiftImm8 (rex : UInt8) : List UInt8 → Option (Instr × List UInt8)
  | modrm :: imm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      let bHi := rex &&& 1
      let ext := (modrm >>> 3) &&& 7
      let bLo := modrm &&& 7
      match regOfCode ((bHi <<< 3) ||| bLo) with
      | some dst =>
        match ext with
        | 4 => some (.shlImm8 dst imm, rest)
        | 5 => some (.shrImm8 dst imm, rest)
        | _ => none
      | none => none
    else
      none
  | _ => none

def decodeIncDec (rex : UInt8) : List UInt8 → Option (Instr × List UInt8)
  | modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      let bHi := rex &&& 1
      let ext := (modrm >>> 3) &&& 7
      let bLo := modrm &&& 7
      match regOfCode ((bHi <<< 3) ||| bLo) with
      | some dst =>
        match ext with
        | 0 => some (.incReg dst, rest)
        | 1 => some (.decReg dst, rest)
        | _ => none
      | none => none
    else
      none
  | [] => none

def decodeDiv (rex : UInt8) : List UInt8 → Option (Instr × List UInt8)
  | modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 && ((modrm >>> 3) &&& 7) == 6 then
      let bHi := rex &&& 1
      let bLo := modrm &&& 7
      match regOfCode ((bHi <<< 3) ||| bLo) with
      | some src => some (.divReg src, rest)
      | none => none
    else
      none
  | [] => none

def decodeBsf (rex : UInt8) : List UInt8 → Option (Instr × List UInt8)
  | 0xBC :: modrm :: rest =>
    match decodeRegPair rex modrm with
    | some (dst, src) => some (.bsfReg dst src, rest)
    | none => none
  | _ => none

def decodeXmmPair (modrm : UInt8) : Option (Xmm × Xmm) :=
  if (modrm &&& 0xC0) == 0xC0 then
    match xmmOfCode ((modrm >>> 3) &&& 7), xmmOfCode (modrm &&& 7) with
    | some dst, some src => some (dst, src)
    | _, _ => none
  else
    none

def decodePrefix66 : List UInt8 → Option (Instr × List UInt8)
  | 0x0F :: 0x60 :: modrm :: rest =>
    match decodeXmmPair modrm with
    | some (dst, src) => some (.punpcklbw dst src, rest)
    | none => none
  | 0x0F :: 0x61 :: modrm :: rest =>
    match decodeXmmPair modrm with
    | some (dst, src) => some (.punpcklwd dst src, rest)
    | none => none
  | 0x0F :: 0x70 :: modrm :: imm :: rest =>
    match decodeXmmPair modrm with
    | some (dst, src) => some (.pshufd dst src imm, rest)
    | none => none
  | 0x0F :: 0x6F :: modrm :: rest =>
    match decodeXmmPair modrm with
    | some (dst, src) => some (.movdqaReg dst src, rest)
    | none => none
  | 0x0F :: 0xEB :: modrm :: rest =>
    match decodeXmmPair modrm with
    | some (dst, src) => some (.por dst src, rest)
    | none => none
  | 0x0F :: 0x74 :: modrm :: rest =>
    match decodeXmmPair modrm with
    | some (dst, src) => some (.pcmpeqb dst src, rest)
    | none => none
  | 0x0F :: 0xD7 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match regOfCode ((modrm >>> 3) &&& 7), xmmOfCode (modrm &&& 7) with
      | some dst, some src => some (.pmovmskb dst src, rest)
      | _, _ => none
    else
      none
  | 0x44 :: 0x0F :: 0xD7 :: modrm :: rest =>
    if (modrm &&& 0xC0) == 0xC0 then
      match regOfCode ((8 : UInt8) ||| ((modrm >>> 3) &&& 7)), xmmOfCode (modrm &&& 7) with
      | some dst, some src => some (.pmovmskb dst src, rest)
      | _, _ => none
    else
      none
  | rex :: 0x0F :: 0x6E :: modrm :: rest =>
    if (rex == 0x48 || rex == 0x49) && (modrm &&& 0xC0) == 0xC0 then
      let bHi := rex &&& 1
      match xmmOfCode ((modrm >>> 3) &&& 7), regOfCode ((bHi <<< 3) ||| (modrm &&& 7)) with
      | some dst, some src => some (.movqToXmm dst src, rest)
      | _, _ => none
    else
      none
  | _ => none

def decodePrefixF3 : List UInt8 → Option (Instr × List UInt8)
  | 0x0F :: 0x6F :: rest =>
    match decodeModRmMem0 rest with
    | some (rl, bl, rest') =>
      match xmmOfCode rl, regOfCode bl with
      | some dst, some base => some (.movdquLoad dst base, rest')
      | _, _ => none
    | none => none
  | 0x41 :: 0x0F :: 0x6F :: rest =>
    match decodeModRmMem0 rest with
    | some (rl, bl, rest') =>
      match xmmOfCode rl, regOfCode ((8 : UInt8) ||| bl) with
      | some dst, some base => some (.movdquLoad dst base, rest')
      | _, _ => none
    | none => none
  | _ => none

def decodeMovLoad32 (rex : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  let rHi := (rex >>> 2) &&& 1
  let bHi := rex &&& 1
  match decodeModRmDisp8 rest with
  | some (rl, bl, d, rest') =>
    match regOfCode ((rHi <<< 3) ||| rl), regOfCode ((bHi <<< 3) ||| bl) with
    | some dst, some base => some (.movLoad32Disp8 dst base d, rest')
    | _, _ => none
  | none => none

def decodeMovLoad8 (rex : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  let rHi := (rex >>> 2) &&& 1
  let bHi := rex &&& 1
  match decodeModRmMem0 rest with
  | some (rl, bl, rest') =>
    match regOfCode ((rHi <<< 3) ||| rl), regOfCode ((bHi <<< 3) ||| bl) with
    | some dst, some base => some (.movLoad8 dst base, rest')
    | _, _ => none
  | none => none

def decodeMovStore8 (rex : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  let rHi := (rex >>> 2) &&& 1
  let bHi := rex &&& 1
  match decodeModRmMem0 rest with
  | some (rl, bl, rest') =>
    match regOfCode ((bHi <<< 3) ||| bl), regOfCode ((rHi <<< 3) ||| rl) with
    | some base, some src => some (.movStore8 base src, rest')
    | _, _ => none
  | none => none

def isAluOp (op : UInt8) : Bool :=
  op == 0x89 || op == 0x01 || op == 0x29 || op == 0x31 || op == 0x21 || op == 0x09 || op == 0x39 || op == 0x85

def isRexW (rex : UInt8) : Bool :=
  rex == 0x48 || rex == 0x49 || rex == 0x4C || rex == 0x4D

def isRexNoW (rex : UInt8) : Bool :=
  rex == 0x40 || rex == 0x41 || rex == 0x44 || rex == 0x45

def decodeRexW (rex op : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  if (rex == 0x48 || rex == 0x49) && (0xB8 ≤ op && op ≤ 0xBF) then
    decodeMovImm64 rex op rest
  else if op == 0x8D && (rex == 0x48 || rex == 0x4C) then
    decodeLea rex rest
  else if op == 0x8B then
    decodeMovLoad64 rex rest
  else if op == 0x83 && (rex == 0x48 || rex == 0x49) then
    decodeAluImm8 rex rest
  else if op == 0xC1 && (rex == 0x48 || rex == 0x49) then
    decodeShiftImm8 rex rest
  else if op == 0xFF && (rex == 0x48 || rex == 0x49) then
    decodeIncDec rex rest
  else if op == 0xF7 && (rex == 0x48 || rex == 0x49) then
    decodeDiv rex rest
  else if op == 0x0F then
    decodeBsf rex rest
  else if isAluOp op then
    decodeAluOp op rex rest
  else
    none

def decodeRexNoW (rex op : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  if rex == 0x41 && (0xB8 ≤ op && op ≤ 0xBF) then
    decodeMovImm32RexB op rest
  else if rex == 0x41 && (0x50 ≤ op && op ≤ 0x57) then
    match regOfCode (8 + (op - 0x50)) with
    | some r => some (.pushReg r, rest)
    | none => none
  else if rex == 0x41 && (0x58 ≤ op && op ≤ 0x5F) then
    match regOfCode (8 + (op - 0x58)) with
    | some r => some (.popReg r, rest)
    | none => none
  else if op == 0x88 then
    decodeMovStore8 rex rest
  else if op == 0x8B && rex != 0x40 then
    decodeMovLoad32 rex rest
  else if op == 0x0F && rex != 0x40 then
    match rest with
    | 0xB6 :: rest' => decodeMovLoad8 rex rest'
    | _ => none
  else
    none

def decodeEscape0F : List UInt8 → Option (Instr × List UInt8)
  | 0x05 :: rest => some (.syscall, rest)
  | 0x84 :: rest =>
    match decodeInt32 rest with
    | some (d, rest') => some (.jzRel32 d, rest')
    | none => none
  | 0x85 :: rest =>
    match decodeInt32 rest with
    | some (d, rest') => some (.jnzRel32 d, rest')
    | none => none
  | 0xB6 :: rest => decodeMovLoad8 0x40 rest
  | _ => none

def decodeInstr : List UInt8 → Option (Instr × List UInt8)
  | 0x90 :: rest => some (.nop, rest)
  | 0xC3 :: rest => some (.ret, rest)
  | 0x0F :: rest => decodeEscape0F rest
  | 0x66 :: rest => decodePrefix66 rest
  | 0xF3 :: rest => decodePrefixF3 rest
  | 0x72 :: d :: rest => some (.jbRel8 d.toInt8, rest)
  | 0x73 :: d :: rest => some (.jaeRel8 d.toInt8, rest)
  | 0x74 :: d :: rest => some (.jzRel8 d.toInt8, rest)
  | 0x75 :: d :: rest => some (.jnzRel8 d.toInt8, rest)
  | 0xEB :: d :: rest => some (.jmpRel8 d.toInt8, rest)
  | 0xE9 :: rest =>
    match decodeInt32 rest with
    | some (d, rest') => some (.jmpRel32 d, rest')
    | none => none
  | 0x8B :: rest => decodeMovLoad32 0x40 rest
  | b :: op :: rest =>
    if isRexW b then
      decodeRexW b op rest
    else if isRexNoW b then
      decodeRexNoW b op rest
    else if 0x50 ≤ b && b ≤ 0x57 then
      match regOfCode (b - 0x50) with
      | some r => some (.pushReg r, op :: rest)
      | none => none
    else if 0x58 ≤ b && b ≤ 0x5F then
      match regOfCode (b - 0x58) with
      | some r => some (.popReg r, op :: rest)
      | none => none
    else if 0xB8 ≤ b && b ≤ 0xBF then
      decodeMovImm32NoRex b (op :: rest)
    else
      none
  | [b] =>
    if 0x50 ≤ b && b ≤ 0x57 then
      match regOfCode (b - 0x50) with
      | some r => some (.pushReg r, [])
      | none => none
    else if 0x58 ≤ b && b ≤ 0x5F then
      match regOfCode (b - 0x58) with
      | some r => some (.popReg r, [])
      | none => none
    else
      none
  | [] => none

def encodeProg : List Instr → List UInt8
  | [] => []
  | i :: rest => encodeInstr i ++ encodeProg rest

def decodeProgAux : Nat → List UInt8 → Option (List Instr)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, bs =>
    match decodeInstr bs with
    | some (i, rest) =>
      match decodeProgAux fuel rest with
      | some is => some (i :: is)
      | none => none
    | none => none

def decodeProg (bs : List UInt8) : Option (List Instr) :=
  decodeProgAux bs.length bs

theorem encodeInstr_nonempty (i : Instr) : 0 < (encodeInstr i).length := by
  cases i <;> simp [encodeInstr, encodeAluRR] <;> split <;> simp

private theorem regHi_is_bit (r : Reg) : regHi r = 0 ∨ regHi r = 1 := by
  cases r <;> decide

private theorem regLo_cases (r : Reg) :
    regLo r = 0 ∨ regLo r = 1 ∨ regLo r = 2 ∨ regLo r = 3 ∨
    regLo r = 4 ∨ regLo r = 5 ∨ regLo r = 6 ∨ regLo r = 7 := by
  cases r <;> decide

private theorem xmmCode_cases (x : Xmm) :
    xmmCode x = 0 ∨ xmmCode x = 1 ∨ xmmCode x = 2 ∨ xmmCode x = 3 ∨
    xmmCode x = 4 ∨ xmmCode x = 5 ∨ xmmCode x = 6 ∨ xmmCode x = 7 := by
  cases x <;> decide

private theorem rexByte_alu_parts (rHi bHi : UInt8) (hr : rHi = 0 ∨ rHi = 1) (hb : bHi = 0 ∨ bHi = 1) :
    ((rexByte 1 rHi bHi >>> 2) &&& 1) = rHi ∧
    (rexByte 1 rHi bHi &&& 1) = bHi ∧
    isRexW (rexByte 1 rHi bHi) = true := by
  rcases hr with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem rexByte0_parts (rHi bHi : UInt8) (hr : rHi = 0 ∨ rHi = 1) (hb : bHi = 0 ∨ bHi = 1) :
    ((rexByte 0 rHi bHi >>> 2) &&& 1) = rHi ∧
    (rexByte 0 rHi bHi &&& 1) = bHi ∧
    isRexW (rexByte 0 rHi bHi) = false ∧
    isRexNoW (rexByte 0 rHi bHi) = true := by
  rcases hr with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem modRmReg_parts (rLo bLo : UInt8)
    (hr : rLo = 0 ∨ rLo = 1 ∨ rLo = 2 ∨ rLo = 3 ∨ rLo = 4 ∨ rLo = 5 ∨ rLo = 6 ∨ rLo = 7)
    (hb : bLo = 0 ∨ bLo = 1 ∨ bLo = 2 ∨ bLo = 3 ∨ bLo = 4 ∨ bLo = 5 ∨ bLo = 6 ∨ bLo = 7) :
    (((0xC0 : UInt8) ||| (rLo <<< 3) ||| bLo) &&& 0xC0) = 0xC0 ∧
    ((((0xC0 : UInt8) ||| (rLo <<< 3) ||| bLo) >>> 3) &&& 7) = rLo ∧
    (((0xC0 : UInt8) ||| (rLo <<< 3) ||| bLo) &&& 7) = bLo := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

private theorem decodeRegPair_rex_modrm (regField rmField : Reg) :
    decodeRegPair (rexByte 1 (regHi regField) (regHi rmField)) (modRmReg regField rmField) =
      some (regField, rmField) := by
  have ⟨hRHi, hBHi, _⟩ := rexByte_alu_parts (regHi regField) (regHi rmField)
    (regHi_is_bit regField) (regHi_is_bit rmField)
  have ⟨hMod, hRLo, hBLo⟩ := modRmReg_parts (regLo regField) (regLo rmField)
    (regLo_cases regField) (regLo_cases rmField)
  simp only [decodeRegPair, modRmReg, hMod, hRHi, hBHi, hRLo, hBLo, regOfCode_combine,
    beq_self_eq_true, ↓reduceIte]

private theorem decodeXmmPair_modrm (dst src : Xmm) :
    decodeXmmPair (modRmXmm dst src) = some (dst, src) := by
  have ⟨hMod, hRLo, hBLo⟩ := modRmReg_parts (xmmCode dst) (xmmCode src)
    (xmmCode_cases dst) (xmmCode_cases src)
  simp only [decodeXmmPair, modRmXmm, hMod, hRLo, hBLo, xmmOfCode_xmmCode,
    beq_self_eq_true, ↓reduceIte]

private theorem modRmMem0_parts (rLo bLo : UInt8)
    (hr : rLo = 0 ∨ rLo = 1 ∨ rLo = 2 ∨ rLo = 3 ∨ rLo = 4 ∨ rLo = 5 ∨ rLo = 6 ∨ rLo = 7)
    (hb : bLo = 0 ∨ bLo = 1 ∨ bLo = 2 ∨ bLo = 3 ∨ bLo = 4 ∨ bLo = 5 ∨ bLo = 6 ∨ bLo = 7) :
    (((0x04 : UInt8) ||| (rLo <<< 3)) &&& 0xC0) = 0x00 ∧
    (((0x04 : UInt8) ||| (rLo <<< 3)) &&& 7) = 4 ∧
    ((((0x04 : UInt8) ||| (rLo <<< 3)) >>> 3) &&& 7) = rLo ∧
    (((0x45 : UInt8) ||| (rLo <<< 3)) &&& 0xC0) = 0x40 ∧
    (((0x45 : UInt8) ||| (rLo <<< 3)) &&& 7) = 5 ∧
    ((((0x45 : UInt8) ||| (rLo <<< 3)) >>> 3) &&& 7) = rLo ∧
    (((rLo <<< 3) ||| bLo) &&& 0xC0) = 0x00 ∧
    (((rLo <<< 3) ||| bLo) &&& 7) = bLo ∧
    ((((rLo <<< 3) ||| bLo) >>> 3) &&& 7) = rLo := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

private theorem decodeModRmMem0_encode (rLo : UInt8) (base : Reg) (rest : List UInt8)
    (hr : rLo = 0 ∨ rLo = 1 ∨ rLo = 2 ∨ rLo = 3 ∨ rLo = 4 ∨ rLo = 5 ∨ rLo = 6 ∨ rLo = 7) :
    decodeModRmMem0 (encodeModRmMem0 rLo base ++ rest) = some (rLo, regLo base, rest) := by
  have hB := regLo_cases base
  have hP := modRmMem0_parts rLo (regLo base) hr hB
  unfold encodeModRmMem0
  by_cases h4 : regLo base = 4
  · simp only [h4, beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      decodeModRmMem0, hP.1, hP.2.1, hP.2.2.1, ]
  · by_cases h5 : regLo base = 5
    · simp [h5, decodeModRmMem0, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1]
    · have hb4 : (regLo base == 4) = false := by simp [h4]
      have hb5 : (regLo base == 5) = false := by simp [h5]
      simp only [hb4, hb5, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        decodeModRmMem0, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2,
        beq_self_eq_true]

private theorem modRmDisp8_parts (rLo bLo : UInt8)
    (hr : rLo = 0 ∨ rLo = 1 ∨ rLo = 2 ∨ rLo = 3 ∨ rLo = 4 ∨ rLo = 5 ∨ rLo = 6 ∨ rLo = 7)
    (hb : bLo = 0 ∨ bLo = 1 ∨ bLo = 2 ∨ bLo = 3 ∨ bLo = 4 ∨ bLo = 5 ∨ bLo = 6 ∨ bLo = 7) :
    (((0x44 : UInt8) ||| (rLo <<< 3)) &&& 0xC0) = 0x40 ∧
    (((0x44 : UInt8) ||| (rLo <<< 3)) &&& 7) = 4 ∧
    ((((0x44 : UInt8) ||| (rLo <<< 3)) >>> 3) &&& 7) = rLo ∧
    (((0x40 : UInt8) ||| (rLo <<< 3) ||| bLo) &&& 0xC0) = 0x40 ∧
    (((0x40 : UInt8) ||| (rLo <<< 3) ||| bLo) &&& 7) = bLo ∧
    ((((0x40 : UInt8) ||| (rLo <<< 3) ||| bLo) >>> 3) &&& 7) = rLo := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

private theorem decodeModRmDisp8_encode (rLo : UInt8) (base : Reg) (disp : Int8) (rest : List UInt8)
    (hr : rLo = 0 ∨ rLo = 1 ∨ rLo = 2 ∨ rLo = 3 ∨ rLo = 4 ∨ rLo = 5 ∨ rLo = 6 ∨ rLo = 7) :
    decodeModRmDisp8 (encodeModRmDisp8 rLo base disp ++ rest) = some (rLo, regLo base, disp, rest) := by
  have hB := regLo_cases base
  have hP := modRmDisp8_parts rLo (regLo base) hr hB
  unfold encodeModRmDisp8
  by_cases h4 : regLo base = 4
  · simp only [h4, beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      decodeModRmDisp8, hP.1, hP.2.1, hP.2.2.1, show disp.toUInt8.toInt8 = disp from rfl]
  · have hb4 : (regLo base == 4) = false := by simp [h4]
    simp only [hb4, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      decodeModRmDisp8, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      beq_self_eq_true, show disp.toUInt8.toInt8 = disp from rfl]

private theorem decodeInstr_cons_rex (b op : UInt8) (rest : List UInt8)
    (h1 : b ≠ 0x90) (h2 : b ≠ 0xC3) (h3 : b ≠ 0x0F) (h4 : b ≠ 0x66) (h5 : b ≠ 0xF3)
    (h6 : b ≠ 0x72) (h7 : b ≠ 0x73) (h8 : b ≠ 0x74) (h9 : b ≠ 0x75)
    (h10 : b ≠ 0xEB) (h11 : b ≠ 0xE9) (h12 : b ≠ 0x8B) :
    decodeInstr (b :: op :: rest) =
      if isRexW b then decodeRexW b op rest
      else if isRexNoW b then decodeRexNoW b op rest
      else if 0x50 ≤ b && b ≤ 0x57 then
        match regOfCode (b - 0x50) with
        | some r => some (.pushReg r, op :: rest)
        | none => none
      else if 0x58 ≤ b && b ≤ 0x5F then
        match regOfCode (b - 0x58) with
        | some r => some (.popReg r, op :: rest)
        | none => none
      else if 0xB8 ≤ b && b ≤ 0xBF then
        decodeMovImm32NoRex b (op :: rest)
      else none := by
  unfold decodeInstr
  split <;> simp_all

private theorem decodeInstr_rexW_dispatch (rex op : UInt8) (rest : List UInt8)
    (hW : isRexW rex = true) :
    decodeInstr (rex :: op :: rest) = decodeRexW rex op rest := by
  have hNe : rex ≠ 0x90 ∧ rex ≠ 0xC3 ∧ rex ≠ 0x0F ∧ rex ≠ 0x66 ∧ rex ≠ 0xF3 ∧
      rex ≠ 0x72 ∧ rex ≠ 0x73 ∧ rex ≠ 0x74 ∧ rex ≠ 0x75 ∧
      rex ≠ 0xEB ∧ rex ≠ 0xE9 ∧ rex ≠ 0x8B := by
    simp only [isRexW, Bool.or_eq_true, beq_iff_eq] at hW
    rcases hW with ((rfl | rfl) | rfl) | rfl <;> decide
  rw [decodeInstr_cons_rex rex op rest hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2.1 hNe.2.2.2.2.1
    hNe.2.2.2.2.2.1 hNe.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.2.1
    hNe.2.2.2.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.2.2.2.2]
  simp [hW]

private theorem decodeInstr_rexNoW_dispatch (rex op : UInt8) (rest : List UInt8)
    (hNoW : isRexNoW rex = true) :
    decodeInstr (rex :: op :: rest) = decodeRexNoW rex op rest := by
  have hAll : isRexW rex = false ∧
      rex ≠ 0x90 ∧ rex ≠ 0xC3 ∧ rex ≠ 0x0F ∧ rex ≠ 0x66 ∧ rex ≠ 0xF3 ∧
      rex ≠ 0x72 ∧ rex ≠ 0x73 ∧ rex ≠ 0x74 ∧ rex ≠ 0x75 ∧
      rex ≠ 0xEB ∧ rex ≠ 0xE9 ∧ rex ≠ 0x8B := by
    simp only [isRexNoW, Bool.or_eq_true, beq_iff_eq] at hNoW
    rcases hNoW with ((rfl | rfl) | rfl) | rfl <;> decide
  rw [decodeInstr_cons_rex rex op rest hAll.2.1 hAll.2.2.1 hAll.2.2.2.1 hAll.2.2.2.2.1
    hAll.2.2.2.2.2.1 hAll.2.2.2.2.2.2.1 hAll.2.2.2.2.2.2.2.1 hAll.2.2.2.2.2.2.2.2.1
    hAll.2.2.2.2.2.2.2.2.2.1 hAll.2.2.2.2.2.2.2.2.2.2.1 hAll.2.2.2.2.2.2.2.2.2.2.2.1
    hAll.2.2.2.2.2.2.2.2.2.2.2.2]
  simp [hAll.1, hNoW]

private theorem decode_encode_alu (op : UInt8) (regField rmField : Reg) (rest : List UInt8)
    (hAlu : isAluOp op = true)
    (hNotImm : ¬(0xB8 ≤ op && op ≤ 0xBF) = true)
    (hNotOther : op ≠ 0x8D ∧ op ≠ 0x8B ∧ op ≠ 0x83 ∧ op ≠ 0xC1 ∧ op ≠ 0xFF ∧ op ≠ 0xF7 ∧ op ≠ 0x0F) :
    decodeInstr (encodeAluRR op regField rmField ++ rest) =
      match op with
      | 0x89 => some (.movReg rmField regField, rest)
      | 0x01 => some (.addReg rmField regField, rest)
      | 0x29 => some (.subReg rmField regField, rest)
      | 0x31 => some (.xorReg rmField regField, rest)
      | 0x21 => some (.andReg rmField regField, rest)
      | 0x09 => some (.orReg rmField regField, rest)
      | 0x39 => some (.cmpReg rmField regField, rest)
      | 0x85 => some (.testReg rmField regField, rest)
      | _ => none := by
  have ⟨_, _, hW⟩ := rexByte_alu_parts (regHi regField) (regHi rmField)
    (regHi_is_bit regField) (regHi_is_bit rmField)
  rw [encodeAluRR, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW, hNotImm, Bool.and_false, beq_iff_eq, hNotOther.2.1,
    hNotOther.2.2.2.2.2.2, hAlu, Bool.false_eq_true, ↓reduceIte,
    decodeAluOp, decodeRegPair_rex_modrm]
  simp only [isAluOp, Bool.or_eq_true, beq_iff_eq] at hAlu
  rcases hAlu with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl

private theorem decode_encode_movImm64 (dst : Reg) (imm : UInt64) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movImm64 dst imm) ++ rest) = some (.movImm64 dst imm, rest) := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hW : isRexW (rexByte 1 0 (regHi dst)) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRex : (rexByte 1 0 (regHi dst) == 0x48 || rexByte 1 0 (regHi dst) == 0x49) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hOp : (0xB8 ≤ 0xB8 + regLo dst && 0xB8 + regLo dst ≤ 0xBF) = true := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
  have hSub : (0xB8 + regLo dst) - 0xB8 = regLo dst := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
  have hBHi : (rexByte 1 0 (regHi dst) &&& 1) = regHi dst := by
    rcases hHi with h | h <;> simp [h] <;> decide
  simp only [encodeInstr, List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW, hRex, hOp, Bool.and_self, ↓reduceIte, decodeMovImm64, hBHi, hSub,
    regOfCode_combine, decode_encode_le64]

private theorem decode_encode_movImm32 (dst : Reg) (imm : UInt32) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movImm32 dst imm) ++ rest) = some (.movImm32 dst imm, rest) := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hOp : (0xB8 ≤ 0xB8 + regLo dst && 0xB8 + regLo dst ≤ 0xBF) = true := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
  have hSub : (0xB8 + regLo dst) - 0xB8 = regLo dst := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
  cases hD : regHi dst == 0
  · have hHi1 : regHi dst = 1 := by
      rcases hHi with h | h
      · simp [h] at hD
      · exact h
    have hCode : regOfCode (8 + regLo dst) = some dst := by
      have hComb := regOfCode_combine dst
      rw [hHi1] at hComb
      have hEq : ((1 : UInt8) <<< 3) ||| regLo dst = 8 + regLo dst := by
        rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
      rwa [hEq] at hComb
    simp only [encodeInstr, hD, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    rw [decodeInstr_rexNoW_dispatch 0x41 _ _ (by decide)]
    simp only [decodeRexNoW, beq_self_eq_true, hOp, Bool.and_self, ↓reduceIte,
      decodeMovImm32RexB, hSub, hCode, decode_encode_le32]
  · have hHi0 : regHi dst = 0 := by simpa using hD
    have hCode : regOfCode (regLo dst) = some dst := by
      have hComb := regOfCode_combine dst
      rw [hHi0] at hComb
      simpa using hComb
    have hProps : isRexW (0xB8 + regLo dst) = false ∧ isRexNoW (0xB8 + regLo dst) = false ∧
        ¬(0x50 ≤ 0xB8 + regLo dst && 0xB8 + regLo dst ≤ 0x57) = true ∧
        ¬(0x58 ≤ 0xB8 + regLo dst && 0xB8 + regLo dst ≤ 0x5F) = true ∧
        0xB8 + regLo dst ≠ 0x90 ∧ 0xB8 + regLo dst ≠ 0xC3 ∧ 0xB8 + regLo dst ≠ 0x0F ∧
        0xB8 + regLo dst ≠ 0x66 ∧ 0xB8 + regLo dst ≠ 0xF3 ∧ 0xB8 + regLo dst ≠ 0x72 ∧
        0xB8 + regLo dst ≠ 0x73 ∧ 0xB8 + regLo dst ≠ 0x74 ∧ 0xB8 + regLo dst ≠ 0x75 ∧
        0xB8 + regLo dst ≠ 0xEB ∧ 0xB8 + regLo dst ≠ 0xE9 ∧ 0xB8 + regLo dst ≠ 0x8B := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> first | rfl | decide
    have hTail : ∃ b0 bs, le32 imm ++ rest = b0 :: bs := by simp [le32]
    rcases hTail with ⟨b0, bs, hEq⟩
    have hDec : decodeLe32 (b0 :: bs) = some (imm, rest) := by
      rw [← hEq]; exact decode_encode_le32 imm rest
    simp only [encodeInstr, hD, ↓reduceIte, List.cons_append, List.nil_append, hEq]
    rw [decodeInstr_cons_rex _ _ _ hProps.2.2.2.2.1 hProps.2.2.2.2.2.1 hProps.2.2.2.2.2.2.1
      hProps.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.1
      hProps.2.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.2.2.1
      hProps.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hProps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp only [hProps.1, hProps.2.1, hProps.2.2.1, hProps.2.2.2.1, hOp,
      Bool.false_eq_true, ↓reduceIte, decodeMovImm32NoRex, hSub, hCode, hDec]

private theorem decode_encode_leaRipRel (dst : Reg) (disp : Int32) (rest : List UInt8) :
    decodeInstr (encodeInstr (.leaRipRel dst disp) ++ rest) = some (.leaRipRel dst disp, rest) := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hW : isRexW (rexByte 1 (regHi dst) 0) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRex : (rexByte 1 (regHi dst) 0 == 0x48 || rexByte 1 (regHi dst) 0 == 0x4C) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRHi : ((rexByte 1 (regHi dst) 0 >>> 2) &&& 1) = regHi dst := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hMask : (modRmRip dst &&& 0xC7) = 0x05 := by
    simp only [modRmRip]
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
  have hRLo : ((modRmRip dst >>> 3) &&& 7) = regLo dst := by
    simp only [modRmRip]
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
  simp only [encodeInstr, List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW, show ¬(0xB8 ≤ (0x8D : UInt8) && (0x8D : UInt8) ≤ 0xBF) = true by decide,
    Bool.and_false, beq_self_eq_true, hRex, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    decodeLea, hMask, hRHi, hRLo, regOfCode_combine, decode_encode_int32]

private theorem decode_encode_leaRspDisp8 (dst : Reg) (disp : Int8) (rest : List UInt8) :
    decodeInstr (encodeInstr (.leaRspDisp8 dst disp) ++ rest) = some (.leaRspDisp8 dst disp, rest) := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hW : isRexW (rexByte 1 (regHi dst) 0) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRex : (rexByte 1 (regHi dst) 0 == 0x48 || rexByte 1 (regHi dst) 0 == 0x4C) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRHi : ((rexByte 1 (regHi dst) 0 >>> 2) &&& 1) = regHi dst := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hIs44 : (((0x44 : UInt8) ||| (regLo dst <<< 3)) &&& 0xC7) = 0x44 := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
  have hRLo : ((((0x44 : UInt8) ||| (regLo dst <<< 3)) >>> 3) &&& 7) = regLo dst := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
  simp only [encodeInstr, List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp [decodeRexW, decodeLea, hRex, hIs44, hRHi, hRLo, regOfCode_combine,
    show disp.toUInt8.toInt8 = disp from rfl]

private theorem decode_encode_aluImm8 (ext : UInt8) (dst : Reg) (imm : Int8) (rest : List UInt8)
    (hExt : ext = 0 ∨ ext = 4 ∨ ext = 5 ∨ ext = 7) :
    decodeInstr ([rexByte 1 0 (regHi dst), 0x83, modRmExt ext dst, imm.toUInt8] ++ rest) =
      match ext with
      | 0 => some (.addImm8 dst imm, rest)
      | 4 => some (.andImm8 dst imm, rest)
      | 5 => some (.subImm8 dst imm, rest)
      | 7 => some (.cmpImm8 dst imm, rest)
      | _ => none := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hW : isRexW (rexByte 1 0 (regHi dst)) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRex : (rexByte 1 0 (regHi dst) == 0x48 || rexByte 1 0 (regHi dst) == 0x49) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hBHi : (rexByte 1 0 (regHi dst) &&& 1) = regHi dst := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hM : (modRmExt ext dst &&& 0xC0) = 0xC0 ∧
      ((modRmExt ext dst >>> 3) &&& 7) = ext ∧
      (modRmExt ext dst &&& 7) = regLo dst := by
    simp only [modRmExt]
    rcases hExt with rfl | rfl | rfl | rfl <;>
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> first | rfl | decide
  simp only [List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW, show ¬(0xB8 ≤ (0x83 : UInt8) && (0x83 : UInt8) ≤ 0xBF) = true by decide,
    Bool.and_false, beq_iff_eq, show (0x83 : UInt8) ≠ 0x8B by decide, hRex,
    Bool.false_eq_true, ↓reduceIte, decodeAluImm8, hM.1, hM.2.1, hM.2.2, hBHi,
    regOfCode_combine, show imm.toUInt8.toInt8 = imm from rfl]
  rcases hExt with rfl | rfl | rfl | rfl <;> rfl

private theorem decode_encode_shiftImm8 (ext : UInt8) (dst : Reg) (imm : UInt8) (rest : List UInt8)
    (hExt : ext = 4 ∨ ext = 5) :
    decodeInstr ([rexByte 1 0 (regHi dst), 0xC1, modRmExt ext dst, imm] ++ rest) =
      match ext with
      | 4 => some (.shlImm8 dst imm, rest)
      | 5 => some (.shrImm8 dst imm, rest)
      | _ => none := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hW : isRexW (rexByte 1 0 (regHi dst)) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRex : (rexByte 1 0 (regHi dst) == 0x48 || rexByte 1 0 (regHi dst) == 0x49) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hBHi : (rexByte 1 0 (regHi dst) &&& 1) = regHi dst := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hM : (modRmExt ext dst &&& 0xC0) = 0xC0 ∧
      ((modRmExt ext dst >>> 3) &&& 7) = ext ∧
      (modRmExt ext dst &&& 7) = regLo dst := by
    simp only [modRmExt]
    rcases hExt with rfl | rfl <;>
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> first | rfl | decide
  simp only [List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW, show ¬(0xB8 ≤ (0xC1 : UInt8) && (0xC1 : UInt8) ≤ 0xBF) = true by decide,
    Bool.and_false, beq_iff_eq, show (0xC1 : UInt8) ≠ 0x8B by decide, hRex, Bool.false_eq_true, ↓reduceIte,
    decodeShiftImm8, hM.1, hM.2.1, hM.2.2, hBHi, regOfCode_combine]
  rcases hExt with rfl | rfl <;> rfl

private theorem decode_encode_incDec (ext : UInt8) (dst : Reg) (rest : List UInt8)
    (hExt : ext = 0 ∨ ext = 1) :
    decodeInstr ([rexByte 1 0 (regHi dst), 0xFF, modRmExt ext dst] ++ rest) =
      match ext with
      | 0 => some (.incReg dst, rest)
      | 1 => some (.decReg dst, rest)
      | _ => none := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hW : isRexW (rexByte 1 0 (regHi dst)) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRex : (rexByte 1 0 (regHi dst) == 0x48 || rexByte 1 0 (regHi dst) == 0x49) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hBHi : (rexByte 1 0 (regHi dst) &&& 1) = regHi dst := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hM : (modRmExt ext dst &&& 0xC0) = 0xC0 ∧
      ((modRmExt ext dst >>> 3) &&& 7) = ext ∧
      (modRmExt ext dst &&& 7) = regLo dst := by
    simp only [modRmExt]
    rcases hExt with rfl | rfl <;>
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> first | rfl | decide
  simp only [List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW, show ¬(0xB8 ≤ (0xFF : UInt8) && (0xFF : UInt8) ≤ 0xBF) = true by decide,
    Bool.and_false, beq_iff_eq, show (0xFF : UInt8) ≠ 0x8B by decide, hRex, Bool.false_eq_true, ↓reduceIte,
    decodeIncDec, hM.1, hM.2.1, hM.2.2, hBHi, regOfCode_combine]
  rcases hExt with rfl | rfl <;> rfl

private theorem decode_encode_divReg (src : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.divReg src) ++ rest) = some (.divReg src, rest) := by
  have hHi := regHi_is_bit src
  have hLo := regLo_cases src
  have hW : isRexW (rexByte 1 0 (regHi src)) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hRex : (rexByte 1 0 (regHi src) == 0x48 || rexByte 1 0 (regHi src) == 0x49) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hBHi : (rexByte 1 0 (regHi src) &&& 1) = regHi src := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hM : (modRmExt 6 src &&& 0xC0) = 0xC0 ∧
      ((modRmExt 6 src >>> 3) &&& 7) = 6 ∧
      (modRmExt 6 src &&& 7) = regLo src := by
    simp only [modRmExt]
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> first | rfl | decide
  simp only [encodeInstr, List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW, show ¬(0xB8 ≤ (0xF7 : UInt8) && (0xF7 : UInt8) ≤ 0xBF) = true by decide,
    Bool.and_false, beq_iff_eq, show (0xF7 : UInt8) ≠ 0x8B by decide, hRex, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    decodeDiv, hM.1, hM.2.1, hM.2.2, hBHi, regOfCode_combine, beq_self_eq_true]
  try simp []

private theorem decode_encode_bsfReg (dst src : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.bsfReg dst src) ++ rest) = some (.bsfReg dst src, rest) := by
  have ⟨_, _, hW⟩ := rexByte_alu_parts (regHi dst) (regHi src) (regHi_is_bit dst) (regHi_is_bit src)
  simp only [encodeInstr, List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp [decodeRexW, decodeBsf, decodeRegPair_rex_modrm]

private theorem decode_encode_pushReg (r : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.pushReg r) ++ rest) = some (.pushReg r, rest) := by
  have hHi := regHi_is_bit r
  have hLo := regLo_cases r
  cases hD : regHi r == 0
  · have hHi1 : regHi r = 1 := by
      rcases hHi with h | h
      · simp [h] at hD
      · exact h
    have hCode : regOfCode (8 + regLo r) = some r := by
      have hComb := regOfCode_combine r
      rw [hHi1] at hComb
      have hEq : ((1 : UInt8) <<< 3) ||| regLo r = 8 + regLo r := by
        rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
      rwa [hEq] at hComb
    have hOp : (0x50 ≤ 0x50 + regLo r && 0x50 + regLo r ≤ 0x57) = true := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    have hSub : (0x50 + regLo r) - 0x50 = regLo r := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    simp only [encodeInstr, hD, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    rw [decodeInstr_rexNoW_dispatch 0x41 _ _ (by decide)]
    simp only [decodeRexNoW, beq_self_eq_true, hOp,
      show ¬(0xB8 ≤ 0x50 + regLo r && 0x50 + regLo r ≤ 0xBF) = true by
        rcases hLo with h | h | h | h | h | h | h | h <;> simp [h],
      Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hSub, hCode]
  · have hHi0 : regHi r = 0 := by simpa using hD
    have hCode : regOfCode (regLo r) = some r := by
      have hComb := regOfCode_combine r
      rw [hHi0] at hComb
      simpa using hComb
    have hOp : (0x50 ≤ 0x50 + regLo r && 0x50 + regLo r ≤ 0x57) = true := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    have hSub : (0x50 + regLo r) - 0x50 = regLo r := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    have hProps : isRexW (0x50 + regLo r) = false ∧ isRexNoW (0x50 + regLo r) = false ∧
        0x50 + regLo r ≠ 0x90 ∧ 0x50 + regLo r ≠ 0xC3 ∧ 0x50 + regLo r ≠ 0x0F ∧
        0x50 + regLo r ≠ 0x66 ∧ 0x50 + regLo r ≠ 0xF3 ∧ 0x50 + regLo r ≠ 0x72 ∧
        0x50 + regLo r ≠ 0x73 ∧ 0x50 + regLo r ≠ 0x74 ∧ 0x50 + regLo r ≠ 0x75 ∧
        0x50 + regLo r ≠ 0xEB ∧ 0x50 + regLo r ≠ 0xE9 ∧ 0x50 + regLo r ≠ 0x8B := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> first | rfl | decide
    simp only [encodeInstr, hD, ↓reduceIte, List.cons_append, List.nil_append]
    cases rest with
    | nil =>
      unfold decodeInstr
      split <;> simp_all
    | cons b bs =>
      rw [decodeInstr_cons_rex _ _ _ hProps.2.2.1 hProps.2.2.2.1 hProps.2.2.2.2.1
        hProps.2.2.2.2.2.1 hProps.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.1
        hProps.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.1
        hProps.2.2.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.2.2.1
        hProps.2.2.2.2.2.2.2.2.2.2.2.2.2]
      simp only [hProps.1, hProps.2.1, hOp, hSub, hCode, Bool.false_eq_true, ↓reduceIte]

private theorem decode_encode_popReg (r : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.popReg r) ++ rest) = some (.popReg r, rest) := by
  have hHi := regHi_is_bit r
  have hLo := regLo_cases r
  cases hD : regHi r == 0
  · have hHi1 : regHi r = 1 := by
      rcases hHi with h | h
      · simp [h] at hD
      · exact h
    have hCode : regOfCode (8 + regLo r) = some r := by
      have hComb := regOfCode_combine r
      rw [hHi1] at hComb
      have hEq : ((1 : UInt8) <<< 3) ||| regLo r = 8 + regLo r := by
        rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
      rwa [hEq] at hComb
    have hOp : (0x58 ≤ 0x58 + regLo r && 0x58 + regLo r ≤ 0x5F) = true := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    have hSub : (0x58 + regLo r) - 0x58 = regLo r := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    simp only [encodeInstr, hD, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    rw [decodeInstr_rexNoW_dispatch 0x41 _ _ (by decide)]
    simp only [decodeRexNoW, beq_self_eq_true, hOp,
      show ¬(0xB8 ≤ 0x58 + regLo r && 0x58 + regLo r ≤ 0xBF) = true by
        rcases hLo with h | h | h | h | h | h | h | h <;> simp [h],
      show ¬(0x50 ≤ 0x58 + regLo r && 0x58 + regLo r ≤ 0x57) = true by
        rcases hLo with h | h | h | h | h | h | h | h <;> simp [h],
      Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hSub, hCode]
  · have hHi0 : regHi r = 0 := by simpa using hD
    have hCode : regOfCode (regLo r) = some r := by
      have hComb := regOfCode_combine r
      rw [hHi0] at hComb
      simpa using hComb
    have hOp : (0x58 ≤ 0x58 + regLo r && 0x58 + regLo r ≤ 0x5F) = true := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    have hSub : (0x58 + regLo r) - 0x58 = regLo r := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h]
    have hProps : isRexW (0x58 + regLo r) = false ∧ isRexNoW (0x58 + regLo r) = false ∧
        ¬(0x50 ≤ 0x58 + regLo r && 0x58 + regLo r ≤ 0x57) = true ∧
        0x58 + regLo r ≠ 0x90 ∧ 0x58 + regLo r ≠ 0xC3 ∧ 0x58 + regLo r ≠ 0x0F ∧
        0x58 + regLo r ≠ 0x66 ∧ 0x58 + regLo r ≠ 0xF3 ∧ 0x58 + regLo r ≠ 0x72 ∧
        0x58 + regLo r ≠ 0x73 ∧ 0x58 + regLo r ≠ 0x74 ∧ 0x58 + regLo r ≠ 0x75 ∧
        0x58 + regLo r ≠ 0xEB ∧ 0x58 + regLo r ≠ 0xE9 ∧ 0x58 + regLo r ≠ 0x8B := by
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> first | rfl | decide
    simp only [encodeInstr, hD, ↓reduceIte, List.cons_append, List.nil_append]
    cases rest with
    | nil =>
      simp only [decodeInstr]
      rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] at hCode ⊢ <;> simp [hCode]
    | cons b bs =>
      rw [decodeInstr_cons_rex _ _ _ hProps.2.2.2.1 hProps.2.2.2.2.1 hProps.2.2.2.2.2.1
        hProps.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.1
        hProps.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.2.1
        hProps.2.2.2.2.2.2.2.2.2.2.2.2.1 hProps.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hProps.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      simp only [hProps.1, hProps.2.1, hProps.2.2.1, hOp, hSub, hCode, Bool.false_eq_true, ↓reduceIte]

private theorem decode_encode_movLoad64RspDisp8 (dst : Reg) (disp : Int8) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movLoad64RspDisp8 dst disp) ++ rest) =
      some (.movLoad64RspDisp8 dst disp, rest) := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have ⟨hRHi, hBHi, hW⟩ := rexByte_alu_parts (regHi dst) 0 hHi (Or.inl rfl)
  have hMask : (((0x44 : UInt8) ||| (regLo dst <<< 3)) &&& 0xC7) = 0x44 := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
  have hRLo : ((((0x44 : UInt8) ||| (regLo dst <<< 3)) >>> 3) &&& 7) = regLo dst := by
    rcases hLo with h | h | h | h | h | h | h | h <;> simp [h] <;> rfl
  simp only [encodeInstr, List.cons_append, List.nil_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp [decodeRexW, decodeMovLoad64, hBHi, hRHi, hMask, hRLo,
    regOfCode_combine, show disp.toUInt8.toInt8 = disp from rfl]

private theorem decode_encode_movLoad64Disp8 (dst base : Reg) (disp : Int8) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movLoad64Disp8 dst base disp) ++ rest) =
      some (.movLoad64Disp8 dst base disp, rest) := by
  have hDHi := regHi_is_bit dst
  have hDLo := regLo_cases dst
  by_cases hRsp : base = .rsp
  · subst hRsp
    have ⟨hRHi, hBHi, hW⟩ := rexByte_alu_parts (regHi dst) 0 hDHi (Or.inl rfl)
    have hIs84 : (((0x84 : UInt8) ||| (regLo dst <<< 3)) &&& 0xC7) = 0x84 := by
      rcases hDLo with h | h | h | h | h | h | h | h <;> simp [h] <;> decide
    have hRLo : ((((0x84 : UInt8) ||| (regLo dst <<< 3)) >>> 3) &&& 7) = regLo dst := by
      rcases hDLo with h | h | h | h | h | h | h | h <;> simp [h] <;> decide
    have hTail : ∃ b0 bs, encodeInt32 disp.toInt32 ++ rest = b0 :: bs := by
      simp [encodeInt32, le32]
    rcases hTail with ⟨b0, bs, hEq⟩
    have hDec : decodeInt32 (b0 :: bs) = some (disp.toInt32, rest) := by
      rw [← hEq]; exact decode_encode_int32 disp.toInt32 rest
    simp only [encodeInstr, show (Reg.rsp == Reg.rsp) = true by decide, ↓reduceIte,
      List.cons_append, List.nil_append, hEq]
    rw [decodeInstr_rexW_dispatch _ _ _ hW]
    simp [decodeRexW, decodeMovLoad64, hBHi, hRHi, hIs84,
      hRLo, regOfCode_combine, hDec]
  · have ⟨hRHi, hBHi, hW⟩ := rexByte_alu_parts (regHi dst) (regHi base) hDHi (regHi_is_bit base)
    have hNe : ¬(regHi base = 0 ∧ regLo base = 4) := by
      intro ⟨h0, h4⟩
      apply hRsp
      cases base <;> simp [regHi, regLo, regCode] at h0 h4 ⊢ <;> contradiction
    have hBranch : ¬(regHi base = 0 ∧
        (match encodeModRmDisp8 (regLo dst) base disp with
        | modrm :: _ => (modrm &&& 0xC7) = 0x44
        | [] => False)) := by
      intro ⟨h0, hM⟩
      have hNot4 : regLo base ≠ 4 := fun h4 => hNe ⟨h0, h4⟩
      unfold encodeModRmDisp8 at hM
      have hb4 : (regLo base == 4) = false := by simp [hNot4]
      simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hM
      have hModBad : (((0x40 : UInt8) ||| (regLo dst <<< 3) ||| regLo base) &&& 0xC7) ≠ 0x44 ∧
          (((0x40 : UInt8) ||| (regLo dst <<< 3) ||| regLo base) &&& 0xC7) ≠ 0x84 := by
        have hBLo := regLo_cases base
        rcases hBLo with hb | hb | hb | hb | hb | hb | hb | hb
        all_goals (
          first
          | exact absurd hb hNot4
          | (rcases hDLo with hd | hd | hd | hd | hd | hd | hd | hd <;>
             simp only [hb, hd] <;> decide))
      exact hModBad.1 hM
    have hNot84 : ¬(regHi base = 0 ∧
        (match encodeModRmDisp8 (regLo dst) base disp with
        | modrm :: _ => (modrm &&& 0xC7) = 0x84
        | [] => False)) := by
      intro ⟨h0, hM⟩
      have hNot4 : regLo base ≠ 4 := fun h4 => hNe ⟨h0, h4⟩
      unfold encodeModRmDisp8 at hM
      have hb4 : (regLo base == 4) = false := by simp [hNot4]
      simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hM
      have hModBad : (((0x40 : UInt8) ||| (regLo dst <<< 3) ||| regLo base) &&& 0xC7) ≠ 0x44 ∧
          (((0x40 : UInt8) ||| (regLo dst <<< 3) ||| regLo base) &&& 0xC7) ≠ 0x84 := by
        have hBLo := regLo_cases base
        rcases hBLo with hb | hb | hb | hb | hb | hb | hb | hb
        all_goals (
          first
          | exact absurd hb hNot4
          | (rcases hDLo with hd | hd | hd | hd | hd | hd | hd | hd <;>
             simp only [hb, hd] <;> decide))
      exact hModBad.2 hM
    have hEncCons : ∃ m ms, encodeModRmDisp8 (regLo dst) base disp = m :: ms := by
      unfold encodeModRmDisp8; split <;> simp
    rcases hEncCons with ⟨m, ms, hE⟩
    have hDecDisp : decodeModRmDisp8 (m :: (ms ++ rest)) = some (regLo dst, regLo base, disp, rest) := by
      have h := decodeModRmDisp8_encode (regLo dst) base disp rest hDLo
      rwa [hE, List.cons_append] at h
    have hNot44' : ¬(regHi base = 0 ∧ (m &&& 0xC7) = 0x44) := by
      intro ⟨h0, h44⟩; apply hBranch; exact ⟨h0, by rw [hE]; exact h44⟩
    have hNot84' : ¬(regHi base = 0 ∧ (m &&& 0xC7) = 0x84) := by
      intro ⟨h0, h84⟩; apply hNot84; exact ⟨h0, by rw [hE]; exact h84⟩
    have hF1 : ((regHi base == 0) && ((m &&& 0xC7) == 0x44)) = false := by
      rw [Bool.and_eq_false_iff]; by_cases h : regHi base = 0
      · right; simp [show (m &&& 0xC7) ≠ 0x44 from fun hm => hNot44' ⟨h, hm⟩]
      · left; simp [h]
    have hF2 : ((regHi base == 0) && ((m &&& 0xC7) == 0x84)) = false := by
      rw [Bool.and_eq_false_iff]; by_cases h : regHi base = 0
      · right; simp [show (m &&& 0xC7) ≠ 0x84 from fun hm => hNot84' ⟨h, hm⟩]
      · left; simp [h]
    have hBaseNe : (base == .rsp) = false := by cases base <;> simp_all <;> decide
    simp only [encodeInstr, hBaseNe, Bool.false_eq_true, ↓reduceIte, hE,
      List.cons_append, List.nil_append]
    rw [decodeInstr_rexW_dispatch _ _ _ hW]
    simp only [decodeRexW, show ¬(0xB8 ≤ (0x8B : UInt8) && (0x8B : UInt8) ≤ 0xBF) = true by decide,
      Bool.and_false, show ((0x8B : UInt8) == 0x8D) = false by decide,
      Bool.false_and, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, decodeMovLoad64,
      hBHi, hRHi, hF1, hF2, hDecDisp, regOfCode_combine]

private theorem decode_encode_movLoad32Disp8 (dst base : Reg) (disp : Int8) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movLoad32Disp8 dst base disp) ++ rest) =
      some (.movLoad32Disp8 dst base disp, rest) := by
  have hDHi := regHi_is_bit dst
  have hBHi := regHi_is_bit base
  have hDLo := regLo_cases dst
  have hDec := decodeModRmDisp8_encode (regLo dst) base disp rest hDLo
  cases hBoth : (regHi dst == 0 && regHi base == 0)
  · have ⟨hRHi, hBHi', hNotW, hNoW⟩ := rexByte0_parts (regHi dst) (regHi base) hDHi hBHi
    have hNe40 : rexByte 0 (regHi dst) (regHi base) ≠ 0x40 := by
      rcases hDHi with hd | hd <;> rcases hBHi with hb | hb <;> simp_all <;> decide
    simp only [encodeInstr, hBoth, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    rw [decodeInstr_rexNoW_dispatch _ _ _ hNoW]
    simp [decodeRexNoW, hNe40, decodeMovLoad32, hRHi, hBHi', hDec, regOfCode_combine]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hBoth
    simp only [encodeInstr, hBoth.1, hBoth.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.cons_append, decodeInstr, decodeMovLoad32, hDec]
    have hR : regOfCode (regLo dst) = some dst := by
      have hc := regOfCode_combine dst; rw [hBoth.1] at hc; simpa using hc
    have hB : regOfCode (regLo base) = some base := by
      have hc := regOfCode_combine base; rw [hBoth.2] at hc; simpa using hc
    simp only [show (((0x40 : UInt8) >>> 2) &&& 1) = 0 by decide,
      show ((0x40 : UInt8) &&& 1) = 0 by decide,
      show ((0 : UInt8) <<< 3) = 0 by decide,
      UInt8.zero_or, hR, hB]

private theorem decode_encode_movLoad8 (dst base : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movLoad8 dst base) ++ rest) = some (.movLoad8 dst base, rest) := by
  have hDHi := regHi_is_bit dst
  have hBHi := regHi_is_bit base
  have hDLo := regLo_cases dst
  have hDec := decodeModRmMem0_encode (regLo dst) base rest hDLo
  cases hBoth : (regHi dst == 0 && regHi base == 0)
  · have ⟨hRHi, hBHi', hNotW, hNoW⟩ := rexByte0_parts (regHi dst) (regHi base) hDHi hBHi
    have hNe40 : rexByte 0 (regHi dst) (regHi base) ≠ 0x40 := by
      rcases hDHi with hd | hd <;> rcases hBHi with hb | hb <;> simp_all <;> decide
    simp only [encodeInstr, hBoth, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    rw [decodeInstr_rexNoW_dispatch _ _ _ hNoW]
    simp [decodeRexNoW, hNe40, decodeMovLoad8, hRHi, hBHi', hDec, regOfCode_combine]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hBoth
    simp only [encodeInstr, hBoth.1, hBoth.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.cons_append, decodeInstr, decodeEscape0F, decodeMovLoad8, hDec]
    have hR : regOfCode (regLo dst) = some dst := by
      have hc := regOfCode_combine dst; rw [hBoth.1] at hc; simpa using hc
    have hB : regOfCode (regLo base) = some base := by
      have hc := regOfCode_combine base; rw [hBoth.2] at hc; simpa using hc
    simp only [show (((0x40 : UInt8) >>> 2) &&& 1) = 0 by decide,
      show ((0x40 : UInt8) &&& 1) = 0 by decide,
      show ((0 : UInt8) <<< 3) = 0 by decide,
      UInt8.zero_or, hR, hB]

private theorem decode_encode_movStore8 (base src : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movStore8 base src) ++ rest) = some (.movStore8 base src, rest) := by
  have hSHi := regHi_is_bit src
  have hBHi := regHi_is_bit base
  have hSLo := regLo_cases src
  have ⟨hRHi, hBHi', _, hNoW⟩ := rexByte0_parts (regHi src) (regHi base) hSHi hBHi
  have hDec := decodeModRmMem0_encode (regLo src) base rest hSLo
  simp only [encodeInstr, List.cons_append]
  rw [decodeInstr_rexNoW_dispatch _ _ _ hNoW]
  simp only [decodeRexNoW, beq_self_eq_true,
    show ¬(0xB8 ≤ (0x88 : UInt8) && (0x88 : UInt8) ≤ 0xBF) = true by decide,
    show ¬(0x50 ≤ (0x88 : UInt8) && (0x88 : UInt8) ≤ 0x57) = true by decide,
    show ¬(0x58 ≤ (0x88 : UInt8) && (0x88 : UInt8) ≤ 0x5F) = true by decide,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, decodeMovStore8, hRHi, hBHi', hDec,
    regOfCode_combine]

private theorem decodeRegPair_mem0_none (rex : UInt8) (rLo : UInt8) (base : Reg) (rest : List UInt8)
    (hr : rLo = 0 ∨ rLo = 1 ∨ rLo = 2 ∨ rLo = 3 ∨ rLo = 4 ∨ rLo = 5 ∨ rLo = 6 ∨ rLo = 7) :
    match encodeModRmMem0 rLo base ++ rest with
    | modrm :: _ => decodeRegPair rex modrm = none
    | [] => False := by
  have hMod : (encodeModRmMem0 rLo base).headD 0 &&& 0xC0 ≠ 0xC0 := by
    unfold encodeModRmMem0
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases base <;> decide
  cases h : encodeModRmMem0 rLo base with
  | nil =>
    unfold encodeModRmMem0 at h
    split at h
    · simp at h
    · split at h <;> simp at h
  | cons m ms =>
    simp only [List.cons_append, decodeRegPair]
    rw [h] at hMod
    simp only [List.headD_cons] at hMod
    simp [hMod]

private theorem decode_encode_movStore64 (base src : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movStore64 base src) ++ rest) = some (.movStore64 base src, rest) := by
  have hSHi := regHi_is_bit src
  have hBHi := regHi_is_bit base
  have hSLo := regLo_cases src
  have ⟨hRHi, hBHi', hW⟩ := rexByte_alu_parts (regHi src) (regHi base) hSHi hBHi
  have hDec := decodeModRmMem0_encode (regLo src) base rest hSLo
  have hNone := decodeRegPair_mem0_none (rexByte 1 (regHi src) (regHi base)) (regLo src) base rest hSLo
  simp only [encodeInstr, List.cons_append]
  rw [decodeInstr_rexW_dispatch _ _ _ hW]
  simp only [decodeRexW,
    show ¬(0xB8 ≤ (0x89 : UInt8) && (0x89 : UInt8) ≤ 0xBF) = true by decide,
    show ((0x89 : UInt8) == 0x8D) = false by decide,
    show ((0x89 : UInt8) == 0x8B) = false by decide,
    show ((0x89 : UInt8) == 0x83) = false by decide,
    show ((0x89 : UInt8) == 0xC1) = false by decide,
    show ((0x89 : UInt8) == 0xFF) = false by decide,
    show ((0x89 : UInt8) == 0xF7) = false by decide,
    show ((0x89 : UInt8) == 0x0F) = false by decide,
    show isAluOp 0x89 = true by decide,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases h : encodeModRmMem0 (regLo src) base with
  | nil =>
    unfold encodeModRmMem0 at h
    split at h
    · simp at h
    · split at h <;> simp at h
  | cons m ms =>
    simp only [List.cons_append] at hNone hDec ⊢
    rw [h] at hNone hDec
    simp only [List.cons_append] at hNone hDec
    simp only [decodeAluOp, hNone, beq_self_eq_true, ↓reduceIte, hDec, hRHi, hBHi', regOfCode_combine]

private theorem decode_encode_movqToXmm (dst : Xmm) (src : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movqToXmm dst src) ++ rest) = some (.movqToXmm dst src, rest) := by
  have hHi := regHi_is_bit src
  have hLo := regLo_cases src
  have hX := xmmCode_cases dst
  have hRex : (rexByte 1 0 (regHi src) == 0x48 || rexByte 1 0 (regHi src) == 0x49) = true := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hNe0F : rexByte 1 0 (regHi src) ≠ 0x0F := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hNe44 : rexByte 1 0 (regHi src) ≠ 0x44 := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have hBHi : (rexByte 1 0 (regHi src) &&& 1) = regHi src := by
    rcases hHi with h | h <;> simp [h] <;> decide
  have ⟨hMod, hRLo, hBLo⟩ := modRmReg_parts (xmmCode dst) (regLo src) hX hLo
  simp only [encodeInstr, List.cons_append, List.nil_append, decodeInstr]
  unfold decodePrefix66
  split
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · rename_i _ _ _ _ heq
    cases heq
    simp only [hRex, hMod, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      hBHi, hRLo, hBLo, xmmOfCode_xmmCode, regOfCode_combine]
  · simp_all

private theorem decode_encode_movdquLoad (dst : Xmm) (base : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movdquLoad dst base) ++ rest) = some (.movdquLoad dst base, rest) := by
  have hHi := regHi_is_bit base
  have hX := xmmCode_cases dst
  have hDec := decodeModRmMem0_encode (xmmCode dst) base rest hX
  cases hD : regHi base == 0
  · have hHi1 : regHi base = 1 := by
      rcases hHi with h | h
      · simp [h] at hD
      · exact h
    have hCode : regOfCode ((8 : UInt8) ||| regLo base) = some base := by
      have hc := regOfCode_combine base
      rw [hHi1] at hc
      exact hc
    simp only [encodeInstr, hD, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      decodeInstr, decodePrefixF3, hDec, xmmOfCode_xmmCode, hCode]
  · have hHi0 : regHi base = 0 := by simpa using hD
    have hCode : regOfCode (regLo base) = some base := by
      have hc := regOfCode_combine base
      rw [hHi0] at hc
      simpa using hc
    simp only [encodeInstr, hD, ↓reduceIte, List.cons_append,
      decodeInstr, decodePrefixF3, hDec, xmmOfCode_xmmCode, hCode]

private theorem decode_encode_pmovmskb (dst : Reg) (src : Xmm) (rest : List UInt8) :
    decodeInstr (encodeInstr (.pmovmskb dst src) ++ rest) = some (.pmovmskb dst src, rest) := by
  have hHi := regHi_is_bit dst
  have hLo := regLo_cases dst
  have hX := xmmCode_cases src
  have ⟨hMod, hRLo, hBLo⟩ := modRmReg_parts (regLo dst) (xmmCode src) hLo hX
  cases hD : regHi dst == 0
  · have hHi1 : regHi dst = 1 := by
      rcases hHi with h | h
      · simp [h] at hD
      · exact h
    have hCode : regOfCode ((8 : UInt8) ||| regLo dst) = some dst := by
      have hc := regOfCode_combine dst
      rw [hHi1] at hc
      exact hc
    simp only [encodeInstr, hD, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      decodeInstr, decodePrefix66, hMod, hRLo, hBLo, beq_self_eq_true, hCode, xmmOfCode_xmmCode]
  · have hHi0 : regHi dst = 0 := by simpa using hD
    have hCode : regOfCode (regLo dst) = some dst := by
      have hc := regOfCode_combine dst
      rw [hHi0] at hc
      simpa using hc
    simp only [encodeInstr, hD, ↓reduceIte, List.cons_append, List.nil_append,
      decodeInstr, decodePrefix66, hMod, hRLo, hBLo, beq_self_eq_true, hCode, xmmOfCode_xmmCode]

theorem decode_encode_instr (i : Instr) (rest : List UInt8) :
    decodeInstr (encodeInstr i ++ rest) = some (i, rest) := by
  cases i with
  | nop => rfl
  | ret => rfl
  | syscall => rfl
  | jbRel8 d => simp [encodeInstr, decodeInstr, show d.toUInt8.toInt8 = d from rfl]
  | jaeRel8 d => simp [encodeInstr, decodeInstr, show d.toUInt8.toInt8 = d from rfl]
  | jzRel8 d => simp [encodeInstr, decodeInstr, show d.toUInt8.toInt8 = d from rfl]
  | jnzRel8 d => simp [encodeInstr, decodeInstr, show d.toUInt8.toInt8 = d from rfl]
  | jmpRel8 d => simp [encodeInstr, decodeInstr, show d.toUInt8.toInt8 = d from rfl]
  | jmpRel32 d => simp [encodeInstr, decodeInstr, decode_encode_int32]
  | jzRel32 d => simp [encodeInstr, decodeInstr, decodeEscape0F, decode_encode_int32]
  | jnzRel32 d => simp [encodeInstr, decodeInstr, decodeEscape0F, decode_encode_int32]
  | movImm64 dst imm => exact decode_encode_movImm64 dst imm rest
  | movImm32 dst imm => exact decode_encode_movImm32 dst imm rest
  | movReg dst src =>
    exact decode_encode_alu 0x89 src dst rest (by decide) (by decide) (by decide)
  | addReg dst src =>
    exact decode_encode_alu 0x01 src dst rest (by decide) (by decide) (by decide)
  | subReg dst src =>
    exact decode_encode_alu 0x29 src dst rest (by decide) (by decide) (by decide)
  | xorReg dst src =>
    exact decode_encode_alu 0x31 src dst rest (by decide) (by decide) (by decide)
  | andReg dst src =>
    exact decode_encode_alu 0x21 src dst rest (by decide) (by decide) (by decide)
  | orReg dst src =>
    exact decode_encode_alu 0x09 src dst rest (by decide) (by decide) (by decide)
  | cmpReg a b =>
    exact decode_encode_alu 0x39 b a rest (by decide) (by decide) (by decide)
  | testReg a b =>
    exact decode_encode_alu 0x85 b a rest (by decide) (by decide) (by decide)
  | addImm8 dst imm => exact decode_encode_aluImm8 0 dst imm rest (by decide)
  | andImm8 dst imm => exact decode_encode_aluImm8 4 dst imm rest (by decide)
  | subImm8 dst imm => exact decode_encode_aluImm8 5 dst imm rest (by decide)
  | cmpImm8 dst imm => exact decode_encode_aluImm8 7 dst imm rest (by decide)
  | shlImm8 dst imm => exact decode_encode_shiftImm8 4 dst imm rest (by decide)
  | shrImm8 dst imm => exact decode_encode_shiftImm8 5 dst imm rest (by decide)
  | incReg dst => exact decode_encode_incDec 0 dst rest (by decide)
  | decReg dst => exact decode_encode_incDec 1 dst rest (by decide)
  | divReg src => exact decode_encode_divReg src rest
  | bsfReg dst src => exact decode_encode_bsfReg dst src rest
  | pushReg r => exact decode_encode_pushReg r rest
  | popReg r => exact decode_encode_popReg r rest
  | movLoad64Disp8 dst base disp => exact decode_encode_movLoad64Disp8 dst base disp rest
  | movLoad32Disp8 dst base disp => exact decode_encode_movLoad32Disp8 dst base disp rest
  | movLoad64RspDisp8 dst disp => exact decode_encode_movLoad64RspDisp8 dst disp rest
  | leaRspDisp8 dst disp => exact decode_encode_leaRspDisp8 dst disp rest
  | movLoad8 dst base => exact decode_encode_movLoad8 dst base rest
  | movStore8 base src => exact decode_encode_movStore8 base src rest
  | movStore64 base src => exact decode_encode_movStore64 base src rest
  | leaRipRel dst disp => exact decode_encode_leaRipRel dst disp rest
  | movqToXmm dst src => exact decode_encode_movqToXmm dst src rest
  | punpcklbw dst src => simp [encodeInstr, decodeInstr, decodePrefix66, decodeXmmPair_modrm]
  | punpcklwd dst src => simp [encodeInstr, decodeInstr, decodePrefix66, decodeXmmPair_modrm]
  | pshufd dst src imm => simp [encodeInstr, decodeInstr, decodePrefix66, decodeXmmPair_modrm]
  | movdquLoad dst base => exact decode_encode_movdquLoad dst base rest
  | movdqaReg dst src => simp [encodeInstr, decodeInstr, decodePrefix66, decodeXmmPair_modrm]
  | por dst src => simp [encodeInstr, decodeInstr, decodePrefix66, decodeXmmPair_modrm]
  | pcmpeqb dst src => simp [encodeInstr, decodeInstr, decodePrefix66, decodeXmmPair_modrm]
  | pmovmskb dst src => exact decode_encode_pmovmskb dst src rest

theorem decodeProgAux_encodeProg (ps : List Instr) (fuel : Nat) (hFuel : (encodeProg ps).length ≤ fuel) :
    decodeProgAux fuel (encodeProg ps) = some ps := by
  induction ps generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons i rest ih =>
    have hPos : 0 < (encodeInstr i).length := encodeInstr_nonempty i
    have hLen : (encodeProg (i :: rest)).length = (encodeInstr i).length + (encodeProg rest).length := by
      simp [encodeProg]
    cases fuel with
    | zero => omega
    | succ f =>
      have hRest : (encodeProg rest).length ≤ f := by omega
      have hCons : ∃ b bs, encodeInstr i ++ encodeProg rest = b :: bs := by
        cases h : encodeInstr i with
        | nil => simp [h] at hPos
        | cons b bs => exact ⟨b, bs ++ encodeProg rest, rfl⟩
      rcases hCons with ⟨b, bs, hEq⟩
      have hDec : decodeInstr (b :: bs) = some (i, encodeProg rest) := by
        rw [← hEq]
        exact decode_encode_instr i (encodeProg rest)
      simp only [encodeProg, hEq, decodeProgAux, hDec, ih f hRest]

theorem decode_encode_prog (ps : List Instr) :
    decodeProg (encodeProg ps) = some ps :=
  decodeProgAux_encodeProg ps (encodeProg ps).length (Nat.le_refl _)

end LeanOS.X86

import LeanOS.X86.Leash

namespace LeanOS.X86

def emitWriteAndExit (bufAddr : UInt64) (len : UInt32) (code : UInt32) : List Instr :=
  [ .movImm32 .rax 1
  , .movImm32 .rdi 1
  , .movImm64 .rsi bufAddr
  , .movImm32 .rdx len
  , .syscall
  , .movImm32 .rax 60
  , .movImm32 .rdi code
  , .syscall
  ]

theorem writeAndExit_semantics (s : MachineState) (bufAddr : UInt64) (len : UInt32) (code : UInt32)
    (h : s.halted = false) :
    let s' := execProg s (emitWriteAndExit bufAddr len code)
    s'.halted = true ∧
    s'.exitCode = some code.toUInt64 ∧
    s'.outBytes = s.outBytes ++ readMemSlice s.mem bufAddr len.toNat := by
  simp [emitWriteAndExit, execProg, stepInstr, setReg, h]

theorem writeAndExit_encoded_semantics (s : MachineState) (bufAddr : UInt64) (len : UInt32) (code : UInt32)
    (h : s.halted = false) :
    ∃ ps,
      decodeProg (encodeProg (emitWriteAndExit bufAddr len code)) = some ps ∧
      (execProg s ps).halted = true ∧
      (execProg s ps).exitCode = some code.toUInt64 ∧
      (execProg s ps).outBytes = s.outBytes ++ readMemSlice s.mem bufAddr len.toNat := by
  refine ⟨emitWriteAndExit bufAddr len code, decode_encode_prog _, ?_⟩
  exact writeAndExit_semantics s bufAddr len code h

def emitArithCheck (a b expected : UInt64) : List Instr :=
  [ .movImm64 .rax a
  , .movImm64 .rbx b
  , .addReg .rax .rbx
  , .movImm64 .rcx expected
  , .cmpReg .rax .rcx
  ]

theorem arithCheck_semantics (s : MachineState) (a b expected : UInt64) (h : s.halted = false) :
    let s' := execProg s (emitArithCheck a b expected)
    s'.halted = false ∧
    s'.regs .rax = a + b ∧
    s'.regs .rbx = b ∧
    s'.regs .rcx = expected ∧
    s'.zf = ((a + b - expected) == 0) ∧
    s'.cf = (a + b < expected) ∧
    s'.outBytes = s.outBytes := by
  simp [emitArithCheck, execProg, stepInstr, setReg, h]

theorem arithCheck_eq_semantics (s : MachineState) (a b : UInt64) (h : s.halted = false) :
    let s' := execProg s (emitArithCheck a b (a + b))
    s'.halted = false ∧
    s'.regs .rax = a + b ∧
    s'.zf = true ∧
    s'.cf = false := by
  simp [emitArithCheck, execProg, stepInstr, setReg, h]

theorem arithCheck_encoded_semantics (s : MachineState) (a b expected : UInt64) (h : s.halted = false) :
    ∃ ps,
      decodeProg (encodeProg (emitArithCheck a b expected)) = some ps ∧
      (execProg s ps).halted = false ∧
      (execProg s ps).regs .rax = a + b ∧
      (execProg s ps).zf = ((a + b - expected) == 0) := by
  refine ⟨emitArithCheck a b expected, decode_encode_prog _, ?_⟩
  have ⟨h1, h2, _, _, h5, _, _⟩ := arithCheck_semantics s a b expected h
  exact ⟨h1, h2, h5⟩

def emitArithWriteAndExit (a b expected : UInt64) (bufAddr : UInt64) (len : UInt32) : List Instr :=
  [ .movImm64 .rax a
  , .movImm64 .rbx b
  , .addReg .rax .rbx
  , .movImm64 .rcx expected
  , .cmpReg .rax .rcx
  , .subReg .rax .rcx
  , .movReg .r8 .rax
  , .movImm32 .rax 1
  , .movImm32 .rdi 1
  , .movImm64 .rsi bufAddr
  , .movImm32 .rdx len
  , .syscall
  , .movImm32 .rax 60
  , .movReg .rdi .r8
  , .syscall
  ]

theorem arithWriteAndExit_semantics (s : MachineState) (a b expected : UInt64)
    (bufAddr : UInt64) (len : UInt32) (h : s.halted = false) :
    let s' := execProg s (emitArithWriteAndExit a b expected bufAddr len)
    s'.halted = true ∧
    s'.exitCode = some ((a + b) - expected) ∧
    s'.outBytes = s.outBytes ++ readMemSlice s.mem bufAddr len.toNat := by
  simp [emitArithWriteAndExit, execProg, stepInstr, setReg, h]

theorem arithWriteAndExit_ok_semantics (s : MachineState) (a b : UInt64)
    (bufAddr : UInt64) (len : UInt32) (h : s.halted = false) :
    let s' := execProg s (emitArithWriteAndExit a b (a + b) bufAddr len)
    s'.halted = true ∧
    s'.exitCode = some 0 ∧
    s'.outBytes = s.outBytes ++ readMemSlice s.mem bufAddr len.toNat := by
  have ⟨h1, h2, h3⟩ := arithWriteAndExit_semantics s a b (a + b) bufAddr len h
  refine ⟨h1, ?_, h3⟩
  simpa using h2


def loadVec16 (mem : UInt64 → UInt8) (base : UInt64) : Fin 16 → UInt8 :=
  fun k => mem (base + k.val.toUInt64)

def splatByte16 (b : UInt8) : Fin 16 → UInt8 :=
  fun _ => b

def pcmpeqb16 (a b : Fin 16 → UInt8) : Fin 16 → UInt8 :=
  fun k => if a k == b k then 0xFF else 0x00

def pmovmskbBits (v : Fin 16 → UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let rest := pmovmskbBits v n
    if h : n < 16 then
      if (v ⟨n, h⟩ &&& 0x80) != 0 then rest ||| (1 <<< n) else rest
    else
      rest

def pmovmskb16 (v : Fin 16 → UInt8) : UInt16 :=
  (pmovmskbBits v 16).toUInt16

theorem pmovmskbBits_lt (v : Fin 16 → UInt8) (n : Nat) :
    pmovmskbBits v n < 2 ^ n := by
  induction n with
  | zero => simp [pmovmskbBits]
  | succ k ih =>
    unfold pmovmskbBits
    split
    · split
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow (Nat.lt_trans ih (by
          rw [Nat.pow_succ]; omega)) (by
          rw [Nat.pow_succ]; omega)
      · exact Nat.lt_trans ih (by rw [Nat.pow_succ]; omega)
    · exact Nat.lt_trans ih (by rw [Nat.pow_succ]; omega)

theorem pmovmskbBits_testBit (v : Fin 16 → UInt8) (n : Nat) (k : Fin 16) (hk : k.val < n) :
    (pmovmskbBits v n).testBit k.val = ((v k &&& 0x80) != 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold pmovmskbBits
    by_cases heq : k.val = m
    · have hm : m < 16 := heq ▸ k.isLt
      simp only [hm, ↓reduceDIte]
      have hge : (pmovmskbBits v m).testBit m = false :=
        Nat.testBit_lt_two_pow (pmovmskbBits_lt v m)
      have hkEq : (⟨m, hm⟩ : Fin 16) = k := Fin.ext heq.symm
      rw [heq, hkEq]
      split
      · rw [Nat.testBit_or, hge, Bool.false_or, Nat.testBit_shiftLeft]
        simpa using ‹(v k &&& 128 != 0) = true›
      · rw [hge]
        cases hcond : ((v k &&& 0x80) != 0)
        · rfl
        · contradiction
    · have hlt : k.val < m := by omega
      split
      · split
        · rw [Nat.testBit_or, ih hlt, Nat.testBit_shiftLeft]
          simp [show ¬(m ≤ k.val) by omega]
        · exact ih hlt
      · exact ih hlt

theorem pmovmskb16_toNat (v : Fin 16 → UInt8) :
    (pmovmskb16 v).toNat = pmovmskbBits v 16 := by
  unfold pmovmskb16
  have hlt : pmovmskbBits v 16 < 2 ^ 16 := pmovmskbBits_lt v 16
  simp only [Nat.toUInt16, UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt hlt

theorem pmovmskb_lane_bit (chunk : Fin 16 → UInt8) (target : UInt8) (k : Fin 16) :
    (pmovmskb16 (pcmpeqb16 chunk (splatByte16 target))).toNat.testBit k.val = (chunk k == target) := by
  rw [pmovmskb16_toNat, pmovmskbBits_testBit _ 16 k k.isLt]
  unfold pcmpeqb16 splatByte16
  by_cases h : chunk k == target
  · simp [h]; decide
  · simp [h]

theorem simd16_match_sound (chunk : Fin 16 → UInt8) (target : UInt8) :
    pmovmskb16 (pcmpeqb16 chunk (splatByte16 target)) = 0 ↔ ∀ k : Fin 16, chunk k ≠ target := by
  constructor
  · intro hz k heq
    have hb := pmovmskb_lane_bit chunk target k
    rw [hz] at hb
    have h1 : ((0 : UInt16).toNat).testBit k.val = false := by simp
    rw [h1] at hb
    have h2 : (chunk k == target) = true := by simp [heq]
    rw [h2] at hb
    cases hb
  · intro hne
    have hbits : ∀ i : Nat, (pmovmskbBits (pcmpeqb16 chunk (splatByte16 target)) 16).testBit i = false := by
      intro i
      by_cases hi : i < 16
      · let k : Fin 16 := ⟨i, hi⟩
        have hb := pmovmskb_lane_bit chunk target k
        rw [pmovmskb16_toNat] at hb
        have hfalse : (chunk k == target) = false := by
          simp [hne k]
        simpa [hfalse] using hb
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pmovmskbBits_lt _ 16) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
    have hzero : pmovmskbBits (pcmpeqb16 chunk (splatByte16 target)) 16 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [hbits i]
    apply UInt16.toNat_inj.mp
    rw [pmovmskb16_toNat, hzero]
    rfl

theorem simd16_mem_hit_implies_nonzero (mem : UInt64 → UInt8) (base : UInt64) (target : UInt8)
    (k : Fin 16) (hk : mem (base + k.val.toUInt64) = target) :
    pmovmskb16 (pcmpeqb16 (loadVec16 mem base) (splatByte16 target)) ≠ 0 := by
  intro hz
  exact ((simd16_match_sound (loadVec16 mem base) target).mp hz) k hk

theorem simd16_mem_zero_no_hit (mem : UInt64 → UInt8) (base : UInt64) (target : UInt8)
    (hz : pmovmskb16 (pcmpeqb16 (loadVec16 mem base) (splatByte16 target)) = 0) :
    ∀ k : Fin 16, mem (base + k.val.toUInt64) ≠ target := by
  exact (simd16_match_sound (loadVec16 mem base) target).mp hz

theorem simd16_scan_sound (mem : UInt64 → UInt8) (base : UInt64) (target : UInt8) (blocks : Nat)
    (hz : ∀ i : Nat, i < blocks →
      pmovmskb16 (pcmpeqb16 (loadVec16 mem (base + (16 * i).toUInt64)) (splatByte16 target)) = 0) :
    ∀ off : Nat, off < 16 * blocks →
      mem (base + (16 * (off / 16)).toUInt64 + (off % 16).toUInt64) ≠ target := by
  intro off hoff
  have hdiv : off / 16 < blocks := by omega
  have hmod : off % 16 < 16 := by omega
  exact simd16_mem_zero_no_hit mem (base + (16 * (off / 16)).toUInt64) target (hz (off / 16) hdiv) ⟨off % 16, hmod⟩

def emitSimdSplatAndScan (patReg ptrReg maskReg hitReg : Reg) : List Instr :=
  [ .movqToXmm .xmm0 patReg
  , .punpcklbw .xmm0 .xmm0
  , .punpcklwd .xmm0 .xmm0
  , .pshufd .xmm0 .xmm0 0
  , .movdquLoad .xmm1 ptrReg
  , .pcmpeqb .xmm1 .xmm0
  , .pmovmskb maskReg .xmm1
  , .testReg maskReg maskReg
  , .bsfReg hitReg maskReg
  ]

theorem simdSplatAndScan_roundtrip (patReg ptrReg maskReg hitReg : Reg) :
    decodeProg (encodeProg (emitSimdSplatAndScan patReg ptrReg maskReg hitReg)) =
      some (emitSimdSplatAndScan patReg ptrReg maskReg hitReg) :=
  decode_encode_prog _


theorem emitExitGroup_roundtrip (code : UInt32) :
    decodeProg (encodeProg (emitExitGroup code)) = some (emitExitGroup code) :=
  decode_encode_prog _

theorem leash_prog_roundtrip :
    decodeProg leashCode = some leashProg :=
  decode_encode_prog leashProg

theorem leash_elf_size :
    buildLeashElf.size = 120 + leashCode.length + leashRodata.length :=
  elf64_size leashCode leashRodata

theorem leash_elf_magic :
    buildLeashElf.toList.take 4 = [0x7f, 0x45, 0x4c, 0x46] :=
  elf64_magic leashCode leashRodata

theorem leash_elf_arch :
    let bs := buildLeashElf.toList
    bs[4]? = some 2 ∧
    bs[5]? = some 1 ∧
    bs[16]? = some 2 ∧
    bs[17]? = some 0 ∧
    bs[18]? = some 62 ∧
    bs[19]? = some 0 :=
  elf64_arch leashCode leashRodata

theorem leash_elf_entry :
    (elf64Header.drop 24).take 8 = le64 0x400078 := by
  rfl

theorem leash_elf_phdr_rx_aligned (total : UInt64) :
    (elf64Phdr total).take 4 = le32 1 ∧
    ((elf64Phdr total).drop 4).take 4 = le32 5 ∧
    ((elf64Phdr total).drop 8).take 8 = le64 0 ∧
    ((elf64Phdr total).drop 16).take 8 = le64 baseVaddr ∧
    ((elf64Phdr total).drop 48).take 8 = le64 0x1000 := by
  simp [elf64Phdr, le32, le64, baseVaddr]

theorem leash_elf_code_verbatim :
    (buildLeashElf.toList.drop 120).take leashCode.length = leashCode :=
  elf64_code_verbatim leashCode leashRodata

theorem leash_elf_rodata_verbatim :
    (buildLeashElf.toList.drop (120 + leashCode.length)).take leashRodata.length = leashRodata :=
  elf64_rodata_verbatim leashCode leashRodata

theorem plainCharTable_length : plainCharTable.length = 256 := by
  simp [plainCharTable]

theorem isPlainCharByte_bounds (b : Nat) (h : b ≤ 32 ∨ 127 ≤ b) :
    isPlainCharByte b = 0 := by
  unfold isPlainCharByte
  have hfalse : ¬(b == 37 || b == 43 || b == 44 || b == 45 || b == 46 || b == 47 ||
      (48 ≤ b && b ≤ 57) || b == 58 || b == 61 || b == 64 ||
      (65 ≤ b && b ≤ 90) || b == 94 || b == 95 || (97 ≤ b && b ≤ 122)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp [hfalse]

theorem isPlainCharByte_meta_rejected :
    let metaChars : List Nat :=
      [0, 9, 10, 13, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 59, 60, 62, 63, 91, 92, 93, 96, 123, 124, 125, 126]
    ∀ b ∈ metaChars, isPlainCharByte b = 0 := by
  intro metaChars b hb
  simp only [metaChars, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem orReg_roundtrip (dst src : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.orReg dst src) ++ rest) = some (.orReg dst src, rest) :=
  decode_encode_instr (.orReg dst src) rest

theorem movStore64_roundtrip (base src : Reg) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movStore64 base src) ++ rest) = some (.movStore64 base src, rest) :=
  decode_encode_instr (.movStore64 base src) rest

theorem movdqaReg_roundtrip (dst src : Xmm) (rest : List UInt8) :
    decodeInstr (encodeInstr (.movdqaReg dst src) ++ rest) = some (.movdqaReg dst src, rest) :=
  decode_encode_instr (.movdqaReg dst src) rest

theorem por_roundtrip (dst src : Xmm) (rest : List UInt8) :
    decodeInstr (encodeInstr (.por dst src) ++ rest) = some (.por dst src, rest) :=
  decode_encode_instr (.por dst src) rest

theorem orReg_semantics (s : MachineState) (dst src : Reg) (h : s.halted = false) :
    let s' := stepInstr s (.orReg dst src)
    s'.halted = false ∧
    s'.regs dst = (s.regs dst ||| s.regs src) ∧
    s'.zf = ((s.regs dst ||| s.regs src) == 0) ∧
    s'.cf = false ∧
    s'.outBytes = s.outBytes := by
  simp [stepInstr, setReg, h]

theorem orCheck_encoded_semantics (s : MachineState) (a b : UInt64) (h : s.halted = false) :
    let prog : List Instr := [.movImm64 .rax a, .movImm64 .rbx b, .orReg .rax .rbx]
    ∃ ps,
      decodeProg (encodeProg prog) = some ps ∧
      (execProg s ps).halted = false ∧
      (execProg s ps).regs .rax = (a ||| b) ∧
      (execProg s ps).zf = ((a ||| b) == 0) ∧
      (execProg s ps).cf = false := by
  refine ⟨[.movImm64 .rax a, .movImm64 .rbx b, .orReg .rax .rbx], decode_encode_prog _, ?_⟩
  simp [execProg, stepInstr, setReg, h]

theorem movdqaReg_encode_length (dst src : Xmm) :
    (encodeInstr (.movdqaReg dst src)).length = 4 := rfl

theorem por_encode_length (dst src : Xmm) :
    (encodeInstr (.por dst src)).length = 4 := rfl

theorem orReg_encode_length (dst src : Reg) :
    (encodeInstr (.orReg dst src)).length = 3 := by
  simp [encodeInstr, encodeAluRR]

def emitSimdWhitespaceMask (ptrReg maskReg : Reg) : List Instr :=
  [ .movdquLoad .xmm5 ptrReg
  , .movdqaReg .xmm6 .xmm5
  , .pcmpeqb .xmm6 .xmm0
  , .movdqaReg .xmm7 .xmm5
  , .pcmpeqb .xmm7 .xmm1
  , .por .xmm6 .xmm7
  , .pmovmskb maskReg .xmm6
  ]

theorem simdWhitespaceMask_roundtrip (ptrReg maskReg : Reg) :
    decodeProg (encodeProg (emitSimdWhitespaceMask ptrReg maskReg)) =
      some (emitSimdWhitespaceMask ptrReg maskReg) :=
  decode_encode_prog _

def emitStoreAndCombine (base src dst : Reg) : List Instr :=
  [ .movStore64 base src
  , .orReg dst src
  ]

theorem storeAndCombine_roundtrip (base src dst : Reg) :
    decodeProg (encodeProg (emitStoreAndCombine base src dst)) =
      some (emitStoreAndCombine base src dst) :=
  decode_encode_prog _

theorem leash_elf_header_layout :
    (elf64Header.drop 32).take 8 = le64 64 ∧
    (elf64Header.drop 52).take 2 = le16 64 ∧
    (elf64Header.drop 54).take 2 = le16 56 ∧
    (elf64Header.drop 56).take 2 = le16 1 := by
  decide

theorem leash_elf_phdr_filesz_eq_memsz (total : UInt64) :
    ((elf64Phdr total).drop 32).take 8 = le64 total ∧
    ((elf64Phdr total).drop 40).take 8 = le64 total ∧
    ((elf64Phdr total).drop 24).take 8 = le64 baseVaddr := by
  simp [elf64Phdr, le32, le64, baseVaddr]

theorem leash_elf_phdr_paddr_eq_vaddr (total : UInt64) :
    ((elf64Phdr total).drop 16).take 8 = ((elf64Phdr total).drop 24).take 8 := by
  simp [elf64Phdr, le32, le64, baseVaddr]

theorem leash_elf_size_ge_header :
    buildLeashElf.size ≥ 120 := by
  rw [leash_elf_size]
  omega

theorem leash_elf_rodata_vaddr_eq :
    rodataVaddr leashCode.length = baseVaddr + 120 + leashCode.length.toUInt64 :=
  rfl

theorem leash_elf_phdr_prefix_total :
    (elf64Header ++ elf64Phdr (codeOffset + leashCode.length + leashRodata.length).toUInt64).length = 120 :=
  elf64_prefix_length _

end LeanOS.X86

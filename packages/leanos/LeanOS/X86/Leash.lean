import LeanOS.X86.Elf64

namespace LeanOS.X86

def stringBytes (s : String) : List UInt8 :=
  s.toUTF8.toList

def cstrBytes (s : String) : List UInt8 :=
  s.toUTF8.toList ++ [0]

inductive AsmItem where
  | instr (i : Instr)
  | label (name : String)
  | jmp (target : String)
  | jz (target : String)
  | jnz (target : String)
  | jb (target : String)
  | jae (target : String)
  | movStr (dst : Reg) (name : String)

def itemSize : AsmItem → Nat
  | .instr i => (encodeInstr i).length
  | .label _ => 0
  | .jmp _ => 5
  | .jz _ => 6
  | .jnz _ => 6
  | .jb _ => 2
  | .jae _ => 2
  | .movStr _ _ => 10

def findOffset (table : List (String × Nat)) (name : String) : Nat :=
  match table.find? (fun p => p.1 == name) with
  | some p => p.2
  | none => panic! s!"missing label: {name}"

def rel32 (fromEnd : Nat) (target : Nat) : Int32 :=
  ((target : Int) - (fromEnd : Int)).toInt32

def rel8Checked (fromEnd : Nat) (target : Nat) (name : String) : Int8 :=
  let d : Int := (target : Int) - (fromEnd : Int)
  if -128 ≤ d && d ≤ 127 then
    d.toInt8
  else
    panic! s!"rel8 out of range for {name}: {d}"

def collectLabels (items : List AsmItem) : List (String × Nat) × Nat :=
  items.foldl (fun (acc, pc) it =>
    match it with
    | .label name => ((name, pc) :: acc, pc)
    | _ => (acc, pc + itemSize it)) ([], 0)

def buildRodataBytes (blobs : List (String × List UInt8)) : List (String × Nat) × List UInt8 :=
  blobs.foldl (fun (acc, bs) (name, raw) =>
    let off := bs.length
    ((name, off) :: acc, bs ++ raw)) ([], [])

def assembleWithRodataBytes (items : List AsmItem) (blobs : List (String × List UInt8)) : List Instr × List UInt8 :=
  let (labels, codeLen) := collectLabels items
  let (strTable, rodata) := buildRodataBytes blobs
  let rbase := rodataVaddr codeLen
  let (_, instrs) := items.foldl (fun (pc, acc) it =>
    match it with
    | .label _ => (pc, acc)
    | .instr i => (pc + (encodeInstr i).length, i :: acc)
    | .jmp t =>
      let nextPc := pc + 5
      (nextPc, .jmpRel32 (rel32 nextPc (findOffset labels t)) :: acc)
    | .jz t =>
      let nextPc := pc + 6
      (nextPc, .jzRel32 (rel32 nextPc (findOffset labels t)) :: acc)
    | .jnz t =>
      let nextPc := pc + 6
      (nextPc, .jnzRel32 (rel32 nextPc (findOffset labels t)) :: acc)
    | .jb t =>
      let nextPc := pc + 2
      (nextPc, .jbRel8 (rel8Checked nextPc (findOffset labels t) t) :: acc)
    | .jae t =>
      let nextPc := pc + 2
      (nextPc, .jaeRel8 (rel8Checked nextPc (findOffset labels t) t) :: acc)
    | .movStr dst name =>
      let nextPc := pc + 10
      let addr := rbase + (findOffset strTable name).toUInt64
      (nextPc, .movImm64 dst addr :: acc)) (0, [])
  (instrs.reverse, rodata)

def assembleWithRodata (items : List AsmItem) (strs : List (String × String)) : List Instr × List UInt8 :=
  assembleWithRodataBytes items (strs.map (fun (n, s) => (n, stringBytes s)))

private def emitDivPush (pfx : String) : List AsmItem :=
  [ .instr (.movImm32 .rbx 10)
  , .instr (.xorReg .rcx .rcx)
  , .label s!"{pfx}_div"
  , .instr (.xorReg .rdx .rdx)
  , .instr (.divReg .rbx)
  , .instr (.addImm8 .rdx 48)
  , .instr (.pushReg .rdx)
  , .instr (.incReg .rcx)
  , .instr (.testReg .rax .rax)
  , .jnz s!"{pfx}_div"
  ]

private def emitPopStore (pfx : String) : List AsmItem :=
  [ .label s!"{pfx}_pop"
  , .instr (.popReg .rax)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.decReg .rcx)
  , .jnz s!"{pfx}_pop"
  ]

def emitFormatU64NoNl (pfx : String) : List AsmItem :=
  emitDivPush pfx ++ emitPopStore pfx

def emitFormatU64 (pfx : String) : List AsmItem :=
  emitFormatU64NoNl pfx ++
  [ .instr (.movImm32 .rax 10)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  ]

private def emitFormatU64Width (pfx : String) : List AsmItem :=
  emitDivPush pfx ++
  [ .instr (.movReg .rbp .r9)
  , .label s!"{pfx}_pad"
  , .instr (.cmpReg .rcx .rbp)
  , .jb s!"{pfx}_pad_sp"
  , .jmp s!"{pfx}_pop"
  , .label s!"{pfx}_pad_sp"
  , .instr (.movImm32 .rax 32)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.decReg .rbp)
  , .jmp s!"{pfx}_pad"
  ] ++
  emitPopStore pfx

def emitExitGroup (code : UInt32) : List Instr :=
  [ .movImm32 .rax 231
  , if code == 0 then .xorReg .rdi .rdi else .movImm32 .rdi code
  , .syscall
  ]

def isPlainCharByte (b : Nat) : UInt8 :=
  if b == 37 || b == 43 || b == 44 || b == 45 || b == 46 || b == 47 ||
     (48 ≤ b && b ≤ 57) || b == 58 || b == 61 || b == 64 ||
     (65 ≤ b && b ≤ 90) || b == 94 || b == 95 || (97 ≤ b && b ≤ 122) then
    1
  else
    0

def plainCharTable : List UInt8 :=
  (List.range 256).map isPlainCharByte

def leashBlobs : List (String × List UInt8) :=
  [ ("plain_tbl", plainCharTable)
  , ("proc_exe", cstrBytes "/proc/self/exe")
  , ("sib_core", cstrBytes "leash-core")
  , ("sib_repl", cstrBytes "lean-repl")
  , ("abs_core", cstrBytes "/usr/local/bin/leash")
  , ("abs_repl", cstrBytes "/usr/bin/leash")
  , ("s_type", stringBytes "type=")
  , ("s_mode", stringBytes "mode=")
  , ("s_uid", stringBytes "uid=")
  , ("s_gid", stringBytes "gid=")
  , ("s_size", stringBytes "size=")
  , ("t_file", stringBytes "file\n")
  , ("t_dir", stringBytes "dir\n")
  , ("t_lnk", stringBytes "symlink\n")
  , ("t_chr", stringBytes "char\n")
  , ("t_blk", stringBytes "block\n")
  , ("t_fifo", stringBytes "fifo\n")
  , ("t_sock", stringBytes "socket\n")
  , ("t_oth", stringBytes "other\n")
  , ("proc_pfx", stringBytes "/proc/")
  , ("proc_stat_sfx", cstrBytes "/stat")
  ]

private def emitSkipSpaces (reg : Reg) (pfx : String) : List AsmItem :=
  [ .label s!"{pfx}_sk"
  , .instr (.movLoad8 .rax reg)
  , .instr (.cmpImm8 .rax 32)
  , .jnz s!"{pfx}_sk_done"
  , .instr (.incReg reg)
  , .jmp s!"{pfx}_sk"
  , .label s!"{pfx}_sk_done"
  ]

private def emitRequireOnlySpaces (reg : Reg) (okLbl failLbl pfx : String) : List AsmItem :=
  emitSkipSpaces reg pfx ++
  [ .instr (.testReg .rax .rax)
  , .jz okLbl
  , .jmp failLbl
  ]

private def emitMatchWord (word : String) (onMatch onMismatch pfx : String) : List AsmItem :=
  let bytes := stringBytes word
  [ .instr (.movReg .rsi .r12) ] ++
  bytes.flatMap (fun b =>
    [ .instr (.movLoad8 .rax .rsi)
    , .instr (.cmpImm8 .rax b.toNat.toInt8)
    , .jnz onMismatch
    , .instr (.incReg .rsi)
    ]) ++
  [ .instr (.movLoad8 .rax .rsi)
  , .instr (.testReg .rax .rax)
  , .jz onMatch
  , .instr (.cmpImm8 .rax 32)
  , .jz onMatch
  , .label s!"{pfx}_end"
  , .jmp onMismatch
  ]

private def emitCopyFixed (srcName : String) (len : UInt32) (dstReg : Reg) (pfx : String) : List AsmItem :=
  [ .movStr .rsi srcName
  , .instr (.movReg .rdi dstReg)
  , .instr (.movImm32 .rcx len)
  , .label s!"{pfx}_cf"
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.movStore8 .rdi .rax)
  , .instr (.incReg .rsi)
  , .instr (.incReg .rdi)
  , .instr (.decReg .rcx)
  , .jnz s!"{pfx}_cf"
  ]

private def emitCopyPlainToken (srcReg dstReg limitReg tblReg : Reg) (errLbl pfx : String) : List AsmItem :=
  [ .instr (.movLoad8 .rax srcReg)
  , .instr (.testReg .rax .rax)
  , .jz errLbl
  , .instr (.cmpImm8 .rax 45)
  , .jz errLbl
  , .label s!"{pfx}_cp"
  , .instr (.movLoad8 .rax srcReg)
  , .instr (.testReg .rax .rax)
  , .jz s!"{pfx}_cp_done"
  , .instr (.cmpImm8 .rax 32)
  , .jz s!"{pfx}_cp_done"
  , .instr (.movReg .rcx tblReg)
  , .instr (.addReg .rcx .rax)
  , .instr (.movLoad8 .rdx .rcx)
  , .instr (.testReg .rdx .rdx)
  , .jz errLbl
  , .instr (.cmpReg dstReg limitReg)
  , .jb s!"{pfx}_cp_ok"
  , .jmp errLbl
  , .label s!"{pfx}_cp_ok"
  , .instr (.movStore8 dstReg .rax)
  , .instr (.incReg dstReg)
  , .instr (.incReg srcReg)
  , .jmp s!"{pfx}_cp"
  , .label s!"{pfx}_cp_done"
  , .instr (.xorReg .rcx .rcx)
  , .instr (.movStore8 dstReg .rcx)
  ]

private def emitWriteAllLoop (bufReg remReg : Reg) (errLbl pfx : String) : List AsmItem :=
  [ .label s!"{pfx}_wr"
  , .instr (.testReg remReg remReg)
  , .jz s!"{pfx}_wr_done"
  , .instr (.movImm32 .rax 1)
  , .instr (.movImm32 .rdi 1)
  , .instr (.movReg .rsi bufReg)
  , .instr (.movReg .rdx remReg)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz errLbl
  , .instr (.testReg .rax .rax)
  , .jz errLbl
  , .instr (.addReg bufReg .rax)
  , .instr (.subReg remReg .rax)
  , .jmp s!"{pfx}_wr"
  , .label s!"{pfx}_wr_done"
  ]

def emitStatTypeBranch (pfx : String) (maskVal : UInt32) (strName : String) (len : UInt32) (idx : String) :
    List AsmItem :=
  [ .instr (.movImm32 .rcx maskVal)
  , .instr (.cmpReg .rax .rcx)
  , .jnz s!"{pfx}next_{idx}"
  , .movStr .rsi strName
  , .instr (.movImm32 .rcx len)
  , .jmp s!"{pfx}copy"
  , .label s!"{pfx}next_{idx}"
  ]

def emitStatType (pfx : String) : List AsmItem :=
  [ .instr (.movReg .rax .r15)
  , .instr (.movImm32 .rcx 0xF000)
  , .instr (.andReg .rax .rcx)
  ] ++
  emitStatTypeBranch pfx 0x8000 "t_file" 5 "0" ++
  emitStatTypeBranch pfx 0x4000 "t_dir" 4 "1" ++
  emitStatTypeBranch pfx 0xA000 "t_lnk" 8 "2" ++
  emitStatTypeBranch pfx 0x2000 "t_chr" 5 "3" ++
  emitStatTypeBranch pfx 0x6000 "t_blk" 6 "4" ++
  emitStatTypeBranch pfx 0x1000 "t_fifo" 5 "5" ++
  emitStatTypeBranch pfx 0xC000 "t_sock" 7 "6" ++
  [ .movStr .rsi "t_oth"
  , .instr (.movImm32 .rcx 6)
  , .label s!"{pfx}copy"
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .rsi)
  , .instr (.incReg .r14)
  , .instr (.decReg .rcx)
  , .jnz s!"{pfx}copy"
  ]

def emitOctalMode : List AsmItem :=
  [ .instr (.movReg .rax .r15)
  , .instr (.shrImm8 .rax 9)
  , .instr (.andImm8 .rax 7)
  , .instr (.addImm8 .rax 48)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movReg .rax .r15)
  , .instr (.shrImm8 .rax 6)
  , .instr (.andImm8 .rax 7)
  , .instr (.addImm8 .rax 48)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movReg .rax .r15)
  , .instr (.shrImm8 .rax 3)
  , .instr (.andImm8 .rax 7)
  , .instr (.addImm8 .rax 48)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movReg .rax .r15)
  , .instr (.andImm8 .rax 7)
  , .instr (.addImm8 .rax 48)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movImm32 .rax 10)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  ]

private def emitCheckRegularFile (statBase : Reg) (errLbl : String) : List AsmItem :=
  [ .instr (.movLoad32Disp8 .rax statBase 24)
  , .instr (.movImm32 .rcx 0xF000)
  , .instr (.andReg .rax .rcx)
  , .instr (.movImm32 .rcx 0x8000)
  , .instr (.cmpReg .rax .rcx)
  , .jnz errLbl
  ]

private def emitCheckSyscallNeg (errLbl : String) : List AsmItem :=
  [ .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz errLbl
  ]

private def emitSplatByte (x : Xmm) (byteVal : UInt32) : List AsmItem :=
  [ .instr (.movImm32 .rax byteVal)
  , .instr (.movqToXmm x .rax)
  , .instr (.punpcklbw x x)
  , .instr (.punpcklwd x x)
  , .instr (.pshufd x x 0)
  ]

private def emitPopcountAdd (maskReg accReg tmpReg : Reg) (pfx : String) : List AsmItem :=
  [ .label s!"{pfx}_pc"
  , .instr (.testReg maskReg maskReg)
  , .jz s!"{pfx}_pc_done"
  , .instr (.incReg accReg)
  , .instr (.movReg tmpReg maskReg)
  , .instr (.decReg tmpReg)
  , .instr (.andReg maskReg tmpReg)
  , .jmp s!"{pfx}_pc"
  , .label s!"{pfx}_pc_done"
  ]

private def emitParseUintLineCount (srcReg outReg : Reg) (errLbl pfx : String) : List AsmItem :=
  [ .instr (.xorReg outReg outReg)
  , .instr (.xorReg .rcx .rcx)
  , .label s!"{pfx}_pu"
  , .instr (.movLoad8 .rax srcReg)
  , .instr (.cmpImm8 .rax 48)
  , .jb s!"{pfx}_pu_end"
  , .instr (.cmpImm8 .rax 58)
  , .jb s!"{pfx}_pu_dig"
  , .jmp s!"{pfx}_pu_end"
  , .label s!"{pfx}_pu_dig"
  , .instr (.cmpImm8 .rcx 17)
  , .jb s!"{pfx}_pu_len_ok"
  , .jmp errLbl
  , .label s!"{pfx}_pu_len_ok"
  , .instr (.subImm8 .rax 48)
  , .instr (.movReg .rbx outReg)
  , .instr (.shlImm8 outReg 3)
  , .instr (.shlImm8 .rbx 1)
  , .instr (.addReg outReg .rbx)
  , .instr (.addReg outReg .rax)
  , .instr (.incReg .rcx)
  , .instr (.incReg srcReg)
  , .jmp s!"{pfx}_pu"
  , .label s!"{pfx}_pu_end"
  , .instr (.testReg .rcx .rcx)
  , .jz errLbl
  , .instr (.cmpImm8 .rax 32)
  , .jnz errLbl
  ]

private def emitCopyCStr (srcReg dstReg limitReg : Reg) (errLbl pfx : String) : List AsmItem :=
  [ .label s!"{pfx}_cs"
  , .instr (.movLoad8 .rax srcReg)
  , .instr (.testReg .rax .rax)
  , .jz s!"{pfx}_cs_done"
  , .instr (.cmpReg dstReg limitReg)
  , .jb s!"{pfx}_cs_ok"
  , .jmp errLbl
  , .label s!"{pfx}_cs_ok"
  , .instr (.movStore8 dstReg .rax)
  , .instr (.incReg dstReg)
  , .instr (.incReg srcReg)
  , .jmp s!"{pfx}_cs"
  , .label s!"{pfx}_cs_done"
  ]

private def headDispatchAsm : List AsmItem :=
  [ .instr (.movReg .r15 .rsp)
  , .instr (.movLoad64Disp8 .rax .r15 0)
  , .instr (.cmpImm8 .rax 3)
  , .jnz "chk_fg_modes"
  , .instr (.movLoad64Disp8 .rsi .r15 16)
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.cmpImm8 .rax 45)
  , .jnz "fallback"
  , .instr (.incReg .rsi)
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.cmpImm8 .rax 99)
  , .jnz "fallback"
  , .instr (.incReg .rsi)
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.testReg .rax .rax)
  , .jnz "fallback"
  , .instr (.movLoad64Disp8 .r12 .r15 24)
  ] ++
  emitSkipSpaces .r12 "lead" ++
  [ .instr (.testReg .rax .rax)
  , .jz "fallback"
  ] ++
  emitMatchWord ":" "cmd_colon" "chk_true" "mcol" ++
  [ .label "chk_true" ] ++
  emitMatchWord "true" "cmd_true" "chk_false" "mtru" ++
  [ .label "chk_false" ] ++
  emitMatchWord "false" "cmd_false" "chk_pwd" "mfal" ++
  [ .label "chk_pwd" ] ++
  emitMatchWord "pwd" "cmd_pwd" "chk_echo" "mpwd" ++
  [ .label "chk_echo" ] ++
  emitMatchWord "echo" "cmd_echo" "chk_cat" "mech" ++
  [ .label "chk_cat" ] ++
  emitMatchWord "cat" "cmd_cat" "chk_head" "mcat" ++
  [ .label "chk_head" ] ++
  emitMatchWord "head" "cmd_head" "chk_tail" "mhed" ++
  [ .label "chk_tail" ] ++
  emitMatchWord "tail" "cmd_tail" "chk_wc" "mtal" ++
  [ .label "chk_wc" ] ++
  emitMatchWord "wc" "cmd_wc" "chk_grep" "mwc" ++
  [ .label "chk_grep" ] ++
  emitMatchWord "grep" "cmd_grep" "chk_ls" "mgrp" ++
  [ .label "chk_ls" ] ++
  emitMatchWord "ls" "cmd_ls" "chk_stat" "mls" ++
  [ .label "chk_stat" ] ++
  emitMatchWord "stat" "cmd_stat" "fallback" "mstt" ++

  [ .label "cmd_colon" ] ++
  emitRequireOnlySpaces .rsi "exit_0" "fallback" "col" ++

  [ .label "cmd_true" ] ++
  emitRequireOnlySpaces .rsi "exit_0" "fallback" "tru" ++

  [ .label "cmd_false" ] ++
  emitRequireOnlySpaces .rsi "exit_1" "fallback" "fal" ++

  [ .label "cmd_pwd" ] ++
  emitRequireOnlySpaces .rsi "pwd_go" "fallback" "pwd" ++
  [ .label "pwd_go"
  , .instr (.movImm32 .rax 4096)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 79)
  , .instr (.movReg .rdi .r13)
  , .instr (.movImm32 .rsi 4095)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "pwd_err" ++
  [ .instr (.cmpImm8 .rax 2)
  , .jae "pwd_len_ok"
  , .jmp "pwd_err"
  , .label "pwd_len_ok"
  , .instr (.movReg .rbx .r13)
  , .instr (.addReg .rbx .rax)
  , .instr (.decReg .rbx)
  , .instr (.movImm32 .rcx 10)
  , .instr (.movStore8 .rbx .rcx)
  , .instr (.movReg .r14 .rax)
  ] ++
  emitWriteAllLoop .r13 .r14 "pwd_err" "pwd" ++
  [ .jmp "exit_0"
  , .label "pwd_err"
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .rsp .rax)
  , .jmp "fallback"
  ] ++

  [ .label "cmd_echo"
  , .movStr .r11 "plain_tbl"
  , .instr (.movReg .r12 .rsi)
  , .instr (.movImm32 .rax 4096)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r13 .rsp)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movReg .rbx .rsp)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .rbx .rax)
  , .instr (.xorReg .rbp .rbp)
  , .label "echo_tok"
  ] ++
  emitSkipSpaces .r12 "ech" ++
  [ .instr (.testReg .rax .rax)
  , .jz "echo_fin"
  , .instr (.cmpImm8 .rax 45)
  , .jz "echo_err"
  , .instr (.testReg .rbp .rbp)
  , .jz "echo_no_sp"
  , .instr (.cmpReg .r14 .rbx)
  , .jb "echo_sp_ok"
  , .jmp "echo_err"
  , .label "echo_sp_ok"
  , .instr (.movImm32 .rcx 32)
  , .instr (.movStore8 .r14 .rcx)
  , .instr (.incReg .r14)
  , .label "echo_no_sp"
  , .instr (.movImm32 .rbp 1)
  , .label "echo_ch"
  , .instr (.movLoad8 .rax .r12)
  , .instr (.testReg .rax .rax)
  , .jz "echo_fin"
  , .instr (.cmpImm8 .rax 32)
  , .jz "echo_tok"
  , .instr (.movReg .rcx .r11)
  , .instr (.addReg .rcx .rax)
  , .instr (.movLoad8 .rdx .rcx)
  , .instr (.testReg .rdx .rdx)
  , .jz "echo_err"
  , .instr (.cmpReg .r14 .rbx)
  , .jb "echo_ch_ok"
  , .jmp "echo_err"
  , .label "echo_ch_ok"
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.incReg .r12)
  , .jmp "echo_ch"
  , .label "echo_fin"
  , .instr (.testReg .rbp .rbp)
  , .jz "echo_err"
  , .instr (.movImm32 .rcx 10)
  , .instr (.movStore8 .r14 .rcx)
  , .instr (.incReg .r14)
  , .instr (.subReg .r14 .r13)
  ] ++
  emitWriteAllLoop .r13 .r14 "echo_err" "ech" ++
  [ .jmp "exit_0"
  , .label "echo_err"
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .rsp .rax)
  , .jmp "fallback"
  ]

private def catAsm : List AsmItem :=
  [ .label "cmd_cat"
  , .instr (.movImm32 .rax 69632)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsi)
  , .movStr .r11 "plain_tbl"
  ] ++
  emitSkipSpaces .r12 "ct1" ++
  [ .instr (.movReg .r13 .rsp)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .r14 .rax)
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "cat_err" "ctp" ++
  emitRequireOnlySpaces .r12 "cat_go" "cat_err" "ct2" ++
  [ .label "cat_go"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rdx 0x80000)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "cat_err" ++
  [ .instr (.movReg .r12 .rax)
  , .instr (.movImm32 .rax 5)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .rsp)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "cat_err"
  ] ++
  emitCheckRegularFile .rsp "cat_err" ++
  [ .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .r13 .rax)
  , .instr (.xorReg .rbp .rbp)
  , .label "cat_loop"
  , .instr (.xorReg .rax .rax)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r13)
  , .instr (.movImm32 .rdx 65536)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "cat_rd_err"
  , .instr (.testReg .rax .rax)
  , .jz "cat_done"
  , .instr (.movReg .r14 .rax)
  , .instr (.movReg .rbx .r13)
  , .instr (.movImm32 .rbp 1)
  ] ++
  emitWriteAllLoop .rbx .r14 "exit_1" "cat" ++
  [ .jmp "cat_loop"
  , .label "cat_rd_err"
  , .instr (.testReg .rbp .rbp)
  , .jnz "exit_1"
  , .jmp "cat_err"
  , .label "cat_done"
  , .instr (.movImm32 .rax 3)
  , .instr (.movReg .rdi .r12)
  , .instr .syscall
  , .jmp "exit_0"
  , .label "cat_err"
  , .instr (.movImm32 .rax 69632)
  , .instr (.addReg .rsp .rax)
  , .jmp "fallback"
  ]

private def headAsm : List AsmItem :=
  [ .label "cmd_head"
  , .instr (.pushReg .r15)
  , .instr (.movImm32 .rax 69632)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsi)
  , .instr (.movImm32 .r15 10)
  , .movStr .r11 "plain_tbl"
  ] ++
  emitSkipSpaces .r12 "hd1" ++
  [ .instr (.cmpImm8 .rax 45)
  , .jnz "head_path"
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 110)
  , .jnz "head_err"
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 32)
  , .jnz "head_err"
  ] ++
  emitSkipSpaces .r12 "hdn" ++
  emitParseUintLineCount .r12 .r15 "head_err" "hdp" ++
  emitSkipSpaces .r12 "hd2" ++
  [ .label "head_path"
  , .instr (.movReg .r13 .rsp)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .r14 .rax)
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "head_err" "hdt" ++
  emitRequireOnlySpaces .r12 "head_go" "head_err" "hd3" ++
  [ .label "head_go"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rdx 0x80000)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "head_err" ++
  [ .instr (.movReg .r12 .rax)
  , .instr (.movImm32 .rax 5)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .rsp)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "head_err"
  ] ++
  emitCheckRegularFile .rsp "head_err" ++
  [ .instr (.testReg .r15 .r15)
  , .jz "head_done"
  , .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .r13 .rax)
  ] ++
  emitSplatByte .xmm0 10 ++
  [ .instr (.xorReg .r10 .r10)
  , .label "head_read"
  , .instr (.xorReg .rax .rax)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r13)
  , .instr (.movImm32 .rdx 65536)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "head_rd_err"
  , .instr (.testReg .rax .rax)
  , .jz "head_done"
  , .instr (.movReg .rbx .r13)
  , .instr (.movReg .rbp .r13)
  , .instr (.addReg .rbp .rax)
  , .label "head_simd"
  , .instr (.movReg .r8 .rbp)
  , .instr (.subReg .r8 .rbx)
  , .instr (.cmpImm8 .r8 16)
  , .jae "head_simd_ok"
  , .jmp "head_scalar"
  , .label "head_simd_ok"
  , .instr (.movdquLoad .xmm1 .rbx)
  , .instr (.pcmpeqb .xmm1 .xmm0)
  , .instr (.pmovmskb .rcx .xmm1)
  , .label "head_pop"
  , .instr (.testReg .rcx .rcx)
  , .jz "head_simd_next"
  , .instr (.decReg .r15)
  , .jz "head_simd_hit"
  , .instr (.movReg .r9 .rcx)
  , .instr (.decReg .r9)
  , .instr (.andReg .rcx .r9)
  , .jmp "head_pop"
  , .label "head_simd_hit"
  , .instr (.bsfReg .rdx .rcx)
  , .instr (.movReg .r14 .rbx)
  , .instr (.addReg .r14 .rdx)
  , .instr (.incReg .r14)
  , .instr (.subReg .r14 .r13)
  , .instr (.movReg .rbx .r13)
  ] ++
  emitWriteAllLoop .rbx .r14 "exit_1" "hdw" ++
  [ .jmp "head_done"
  , .label "head_simd_next"
  , .instr (.addImm8 .rbx 16)
  , .jmp "head_simd"
  , .label "head_scalar"
  , .instr (.cmpReg .rbx .rbp)
  , .jb "head_sc_ok"
  , .jmp "head_write_all"
  , .label "head_sc_ok"
  , .instr (.movLoad8 .rax .rbx)
  , .instr (.cmpImm8 .rax 10)
  , .jnz "head_sc_next"
  , .instr (.decReg .r15)
  , .jnz "head_sc_next"
  , .instr (.movReg .r14 .rbx)
  , .instr (.incReg .r14)
  , .instr (.subReg .r14 .r13)
  , .instr (.movReg .rbx .r13)
  ] ++
  emitWriteAllLoop .rbx .r14 "exit_1" "hds" ++
  [ .jmp "head_done"
  , .label "head_sc_next"
  , .instr (.incReg .rbx)
  , .jmp "head_scalar"
  , .label "head_write_all"
  , .instr (.movReg .r14 .rbp)
  , .instr (.subReg .r14 .r13)
  , .instr (.movReg .rbx .r13)
  , .instr (.movImm32 .r10 1)
  ] ++
  emitWriteAllLoop .rbx .r14 "exit_1" "hda" ++
  [ .jmp "head_read"
  , .label "head_rd_err"
  , .instr (.testReg .r10 .r10)
  , .jnz "exit_1"
  , .jmp "head_err"
  , .label "head_done"
  , .instr (.movImm32 .rax 3)
  , .instr (.movReg .rdi .r12)
  , .instr .syscall
  , .jmp "exit_0"
  , .label "head_err"
  , .instr (.movImm32 .rax 69632)
  , .instr (.addReg .rsp .rax)
  , .instr (.popReg .r15)
  , .jmp "fallback"
  ]

private def tailAsm : List AsmItem :=
  [ .label "cmd_tail"
  , .instr (.pushReg .r15)
  , .instr (.movImm32 .rax 69632)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsi)
  , .instr (.movImm32 .r15 10)
  , .movStr .r11 "plain_tbl"
  ] ++
  emitSkipSpaces .r12 "tl1" ++
  [ .instr (.cmpImm8 .rax 45)
  , .jnz "tail_path"
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 110)
  , .jnz "tail_err"
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 32)
  , .jnz "tail_err"
  ] ++
  emitSkipSpaces .r12 "tln" ++
  emitParseUintLineCount .r12 .r15 "tail_err" "tlp" ++
  emitSkipSpaces .r12 "tl2" ++
  [ .label "tail_path"
  , .instr (.movReg .r13 .rsp)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .r14 .rax)
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "tail_err" "tlt" ++
  emitRequireOnlySpaces .r12 "tail_go" "tail_err" "tl3" ++
  [ .label "tail_go"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rdx 0x80000)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "tail_err" ++
  [ .instr (.movReg .r12 .rax)
  , .instr (.movImm32 .rax 5)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .rsp)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "tail_err"
  ] ++
  emitCheckRegularFile .rsp "tail_err" ++
  [ .instr (.movImm32 .rax 8)
  , .instr (.movReg .rdi .r12)
  , .instr (.xorReg .rsi .rsi)
  , .instr (.movImm32 .rdx 2)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "tail_err" ++
  [ .instr (.movReg .r13 .rax)
  , .instr (.testReg .r13 .r13)
  , .jz "tail_done"
  , .instr (.testReg .r15 .r15)
  , .jz "tail_done"
  , .instr (.movReg .r14 .r13)
  , .instr (.movImm32 .r10 1)
  , .label "tail_chunk"
  , .instr (.testReg .r14 .r14)
  , .jz "tail_from_zero"
  , .instr (.movImm32 .rbp 65536)
  , .instr (.cmpReg .r14 .rbp)
  , .jae "tail_sz_ok"
  , .instr (.movReg .rbp .r14)
  , .label "tail_sz_ok"
  , .instr (.subReg .r14 .rbp)
  , .instr (.movImm32 .rax 8)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r14)
  , .instr (.xorReg .rdx .rdx)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "tail_err" ++
  [ .instr (.movReg .r8 .rsp)
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .r8 .rax)
  , .instr (.xorReg .r9 .r9)
  , .label "tail_fill"
  , .instr (.cmpReg .r9 .rbp)
  , .jb "tail_fill_go"
  , .jmp "tail_scan_init"
  , .label "tail_fill_go"
  , .instr (.xorReg .rax .rax)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r8)
  , .instr (.addReg .rsi .r9)
  , .instr (.movReg .rdx .rbp)
  , .instr (.subReg .rdx .r9)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "tail_err" ++
  [ .instr (.testReg .rax .rax)
  , .jz "tail_scan_init"
  , .instr (.addReg .r9 .rax)
  , .jmp "tail_fill"
  , .label "tail_scan_init"
  , .instr (.movReg .rbp .r9)
  , .instr (.testReg .rbp .rbp)
  , .jz "tail_from_zero"
  , .instr (.movReg .rbx .r8)
  , .instr (.addReg .rbx .rbp)
  , .label "tail_scan"
  , .instr (.cmpReg .rbx .r8)
  , .jz "tail_chunk"
  , .instr (.decReg .rbx)
  , .instr (.movLoad8 .rax .rbx)
  , .instr (.testReg .r10 .r10)
  , .jz "tail_not_first"
  , .instr (.xorReg .r10 .r10)
  , .instr (.cmpImm8 .rax 10)
  , .jz "tail_scan"
  , .jmp "tail_scan"
  , .label "tail_not_first"
  , .instr (.cmpImm8 .rax 10)
  , .jnz "tail_scan"
  , .instr (.decReg .r15)
  , .jnz "tail_scan"
  , .instr (.incReg .rbx)
  , .instr (.movReg .r9 .r8)
  , .instr (.addReg .r9 .rbp)
  , .instr (.subReg .r9 .rbx)
  , .jmp "tail_emit_buf"
  , .label "tail_from_zero"
  , .instr (.movReg .rbx .r8)
  , .instr (.movReg .r9 .rbp)
  , .label "tail_emit_buf"
  ] ++
  emitWriteAllLoop .rbx .r9 "exit_1" "tle" ++
  [ .instr (.addReg .r14 .rbp)
  , .instr (.cmpReg .r14 .r13)
  , .jb "tail_stream_seek"
  , .jmp "tail_done"
  , .label "tail_stream_seek"
  , .instr (.movImm32 .rax 8)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r14)
  , .instr (.xorReg .rdx .rdx)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "exit_1" ++
  [ .instr (.movReg .r8 .rsp)
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .r8 .rax)
  , .label "tail_stream"
  , .instr (.xorReg .rax .rax)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r8)
  , .instr (.movImm32 .rdx 65536)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "exit_1" ++
  [ .instr (.testReg .rax .rax)
  , .jz "tail_done"
  , .instr (.movReg .rbx .r8)
  , .instr (.movReg .r9 .rax)
  ] ++
  emitWriteAllLoop .rbx .r9 "exit_1" "tls" ++
  [ .jmp "tail_stream"
  , .label "tail_done"
  , .instr (.movImm32 .rax 3)
  , .instr (.movReg .rdi .r12)
  , .instr .syscall
  , .jmp "exit_0"
  , .label "tail_err"
  , .instr (.movImm32 .rax 69632)
  , .instr (.addReg .rsp .rax)
  , .instr (.popReg .r15)
  , .jmp "fallback"
  ]

private def wcAsm : List AsmItem :=
  [ .label "cmd_wc"
  , .instr (.pushReg .r15)
  , .instr (.movImm32 .rax 77824)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsi)
  , .instr (.xorReg .r15 .r15)
  ] ++
  emitSkipSpaces .r12 "wc1" ++
  [ .instr (.cmpImm8 .rax 45)
  , .jnz "wc_parse_path"
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 108)
  , .jz "wc_fl_l"
  , .instr (.cmpImm8 .rax 99)
  , .jz "wc_fl_c"
  , .instr (.cmpImm8 .rax 119)
  , .jz "wc_fl_w"
  , .jmp "wc_err"
  , .label "wc_fl_l"
  , .instr (.movImm32 .r15 1)
  , .jmp "wc_fl_sp"
  , .label "wc_fl_c"
  , .instr (.movImm32 .r15 2)
  , .jmp "wc_fl_sp"
  , .label "wc_fl_w"
  , .instr (.movImm32 .r15 3)
  , .label "wc_fl_sp"
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 32)
  , .jnz "wc_err"
  ] ++
  emitSkipSpaces .r12 "wc2" ++
  [ .label "wc_parse_path"
  , .instr (.movReg .r13 .rsp)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .r14 .rax)
  , .movStr .r11 "plain_tbl"
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "wc_err" "wc" ++
  emitRequireOnlySpaces .r12 "wc_go" "wc_err" "wc3" ++
  [ .label "wc_go"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rdx 0x80000)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "wc_err" ++
  [ .instr (.movReg .r12 .rax)
  , .instr (.movReg .r8 .rsp)
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .r8 .rax)
  , .instr (.movStore64 .r8 .r15)
  , .instr (.movReg .r15 .r8)
  , .instr (.addImm8 .r8 32)
  , .instr (.movImm32 .rax 5)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r8)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "wc_err"
  ] ++
  emitCheckRegularFile .r8 "wc_err" ++
  [ .instr (.movLoad64Disp8 .rax .r8 48)
  , .instr (.movReg .rcx .r15)
  , .instr (.addImm8 .rcx 8)
  , .instr (.movStore64 .rcx .rax)
  , .instr (.movLoad64Disp8 .rax .r15 0)
  , .instr (.cmpImm8 .rax 2)
  , .jz "wc_done"
  , .instr (.cmpImm8 .rax 1)
  , .jz "wc_lines_only"
  ] ++
  [ .jmp "wc_words_start"
  , .label "wc_lines_only"
  , .instr (.xorReg .r13 .r13)
  , .instr (.movReg .r8 .rsp)
  , .instr (.movImm32 .rax 12288)
  , .instr (.addReg .r8 .rax)
  ] ++
  emitSplatByte .xmm0 10 ++
  [ .label "wcl_read"
  , .instr (.xorReg .rax .rax)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r8)
  , .instr (.movImm32 .rdx 65536)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "wc_err" ++
  [ .instr (.testReg .rax .rax)
  , .jz "wc_done"
  , .instr (.movReg .rbx .r8)
  , .instr (.movReg .rbp .r8)
  , .instr (.addReg .rbp .rax)
  , .label "wcl_simd"
  , .instr (.movReg .r9 .rbp)
  , .instr (.subReg .r9 .rbx)
  , .instr (.cmpImm8 .r9 16)
  , .jae "wcl_simd_ok"
  , .jmp "wcl_scalar"
  , .label "wcl_simd_ok"
  , .instr (.movdquLoad .xmm1 .rbx)
  , .instr (.pcmpeqb .xmm1 .xmm0)
  , .instr (.pmovmskb .rcx .xmm1)
  ] ++
  emitPopcountAdd .rcx .r13 .r9 "wcl" ++
  [ .instr (.addImm8 .rbx 16)
  , .jmp "wcl_simd"
  , .label "wcl_scalar"
  , .instr (.cmpReg .rbx .rbp)
  , .jb "wcl_sc_ok"
  , .jmp "wcl_read"
  , .label "wcl_sc_ok"
  , .instr (.movLoad8 .rax .rbx)
  , .instr (.cmpImm8 .rax 10)
  , .jnz "wcl_sc_next"
  , .instr (.incReg .r13)
  , .label "wcl_sc_next"
  , .instr (.incReg .rbx)
  , .jmp "wcl_scalar"

  , .label "wc_words_start"
  , .instr (.xorReg .r13 .r13)
  , .instr (.xorReg .r14 .r14)
  , .instr (.xorReg .r10 .r10)
  , .instr (.movReg .r8 .rsp)
  , .instr (.movImm32 .rax 12288)
  , .instr (.addReg .r8 .rax)
  ] ++
  emitSplatByte .xmm0 32 ++
  emitSplatByte .xmm1 10 ++
  emitSplatByte .xmm2 9 ++
  emitSplatByte .xmm3 13 ++
  emitSplatByte .xmm4 11 ++
  emitSplatByte .xmm5 12 ++
  [ .label "wcw_read"
  , .instr (.xorReg .rax .rax)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r8)
  , .instr (.movImm32 .rdx 65536)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "wc_err" ++
  [ .instr (.testReg .rax .rax)
  , .jz "wc_done"
  , .instr (.movReg .rbx .r8)
  , .instr (.movReg .rbp .r8)
  , .instr (.addReg .rbp .rax)
  , .label "wcw_simd"
  , .instr (.movReg .r9 .rbp)
  , .instr (.subReg .r9 .rbx)
  , .instr (.cmpImm8 .r9 16)
  , .jae "wcw_simd_ok"
  , .jmp "wcw_scalar"
  , .label "wcw_simd_ok"
  , .instr (.movdquLoad .xmm6 .rbx)
  , .instr (.movdqaReg .xmm7 .xmm6)
  , .instr (.pcmpeqb .xmm7 .xmm1)
  , .instr (.pmovmskb .rdx .xmm7)
  , .instr (.movReg .rcx .rdx)
  ] ++
  emitPopcountAdd .rdx .r13 .r9 "wcwn" ++
  [ .instr (.movdqaReg .xmm7 .xmm6)
  , .instr (.pcmpeqb .xmm7 .xmm0)
  , .instr (.pmovmskb .rax .xmm7)
  , .instr (.orReg .rcx .rax)
  , .instr (.movdqaReg .xmm7 .xmm6)
  , .instr (.pcmpeqb .xmm7 .xmm2)
  , .instr (.pmovmskb .rax .xmm7)
  , .instr (.orReg .rcx .rax)
  , .instr (.movdqaReg .xmm7 .xmm6)
  , .instr (.pcmpeqb .xmm7 .xmm3)
  , .instr (.pmovmskb .rax .xmm7)
  , .instr (.orReg .rcx .rax)
  , .instr (.movdqaReg .xmm7 .xmm6)
  , .instr (.pcmpeqb .xmm7 .xmm4)
  , .instr (.pmovmskb .rax .xmm7)
  , .instr (.orReg .rcx .rax)
  , .instr (.movdqaReg .xmm7 .xmm6)
  , .instr (.pcmpeqb .xmm7 .xmm5)
  , .instr (.pmovmskb .rax .xmm7)
  , .instr (.orReg .rcx .rax)
  , .instr (.movImm32 .r9 0xFFFF)
  , .instr (.xorReg .rcx .r9)
  , .instr (.movReg .rax .rcx)
  , .instr (.shlImm8 .rax 1)
  , .instr (.orReg .rax .r10)
  , .instr (.movReg .r10 .rcx)
  , .instr (.shrImm8 .r10 15)
  , .instr (.xorReg .rax .r9)
  , .instr (.andReg .rcx .rax)
  ] ++
  emitPopcountAdd .rcx .r14 .r9 "wcww" ++
  [ .instr (.addImm8 .rbx 16)
  , .jmp "wcw_simd"
  , .label "wcw_scalar"
  , .instr (.cmpReg .rbx .rbp)
  , .jb "wcw_sc_ok"
  , .jmp "wcw_read"
  , .label "wcw_sc_ok"
  , .instr (.movLoad8 .rax .rbx)
  , .instr (.cmpImm8 .rax 10)
  , .jz "wcw_sc_nl"
  , .instr (.cmpImm8 .rax 32)
  , .jz "wcw_sc_ws"
  , .instr (.cmpImm8 .rax 9)
  , .jb "wcw_sc_nw"
  , .instr (.cmpImm8 .rax 14)
  , .jb "wcw_sc_ws"
  , .jmp "wcw_sc_nw"
  , .label "wcw_sc_nl"
  , .instr (.incReg .r13)
  , .label "wcw_sc_ws"
  , .instr (.xorReg .r10 .r10)
  , .jmp "wcw_sc_next"
  , .label "wcw_sc_nw"
  , .instr (.testReg .r10 .r10)
  , .jnz "wcw_sc_next"
  , .instr (.incReg .r14)
  , .instr (.movImm32 .r10 1)
  , .label "wcw_sc_next"
  , .instr (.incReg .rbx)
  , .jmp "wcw_scalar"

  , .label "wc_done"
  , .instr (.movImm32 .rax 3)
  , .instr (.movReg .rdi .r12)
  , .instr .syscall
  , .instr (.movReg .r8 .r14)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 4352)
  , .instr (.addReg .r14 .rax)
  , .instr (.movReg .r12 .r14)
  , .instr (.movLoad64Disp8 .rax .r15 0)
  , .instr (.testReg .rax .rax)
  , .jz "wc_fmt_all"
  , .instr (.cmpImm8 .rax 1)
  , .jz "wc_fmt_l"
  , .instr (.cmpImm8 .rax 2)
  , .jz "wc_fmt_c"
  , .instr (.movReg .rax .r8)
  , .jmp "wc_fmt_single"
  , .label "wc_fmt_l"
  , .instr (.movReg .rax .r13)
  , .jmp "wc_fmt_single"
  , .label "wc_fmt_c"
  , .instr (.movLoad64Disp8 .rax .r15 8)
  , .label "wc_fmt_single"
  ] ++
  emitFormatU64NoNl "wcs" ++
  [ .jmp "wc_fmt_tail"
  , .label "wc_fmt_all"
  , .instr (.movLoad64Disp8 .rax .r15 8)
  , .instr (.xorReg .r9 .r9)
  , .instr (.movImm32 .rbx 10)
  , .label "wc_wid"
  , .instr (.xorReg .rdx .rdx)
  , .instr (.divReg .rbx)
  , .instr (.incReg .r9)
  , .instr (.testReg .rax .rax)
  , .jnz "wc_wid"
  , .instr (.movReg .rax .r13)
  ] ++
  emitFormatU64Width "wcal" ++
  [ .instr (.movImm32 .rax 32)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movReg .rax .r8)
  ] ++
  emitFormatU64Width "wcaw" ++
  [ .instr (.movImm32 .rax 32)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movLoad64Disp8 .rax .r15 8)
  ] ++
  emitFormatU64Width "wcac" ++
  [ .label "wc_fmt_tail"
  , .instr (.movImm32 .rax 32)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movReg .rsi .rsp)
  , .instr (.movReg .r9 .r12)
  , .instr (.movImm32 .rax 4500)
  , .instr (.addReg .r9 .rax)
  ] ++
  emitCopyCStr .rsi .r14 .r9 "wc_err" "wcp" ++
  [ .instr (.movImm32 .rax 10)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.subReg .r14 .r12)
  ] ++
  emitWriteAllLoop .r12 .r14 "wc_err" "lwc" ++
  [ .jmp "exit_0"
  , .label "wc_err"
  , .instr (.movImm32 .rax 77824)
  , .instr (.addReg .rsp .rax)
  , .instr (.popReg .r15)
  , .jmp "fallback"
  ]

private def grepAsm : List AsmItem :=
  [ .label "cmd_grep"
  , .instr (.pushReg .r15)
  , .instr (.movImm32 .rax 4864)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsi)
  , .instr (.xorReg .rax .rax)
  , .instr (.movStore64 .rsp .rax)
  , .movStr .r11 "plain_tbl"
  ] ++
  emitSkipSpaces .r12 "gr1" ++
  [ .instr (.cmpImm8 .rax 45)
  , .jnz "grep_parse_pat"
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 99)
  , .jz "gr_fl_c"
  , .instr (.cmpImm8 .rax 110)
  , .jz "gr_fl_n"
  , .instr (.cmpImm8 .rax 70)
  , .jz "gr_fl_F"
  , .instr (.cmpImm8 .rax 113)
  , .jz "gr_fl_q"
  , .jmp "grep_err"
  , .label "gr_fl_c"
  , .instr (.movImm32 .rax 1)
  , .jmp "gr_fl_set"
  , .label "gr_fl_n"
  , .instr (.movImm32 .rax 2)
  , .jmp "gr_fl_set"
  , .label "gr_fl_F"
  , .instr (.movImm32 .rax 3)
  , .jmp "gr_fl_set"
  , .label "gr_fl_q"
  , .instr (.movImm32 .rax 4)
  , .label "gr_fl_set"
  , .instr (.movStore64 .rsp .rax)
  , .instr (.incReg .r12)
  , .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 32)
  , .jnz "grep_err"
  ] ++
  emitSkipSpaces .r12 "gr1b" ++
  [ .label "grep_parse_pat"
  , .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 256)
  , .instr (.addReg .r13 .rax)
  , .instr (.movReg .r14 .r13)
  , .instr (.movImm32 .rax 511)
  , .instr (.addReg .r14 .rax)
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "grep_err" "grp1" ++
  [ .instr (.movLoad8 .rax .r12)
  , .instr (.cmpImm8 .rax 32)
  , .jnz "grep_err"
  ] ++
  emitSkipSpaces .r12 "gr2" ++
  [ .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 768)
  , .instr (.addReg .r13 .rax)
  , .instr (.movReg .r14 .r13)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .r14 .rax)
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "grep_err" "grp2" ++
  emitRequireOnlySpaces .r12 "grep_go" "grep_err" "gr3" ++
  [ .label "grep_go"
  , .instr (.movReg .r12 .rsp)
  , .instr (.movImm32 .rax 256)
  , .instr (.addReg .r12 .rax)
  , .instr (.movReg .r15 .rsp)
  , .instr (.movImm32 .rax 768)
  , .instr (.addReg .r15 .rax)
  , .instr (.movLoad64Disp8 .rdx .rsp 0)
  , .instr (.xorReg .r13 .r13)
  , .label "lg_plen"
  , .instr (.movReg .rdi .r12)
  , .instr (.addReg .rdi .r13)
  , .instr (.movLoad8 .rax .rdi)
  , .instr (.testReg .rax .rax)
  , .jz "lg_plen_done"
  , .instr (.cmpImm8 .rdx 3)
  , .jz "lg_plen_ok"
  , .instr (.cmpImm8 .rax 46)
  , .jz "grep_err"
  , .instr (.testReg .r13 .r13)
  , .jnz "lg_plen_ok"
  , .instr (.cmpImm8 .rax 94)
  , .jz "grep_err"
  , .label "lg_plen_ok"
  , .instr (.incReg .r13)
  , .jmp "lg_plen"
  , .label "lg_plen_done"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movReg .rsi .r15)
  , .instr (.movImm32 .rdx 0x80000)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "grep_err" ++
  [ .instr (.movReg .r8 .rax)
  , .instr (.movReg .rsi .rsp)
  , .instr (.addImm8 .rsi 64)
  , .instr (.movImm32 .rax 5)
  , .instr (.movReg .rdi .r8)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "grep_err"
  , .instr (.movReg .rsi .rsp)
  , .instr (.addImm8 .rsi 64)
  ] ++
  emitCheckRegularFile .rsi "grep_err" ++
  [ .instr (.movLoad64Disp8 .r15 .rsi 48)
  , .instr (.xorReg .rbp .rbp)
  , .instr (.movReg .rcx .rsp)
  , .instr (.addImm8 .rcx 8)
  , .instr (.movStore64 .rcx .rbp)
  , .instr (.movImm32 .rax 1)
  , .instr (.movReg .rcx .rsp)
  , .instr (.addImm8 .rcx 16)
  , .instr (.movStore64 .rcx .rax)
  , .instr (.testReg .r15 .r15)
  , .jz "lg_scan_done"
  , .instr (.movImm32 .rax 9)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.movReg .rsi .r15)
  , .instr (.movImm32 .rdx 1)
  , .instr (.movImm32 .r10 2)
  , .instr (.xorReg .r9 .r9)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "grep_err" ++
  [ .instr (.movReg .r14 .rax)
  , .instr (.movReg .rcx .rsp)
  , .instr (.addImm8 .rcx 24)
  , .instr (.movStore64 .rcx .r14)
  , .instr (.addReg .r15 .r14)
  , .instr (.movReg .rax .r15)
  , .instr (.subReg .rax .r14)
  , .instr (.cmpReg .rax .r13)
  , .jae "lg_len_ok"
  , .jmp "lg_scan_done"
  , .label "lg_len_ok"
  , .instr (.movLoad8 .r10 .r12)
  , .instr (.movqToXmm .xmm0 .r10)
  , .instr (.punpcklbw .xmm0 .xmm0)
  , .instr (.punpcklwd .xmm0 .xmm0)
  , .instr (.pshufd .xmm0 .xmm0 0)
  ] ++
  emitSplatByte .xmm2 10 ++
  [ .instr (.movReg .rbx .r14)
  , .instr (.xorReg .rbp .rbp)
  , .label "lg_scan_loop"
  , .instr (.movReg .rax .r15)
  , .instr (.subReg .rax .rbx)
  , .instr (.cmpReg .rax .r13)
  , .jae "lg_sd_1"
  , .jmp "lg_scan_done"
  , .label "lg_sd_1"
  , .instr (.cmpImm8 .rax 16)
  , .jae "lg_sl_1"
  , .jmp "lg_scalar"
  , .label "lg_sl_1"
  , .instr (.movReg .r11 .r15)
  , .instr (.subImm8 .r11 15)
  , .label "lg_simd"
  , .instr (.cmpReg .rbx .r11)
  , .jb "lg_sl_2"
  , .jmp "lg_scalar"
  , .label "lg_sl_2"
  , .instr (.movdquLoad .xmm1 .rbx)
  , .instr (.pcmpeqb .xmm1 .xmm0)
  , .instr (.pmovmskb .rcx .xmm1)
  , .instr (.testReg .rcx .rcx)
  , .jnz "lg_simd_hit"
  , .instr (.addImm8 .rbx 16)
  , .jmp "lg_simd"
  , .label "lg_simd_hit"
  , .instr (.bsfReg .rdx .rcx)
  , .instr (.movReg .rsi .rbx)
  , .instr (.addReg .rsi .rdx)
  , .instr (.movReg .rdi .r15)
  , .instr (.subReg .rdi .rsi)
  , .instr (.cmpReg .rdi .r13)
  , .jae "lg_sd_2"
  , .jmp "lg_scan_done"
  , .label "lg_sd_2"
  , .instr (.movImm32 .rdi 1)
  , .label "lg_simd_cmp"
  , .instr (.cmpReg .rdi .r13)
  , .jb "lg_em_1"
  , .jmp "lg_emit"
  , .label "lg_em_1"
  , .instr (.movReg .rax .r12)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r8 .rax)
  , .instr (.movReg .rax .rsi)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r9 .rax)
  , .instr (.cmpReg .r8 .r9)
  , .jnz "lg_simd_next"
  , .instr (.incReg .rdi)
  , .jmp "lg_simd_cmp"
  , .label "lg_simd_next"
  , .instr (.movReg .rax .rcx)
  , .instr (.decReg .rax)
  , .instr (.andReg .rcx .rax)
  , .jnz "lg_simd_hit"
  , .instr (.addImm8 .rbx 16)
  , .jmp "lg_simd"
  , .label "lg_scalar"
  , .instr (.movReg .rax .r15)
  , .instr (.subReg .rax .rbx)
  , .instr (.cmpReg .rax .r13)
  , .jae "lg_sd_3"
  , .jmp "lg_scan_done"
  , .label "lg_sd_3"
  , .instr (.movLoad8 .rax .rbx)
  , .instr (.cmpReg .rax .r10)
  , .jnz "lg_sc_adv"
  , .instr (.movReg .rsi .rbx)
  , .instr (.movImm32 .rdi 1)
  , .label "lg_sc_cmp"
  , .instr (.cmpReg .rdi .r13)
  , .jb "lg_em_2"
  , .jmp "lg_emit"
  , .label "lg_em_2"
  , .instr (.movReg .rax .r12)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r8 .rax)
  , .instr (.movReg .rax .rsi)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r9 .rax)
  , .instr (.cmpReg .r8 .r9)
  , .jnz "lg_sc_adv"
  , .instr (.incReg .rdi)
  , .jmp "lg_sc_cmp"
  , .label "lg_sc_adv"
  , .instr (.incReg .rbx)
  , .jmp "lg_scalar"
  , .label "lg_emit"
  , .instr (.movImm32 .rbp 1)
  , .instr (.movLoad64Disp8 .rax .rsp 0)
  , .instr (.cmpImm8 .rax 4)
  , .jz "exit_0"
  , .instr (.movReg .r8 .rsi)
  , .label "lg_ls"
  , .instr (.cmpReg .r8 .r14)
  , .jz "lg_ls_done"
  , .instr (.movReg .rax .r8)
  , .instr (.decReg .rax)
  , .instr (.movLoad8 .rdi .rax)
  , .instr (.cmpImm8 .rdi 10)
  , .jz "lg_ls_done"
  , .instr (.movReg .r8 .rax)
  , .jmp "lg_ls"
  , .label "lg_ls_done"
  , .instr (.movReg .r9 .rsi)
  , .label "lg_le"
  , .instr (.cmpReg .r9 .r15)
  , .jz "lg_le_done"
  , .instr (.movLoad8 .rdi .r9)
  , .instr (.cmpImm8 .rdi 10)
  , .jz "lg_le_inc"
  , .instr (.incReg .r9)
  , .jmp "lg_le"
  , .label "lg_le_inc"
  , .instr (.incReg .r9)
  , .label "lg_le_done"
  , .instr (.movLoad64Disp8 .rax .rsp 0)
  , .instr (.cmpImm8 .rax 1)
  , .jz "lg_do_count"
  , .instr (.cmpImm8 .rax 2)
  , .jz "lg_do_lineno"
  , .jmp "lg_wr"
  , .label "lg_do_count"
  , .instr (.movLoad64Disp8 .rax .rsp 8)
  , .instr (.incReg .rax)
  , .instr (.movReg .rcx .rsp)
  , .instr (.addImm8 .rcx 8)
  , .instr (.movStore64 .rcx .rax)
  , .instr (.movReg .rbx .r9)
  , .jmp "lg_scan_loop"
  , .label "lg_do_lineno"
  , .instr (.movLoad64Disp8 .rbx .rsp 24)
  , .instr (.movLoad64Disp8 .rsi .rsp 16)
  , .label "lgn_simd"
  , .instr (.movReg .rax .r8)
  , .instr (.subReg .rax .rbx)
  , .instr (.cmpImm8 .rax 16)
  , .jae "lgn_simd_ok"
  , .jmp "lgn_sc"
  , .label "lgn_simd_ok"
  , .instr (.movdquLoad .xmm1 .rbx)
  , .instr (.pcmpeqb .xmm1 .xmm2)
  , .instr (.pmovmskb .rcx .xmm1)
  ] ++
  emitPopcountAdd .rcx .rsi .rdi "lgn" ++
  [ .instr (.addImm8 .rbx 16)
  , .jmp "lgn_simd"
  , .label "lgn_sc"
  , .instr (.cmpReg .rbx .r8)
  , .jb "lgn_sc_ok"
  , .jmp "lgn_done"
  , .label "lgn_sc_ok"
  , .instr (.movLoad8 .rax .rbx)
  , .instr (.cmpImm8 .rax 10)
  , .jnz "lgn_sc_nx"
  , .instr (.incReg .rsi)
  , .label "lgn_sc_nx"
  , .instr (.incReg .rbx)
  , .jmp "lgn_sc"
  , .label "lgn_done"
  , .instr (.movReg .rax .rsi)
  , .instr (.incReg .rsi)
  , .instr (.movReg .rcx .rsp)
  , .instr (.addImm8 .rcx 16)
  , .instr (.movStore64 .rcx .rsi)
  , .instr (.movReg .rcx .rsp)
  , .instr (.addImm8 .rcx 24)
  , .instr (.movStore64 .rcx .r9)
  , .instr (.pushReg .r14)
  , .instr (.movReg .r14 .rsp)
  , .instr (.addImm8 .r14 40)
  ] ++
  emitFormatU64NoNl "lgnf" ++
  [ .instr (.movImm32 .rax 58)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movReg .rsi .rsp)
  , .instr (.addImm8 .rsi 40)
  , .instr (.subReg .r14 .rsi)
  ] ++
  emitWriteAllLoop .rsi .r14 "exit_1" "lgnw" ++
  [ .instr (.popReg .r14)
  , .label "lg_wr"
  , .instr (.cmpReg .r8 .r9)
  , .jz "lg_wr_done"
  , .instr (.movImm32 .rax 1)
  , .instr (.movImm32 .rdi 1)
  , .instr (.movReg .rsi .r8)
  , .instr (.movReg .rdx .r9)
  , .instr (.subReg .rdx .r8)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "exit_1" ++
  [ .instr (.testReg .rax .rax)
  , .jz "exit_1"
  , .instr (.addReg .r8 .rax)
  , .jmp "lg_wr"
  , .label "lg_wr_done"
  , .instr (.movReg .rax .r9)
  , .instr (.decReg .rax)
  , .instr (.movLoad8 .rdi .rax)
  , .instr (.cmpImm8 .rdi 10)
  , .jz "lg_nl_done"
  , .instr (.movImm32 .rax 10)
  , .instr (.movReg .rsi .rsp)
  , .instr (.addImm8 .rsi 32)
  , .instr (.movStore8 .rsi .rax)
  , .instr (.movImm32 .rax 1)
  , .instr (.movImm32 .rdi 1)
  , .instr (.movImm32 .rdx 1)
  , .instr .syscall
  , .label "lg_nl_done"
  , .instr (.movReg .rbx .r9)
  , .jmp "lg_scan_loop"
  , .label "lg_scan_done"
  , .instr (.movLoad64Disp8 .rax .rsp 0)
  , .instr (.cmpImm8 .rax 1)
  , .jnz "lg_exit_chk"
  , .instr (.movLoad64Disp8 .rax .rsp 8)
  , .instr (.movReg .r14 .rsp)
  , .instr (.addImm8 .r14 32)
  ] ++
  emitFormatU64 "lgcf" ++
  [ .instr (.movReg .rsi .rsp)
  , .instr (.addImm8 .rsi 32)
  , .instr (.subReg .r14 .rsi)
  ] ++
  emitWriteAllLoop .rsi .r14 "exit_1" "lgcw" ++
  [ .label "lg_exit_chk"
  , .instr (.testReg .rbp .rbp)
  , .jz "exit_1"
  , .jmp "exit_0"
  , .label "grep_err"
  , .instr (.movImm32 .rax 4864)
  , .instr (.addReg .rsp .rax)
  , .instr (.popReg .r15)
  , .jmp "fallback"
  ]

private def lsAsm : List AsmItem :=
  [ .label "cmd_ls"
  , .instr (.pushReg .r15)
  , .instr (.movImm32 .rax 55296)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsi)
  , .instr (.movImm32 .rax 16)
  , .instr (.movImm32 .rdi 1)
  , .instr (.movImm32 .rsi 0x5401)
  , .instr (.movReg .rdx .rsp)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jz "ls_err"
  , .movStr .r11 "plain_tbl"
  ] ++
  emitSkipSpaces .r12 "ls1" ++
  [ .instr (.testReg .rax .rax)
  , .jz "ls_dot"
  , .instr (.movReg .r13 .rsp)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .r14 .rax)
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "ls_err" "lsp" ++
  emitRequireOnlySpaces .r12 "ls_open" "ls_err" "ls2" ++
  [ .label "ls_dot"
  , .instr (.movImm32 .rax 46)
  , .instr (.movStore8 .rsp .rax)
  , .instr (.movReg .rcx .rsp)
  , .instr (.incReg .rcx)
  , .instr (.xorReg .rax .rax)
  , .instr (.movStore8 .rcx .rax)
  , .label "ls_open"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rdx 0x90000)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "ls_err" ++
  [ .instr (.movReg .r12 .rax)
  , .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 4096)
  , .instr (.addReg .r13 .rax)
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 6144)
  , .instr (.addReg .r14 .rax)
  , .instr (.movReg .r15 .r14)
  , .instr (.movImm32 .rax 32768)
  , .instr (.addReg .r15 .rax)
  , .instr (.xorReg .rbp .rbp)
  , .label "ls_gd_loop"
  , .instr (.movReg .rdx .r15)
  , .instr (.subReg .rdx .r14)
  , .instr (.movImm32 .rcx 300)
  , .instr (.cmpReg .rdx .rcx)
  , .jae "ls_gd_go"
  , .jmp "ls_err"
  , .label "ls_gd_go"
  , .instr (.movImm32 .rax 217)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r14)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "ls_err" ++
  [ .instr (.testReg .rax .rax)
  , .jz "ls_gd_done"
  , .instr (.movReg .rbx .r14)
  , .instr (.addReg .r14 .rax)
  , .label "ls_walk"
  , .instr (.cmpReg .rbx .r14)
  , .jb "ls_walk_ok"
  , .jmp "ls_gd_loop"
  , .label "ls_walk_ok"
  , .instr (.movReg .rcx .rbx)
  , .instr (.addImm8 .rcx 16)
  , .instr (.movLoad8 .rax .rcx)
  , .instr (.incReg .rcx)
  , .instr (.movLoad8 .rdx .rcx)
  , .instr (.shlImm8 .rdx 8)
  , .instr (.addReg .rax .rdx)
  , .instr (.testReg .rax .rax)
  , .jz "ls_err"
  , .instr (.movReg .r8 .rbx)
  , .instr (.addImm8 .r8 19)
  , .instr (.movLoad8 .rdx .r8)
  , .instr (.testReg .rdx .rdx)
  , .jz "ls_walk_next"
  , .instr (.cmpImm8 .rdx 46)
  , .jz "ls_walk_next"
  , .instr (.movImm32 .rcx 256)
  , .instr (.cmpReg .rbp .rcx)
  , .jb "ls_add_ok"
  , .jmp "ls_err"
  , .label "ls_add_ok"
  , .instr (.movReg .rcx .rbp)
  , .instr (.shlImm8 .rcx 3)
  , .instr (.addReg .rcx .r13)
  , .instr (.movStore64 .rcx .r8)
  , .instr (.incReg .rbp)
  , .label "ls_walk_next"
  , .instr (.addReg .rbx .rax)
  , .jmp "ls_walk"
  , .label "ls_gd_done"
  , .instr (.movImm32 .rax 3)
  , .instr (.movReg .rdi .r12)
  , .instr .syscall
  , .instr (.testReg .rbp .rbp)
  , .jz "exit_0"
  , .instr (.movImm32 .r8 1)
  , .label "ls_sort_i"
  , .instr (.cmpReg .r8 .rbp)
  , .jb "ls_sort_ok"
  , .jmp "ls_sort_done"
  , .label "ls_sort_ok"
  , .instr (.movReg .rcx .r8)
  , .instr (.shlImm8 .rcx 3)
  , .instr (.addReg .rcx .r13)
  , .instr (.movLoad64Disp8 .r10 .rcx 0)
  , .instr (.movReg .r9 .r8)
  , .label "ls_sort_j"
  , .instr (.testReg .r9 .r9)
  , .jz "ls_ins"
  , .instr (.movReg .rcx .r9)
  , .instr (.decReg .rcx)
  , .instr (.shlImm8 .rcx 3)
  , .instr (.addReg .rcx .r13)
  , .instr (.movLoad64Disp8 .r11 .rcx 0)
  , .instr (.movReg .rsi .r11)
  , .instr (.movReg .rdi .r10)
  , .label "ls_cmp"
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.movLoad8 .rdx .rdi)
  , .instr (.cmpReg .rax .rdx)
  , .jnz "ls_cmp_diff"
  , .instr (.testReg .rax .rax)
  , .jz "ls_ins"
  , .instr (.incReg .rsi)
  , .instr (.incReg .rdi)
  , .jmp "ls_cmp"
  , .label "ls_cmp_diff"
  , .instr (.cmpReg .rax .rdx)
  , .jb "ls_ins"
  , .instr (.movReg .rcx .r9)
  , .instr (.shlImm8 .rcx 3)
  , .instr (.addReg .rcx .r13)
  , .instr (.movStore64 .rcx .r11)
  , .instr (.decReg .r9)
  , .jmp "ls_sort_j"
  , .label "ls_ins"
  , .instr (.movReg .rcx .r9)
  , .instr (.shlImm8 .rcx 3)
  , .instr (.addReg .rcx .r13)
  , .instr (.movStore64 .rcx .r10)
  , .instr (.incReg .r8)
  , .jmp "ls_sort_i"
  , .label "ls_sort_done"
  , .instr (.movReg .r14 .rsp)
  , .instr (.movImm32 .rax 38912)
  , .instr (.addReg .r14 .rax)
  , .instr (.movReg .r12 .r14)
  , .instr (.movReg .r15 .r14)
  , .instr (.movImm32 .rax 16383)
  , .instr (.addReg .r15 .rax)
  , .instr (.xorReg .r8 .r8)
  , .label "ls_out_loop"
  , .instr (.cmpReg .r8 .rbp)
  , .jb "ls_out_ok"
  , .jmp "ls_out_write"
  , .label "ls_out_ok"
  , .instr (.movReg .rcx .r8)
  , .instr (.shlImm8 .rcx 3)
  , .instr (.addReg .rcx .r13)
  , .instr (.movLoad64Disp8 .rsi .rcx 0)
  ] ++
  emitCopyCStr .rsi .r14 .r15 "ls_err" "lso" ++
  [ .instr (.cmpReg .r14 .r15)
  , .jb "ls_nl_ok"
  , .jmp "ls_err"
  , .label "ls_nl_ok"
  , .instr (.movImm32 .rax 10)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.incReg .r8)
  , .jmp "ls_out_loop"
  , .label "ls_out_write"
  , .instr (.subReg .r14 .r12)
  ] ++
  emitWriteAllLoop .r12 .r14 "ls_err" "lsw" ++
  [ .jmp "exit_0"
  , .label "ls_err"
  , .instr (.movImm32 .rax 55296)
  , .instr (.addReg .rsp .rax)
  , .instr (.popReg .r15)
  , .jmp "fallback"
  ]

private def statAsm : List AsmItem :=
  [ .label "cmd_stat"
  , .instr (.pushReg .r15)
  , .instr (.movImm32 .rax 4608)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsi)
  , .movStr .r11 "plain_tbl"
  ] ++
  emitSkipSpaces .r12 "st1" ++
  [ .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 512)
  , .instr (.addReg .r13 .rax)
  , .instr (.movReg .r14 .r13)
  , .instr (.movImm32 .rax 4095)
  , .instr (.addReg .r14 .rax)
  ] ++
  emitCopyPlainToken .r12 .r13 .r14 .r11 "stat_err" "st" ++
  emitRequireOnlySpaces .r12 "stat_go" "stat_err" "st2" ++
  [ .label "stat_go"
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rax 512)
  , .instr (.addReg .rsi .rax)
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movImm32 .rdx 0x80000)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "stat_err" ++
  [ .instr (.movReg .r12 .rax)
  , .instr (.movImm32 .rax 5)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .rsp)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "stat_err"
  , .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 256)
  , .instr (.addReg .r13 .rax)
  , .instr (.movReg .r14 .r13)
  ] ++
  emitCopyFixed "s_type" 5 .r14 "lcp_t" ++
  [ .instr (.movReg .r14 .rdi)
  , .instr (.movLoad32Disp8 .r15 .rsp 24)
  ] ++
  emitStatType "lst_" ++
  emitCopyFixed "s_mode" 5 .r14 "lcp_m" ++
  [ .instr (.movReg .r14 .rdi) ] ++
  emitOctalMode ++
  emitCopyFixed "s_uid" 4 .r14 "lcp_u" ++
  [ .instr (.movReg .r14 .rdi)
  , .instr (.movLoad32Disp8 .rax .rsp 28)
  ] ++
  emitFormatU64 "luid" ++
  emitCopyFixed "s_gid" 4 .r14 "lcp_g" ++
  [ .instr (.movReg .r14 .rdi)
  , .instr (.movLoad32Disp8 .rax .rsp 32)
  ] ++
  emitFormatU64 "lgid" ++
  emitCopyFixed "s_size" 5 .r14 "lcp_s" ++
  [ .instr (.movReg .r14 .rdi)
  , .instr (.movLoad64Disp8 .rax .rsp 48)
  ] ++
  emitFormatU64 "lsize" ++
  [ .instr (.subReg .r14 .r13) ] ++
  emitWriteAllLoop .r13 .r14 "stat_err" "lst" ++
  [ .jmp "exit_0"
  , .label "stat_err"
  , .instr (.movImm32 .rax 4608)
  , .instr (.addReg .rsp .rax)
  , .instr (.popReg .r15)
  , .jmp "fallback"
  ]

private def tailDispatchAsm : List AsmItem :=
  [ .label "exit_0" ] ++
  (emitExitGroup 0).map .instr ++
  [ .label "exit_1" ] ++
  (emitExitGroup 1).map .instr ++

  [ .label "fallback"
  , .instr (.movReg .rsp .r15)
  , .instr (.movImm32 .rax 157)
  , .instr (.movImm32 .rdi 36)
  , .instr (.movImm32 .rsi 1)
  , .instr (.xorReg .rdx .rdx)
  , .instr (.xorReg .r10 .r10)
  , .instr (.xorReg .r8 .r8)
  , .instr .syscall
  , .instr (.movLoad64Disp8 .r12 .r15 0)
  , .instr (.movReg .r13 .r15)
  , .instr (.addImm8 .r13 8)
  , .instr (.movReg .r14 .r12)
  , .instr (.shlImm8 .r14 3)
  , .instr (.addReg .r14 .r15)
  , .instr (.addImm8 .r14 16)
  , .instr (.movImm32 .rax 4224)
  , .instr (.subReg .rsp .rax)
  , .instr (.movImm32 .rax 89)
  , .movStr .rdi "proc_exe"
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rdx 4096)
  , .instr .syscall
  ] ++
  emitCheckSyscallNeg "fb_abs" ++
  [ .instr (.testReg .rax .rax)
  , .jz "fb_abs"
  , .instr (.movImm32 .rcx 4096)
  , .instr (.cmpReg .rax .rcx)
  , .jb "fb_rl_ok"
  , .jmp "fb_abs"
  , .label "fb_rl_ok"
  , .instr (.movReg .rbx .rsp)
  , .instr (.addReg .rbx .rax)
  , .label "fb_slash"
  , .instr (.cmpReg .rbx .rsp)
  , .jz "fb_abs"
  , .instr (.decReg .rbx)
  , .instr (.movLoad8 .rcx .rbx)
  , .instr (.cmpImm8 .rcx 47)
  , .jz "fb_found"
  , .jmp "fb_slash"
  , .label "fb_found"
  , .instr (.incReg .rbx)
  , .instr (.movReg .rbp .rbx)
  ] ++
  emitCopyFixed "sib_core" 11 .rbp "fbc" ++
  [ .instr (.movImm32 .rax 59)
  , .instr (.movReg .rdi .rsp)
  , .instr (.movReg .rsi .r13)
  , .instr (.movReg .rdx .r14)
  , .instr .syscall
  ] ++
  emitCopyFixed "sib_repl" 10 .rbp "fbr" ++
  [ .instr (.movImm32 .rax 59)
  , .instr (.movReg .rdi .rsp)
  , .instr (.movReg .rsi .r13)
  , .instr (.movReg .rdx .r14)
  , .instr .syscall
  , .label "fb_abs"
  , .instr (.movImm32 .rax 59)
  , .movStr .rdi "abs_core"
  , .instr (.movReg .rsi .r13)
  , .instr (.movReg .rdx .r14)
  , .instr .syscall
  , .instr (.movImm32 .rax 59)
  , .movStr .rdi "abs_repl"
  , .instr (.movReg .rsi .r13)
  , .instr (.movReg .rdx .r14)
  , .instr .syscall
  ] ++
  (emitExitGroup 127).map .instr


private def emitMatchCStr (strReg : Reg) (word : String) (onMismatch : String) : List AsmItem :=
  let bytes := stringBytes word
  [ .instr (.movReg .rsi strReg) ] ++
  bytes.flatMap (fun b =>
    [ .instr (.movLoad8 .rax .rsi)
    , .instr (.cmpImm8 .rax b.toNat.toInt8)
    , .jnz onMismatch
    , .instr (.incReg .rsi)
    ]) ++
  [ .instr (.movLoad8 .rax .rsi)
  , .instr (.testReg .rax .rax)
  , .jnz onMismatch
  ]

private def emitSetSigHandler (sigNum handler : UInt32) (saPtr : Reg) : List AsmItem :=
  [ .instr (.movImm32 .rax handler)
  , .instr (.movStore64 saPtr .rax)
  , .instr (.movImm32 .rax 13)
  , .instr (.movImm32 .rdi sigNum)
  , .instr (.movReg .rsi saPtr)
  , .instr (.xorReg .rdx .rdx)
  , .instr (.movImm32 .r10 8)
  , .instr .syscall
  ]

private def emitSaveTtyPgrp (savedOff : Int8) (pfx : String) : List AsmItem :=
  [ .instr (.movImm32 .rax 16)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.movImm32 .rsi 0x540F)
  , .instr (.movReg .rdx .rbp)
  , .instr (.addImm8 .rdx savedOff)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jz s!"{pfx}_pg_ok"
  , .instr (.movImm32 .rax 111)
  , .instr .syscall
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi savedOff)
  , .instr (.movStore64 .rdi .rax)
  , .label s!"{pfx}_pg_ok"
  ]

private def emitRestoreTtyPgrp (savedOff : Int8) : List AsmItem :=
  [ .instr (.movImm32 .rax 16)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.movImm32 .rsi 0x5410)
  , .instr (.movReg .rdx .rbp)
  , .instr (.addImm8 .rdx savedOff)
  , .instr .syscall
  ]

private def emitWriteStopStatus (bufOff : UInt32) (pfx : String) : List AsmItem :=
  [ .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movLoad64Disp8 .rsi .r15 24)
  , .instr (.movImm32 .rdx 0x241)
  , .instr (.movImm32 .r10 384)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz s!"{pfx}_ws_done"
  , .instr (.movReg .r13 .rax)
  , .instr (.movImm32 .r14 bufOff)
  , .instr (.addReg .r14 .rbp)
  , .instr (.movReg .r9 .r14)
  , .instr (.movImm32 .rax 83)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movImm32 .rax 32)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .r14)
  , .instr (.movReg .rax .r12)
  ] ++
  emitFormatU64 s!"{pfx}_wsf" ++
  [ .instr (.movReg .r8 .r14)
  , .instr (.subReg .r8 .r9)
  , .label s!"{pfx}_wsw"
  , .instr (.testReg .r8 .r8)
  , .jz s!"{pfx}_wsc"
  , .instr (.movImm32 .rax 1)
  , .instr (.movReg .rdi .r13)
  , .instr (.movReg .rsi .r9)
  , .instr (.movReg .rdx .r8)
  , .instr .syscall
  , .instr (.cmpImm8 .rax (-4))
  , .jz s!"{pfx}_wsw"
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz s!"{pfx}_wsc"
  , .instr (.testReg .rax .rax)
  , .jz s!"{pfx}_wsc"
  , .instr (.addReg .r9 .rax)
  , .instr (.subReg .r8 .rax)
  , .jmp s!"{pfx}_wsw"
  , .label s!"{pfx}_wsc"
  , .instr (.movImm32 .rax 3)
  , .instr (.movReg .rdi .r13)
  , .instr .syscall
  , .label s!"{pfx}_ws_done"
  ]

private def fgJobAsm : List AsmItem :=
  [ .label "chk_fg_modes"
  , .instr (.movLoad64Disp8 .rax .r15 0)
  , .instr (.cmpImm8 .rax 4)
  , .jae "chk_fg_arg"
  , .jmp "fallback"
  , .label "chk_fg_arg"
  , .instr (.movLoad64Disp8 .r12 .r15 16)
  ] ++
  emitMatchCStr .r12 "--fg-run" "chk_fg_cont" ++
  [ .jmp "fg_run_mode"
  , .label "chk_fg_cont"
  , .instr (.movLoad64Disp8 .rax .r15 0)
  , .instr (.cmpImm8 .rax 4)
  , .jnz "fallback"
  ] ++
  emitMatchCStr .r12 "--fg-cont" "fallback" ++
  [ .jmp "fg_cont_mode"

  , .label "fg_run_mode"
  , .instr (.movImm32 .rax 128)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .rbp .rsp)
  , .instr (.xorReg .rax .rax)
  , .instr (.movStore64 .rbp .rax)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  ] ++
  emitSetSigHandler 22 1 .rbp ++
  emitSetSigHandler 21 1 .rbp ++
  emitSetSigHandler 20 1 .rbp ++
  emitSaveTtyPgrp 32 "fgr" ++
  [ .instr (.movImm32 .rax 57)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "fg_exit_126"
  , .instr (.testReg .rax .rax)
  , .jz "fg_run_child"
  , .instr (.movReg .r12 .rax)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 40)
  , .instr (.movStore64 .rdi .r12)
  , .instr (.movImm32 .rax 109)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .r12)
  , .instr .syscall
  , .instr (.movImm32 .rax 16)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.movImm32 .rsi 0x5410)
  , .instr (.movReg .rdx .rbp)
  , .instr (.addImm8 .rdx 40)
  , .instr .syscall
  , .label "fg_run_wait"
  , .instr (.movImm32 .rax 61)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .rbp)
  , .instr (.addImm8 .rsi 48)
  , .instr (.movImm32 .rdx 2)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  , .instr (.cmpImm8 .rax (-4))
  , .jz "fg_run_wait"
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "fg_run_wait_err"
  ] ++
  emitRestoreTtyPgrp 32 ++
  [ .instr (.movLoad32Disp8 .rax .rbp 48)
  , .instr (.movReg .rcx .rax)
  , .instr (.movImm32 .rbx 0xFF)
  , .instr (.andReg .rcx .rbx)
  , .instr (.cmpImm8 .rcx 0x7F)
  , .jz "fg_run_stopped"
  , .instr (.movReg .rcx .rax)
  , .instr (.andImm8 .rcx 0x7F)
  , .instr (.testReg .rcx .rcx)
  , .jz "fg_run_exited"
  , .instr (.movImm32 .rdi 128)
  , .instr (.addReg .rdi .rcx)
  , .instr (.movImm32 .rax 231)
  , .instr .syscall
  , .label "fg_run_exited"
  , .instr (.shrImm8 .rax 8)
  , .instr (.movImm32 .rcx 0xFF)
  , .instr (.andReg .rax .rcx)
  , .instr (.movReg .rdi .rax)
  , .instr (.movImm32 .rax 231)
  , .instr .syscall
  , .label "fg_run_wait_err"
  ] ++
  emitRestoreTtyPgrp 32 ++
  (emitExitGroup 1).map .instr ++
  [ .label "fg_run_stopped" ] ++
  emitWriteStopStatus 64 "fgr" ++
  (emitExitGroup 148).map .instr ++
  [ .label "fg_run_child"
  , .instr (.movImm32 .rax 109)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.xorReg .rsi .rsi)
  , .instr .syscall
  ] ++
  emitSetSigHandler 22 0 .rbp ++
  emitSetSigHandler 21 0 .rbp ++
  emitSetSigHandler 20 0 .rbp ++
  emitSetSigHandler 2 0 .rbp ++
  [ .instr (.movLoad64Disp8 .rdi .r15 32)
  , .instr (.movReg .rsi .r15)
  , .instr (.addImm8 .rsi 32)
  , .instr (.movLoad64Disp8 .rdx .r15 0)
  , .instr (.shlImm8 .rdx 3)
  , .instr (.addReg .rdx .r15)
  , .instr (.addImm8 .rdx 16)
  , .instr (.movImm32 .rax 59)
  , .instr .syscall
  ] ++
  (emitExitGroup 127).map .instr ++

  [ .label "fg_exit_126" ] ++
  (emitExitGroup 126).map .instr ++
  [ .label "fg_exit_2" ] ++
  (emitExitGroup 2).map .instr ++

  [ .label "fg_cont_mode"
  , .instr (.movLoad64Disp8 .rsi .r15 32)
  , .instr (.xorReg .r12 .r12)
  , .instr (.xorReg .rcx .rcx)
  , .label "fgc_parse_pid"
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.testReg .rax .rax)
  , .jz "fgc_parse_done"
  , .instr (.cmpImm8 .rax 48)
  , .jb "fg_exit_2"
  , .instr (.cmpImm8 .rax 58)
  , .jb "fgc_dig_ok"
  , .jmp "fg_exit_2"
  , .label "fgc_dig_ok"
  , .instr (.cmpImm8 .rcx 10)
  , .jb "fgc_len_ok"
  , .jmp "fg_exit_2"
  , .label "fgc_len_ok"
  , .instr (.subImm8 .rax 48)
  , .instr (.movReg .rbx .r12)
  , .instr (.shlImm8 .r12 3)
  , .instr (.shlImm8 .rbx 1)
  , .instr (.addReg .r12 .rbx)
  , .instr (.addReg .r12 .rax)
  , .instr (.incReg .rcx)
  , .instr (.incReg .rsi)
  , .jmp "fgc_parse_pid"
  , .label "fgc_parse_done"
  , .instr (.testReg .r12 .r12)
  , .jz "fg_exit_2"
  , .instr (.movImm32 .rax 768)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .rbp .rsp)
  , .instr (.xorReg .rax .rax)
  , .instr (.movStore64 .rbp .rax)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 40)
  , .instr (.movStore64 .rdi .r12)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 56)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movImm32 .rbx 20000000)
  , .instr (.movStore64 .rdi .rbx)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.addImm8 .rdi 8)
  , .instr (.movStore64 .rdi .rax)
  ] ++
  emitSetSigHandler 22 1 .rbp ++
  emitSetSigHandler 21 1 .rbp ++
  emitSetSigHandler 20 1 .rbp ++
  emitSaveTtyPgrp 32 "fgc" ++
  [ .instr (.movImm32 .rax 16)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.movImm32 .rsi 0x5410)
  , .instr (.movReg .rdx .rbp)
  , .instr (.addImm8 .rdx 40)
  , .instr .syscall
  , .instr (.movImm32 .rax 62)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.subReg .rdi .r12)
  , .instr (.movImm32 .rsi 18)
  , .instr .syscall
  , .label "fgc_wait"
  , .instr (.movImm32 .rax 61)
  , .instr (.movReg .rdi .r12)
  , .instr (.movReg .rsi .rbp)
  , .instr (.addImm8 .rsi 48)
  , .instr (.movImm32 .rdx 2)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  , .instr (.cmpImm8 .rax (-4))
  , .jz "fgc_wait"
  , .instr (.cmpImm8 .rax (-10))
  , .jz "fgc_poll"
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "fgc_done"
  ] ++
  emitRestoreTtyPgrp 32 ++
  [ .instr (.movLoad32Disp8 .rax .rbp 48)
  , .instr (.movReg .rcx .rax)
  , .instr (.movImm32 .rbx 0xFF)
  , .instr (.andReg .rcx .rbx)
  , .instr (.cmpImm8 .rcx 0x7F)
  , .jz "fgc_stopped_raw"
  , .instr (.movReg .rcx .rax)
  , .instr (.andImm8 .rcx 0x7F)
  , .instr (.testReg .rcx .rcx)
  , .jz "fgc_exited"
  , .instr (.movImm32 .rdi 128)
  , .instr (.addReg .rdi .rcx)
  , .instr (.movImm32 .rax 231)
  , .instr .syscall
  , .label "fgc_exited"
  , .instr (.shrImm8 .rax 8)
  , .instr (.movImm32 .rcx 0xFF)
  , .instr (.andReg .rax .rcx)
  , .instr (.movReg .rdi .rax)
  , .instr (.movImm32 .rax 231)
  , .instr .syscall
  , .label "fgc_poll"
  , .instr (.movImm32 .r14 128)
  , .instr (.addReg .r14 .rbp)
  ] ++
  emitCopyFixed "proc_pfx" 6 .r14 "fgcp" ++
  [ .instr (.movReg .r14 .rdi)
  , .instr (.movReg .rax .r12)
  ] ++
  emitFormatU64NoNl "fgcpid" ++
  emitCopyFixed "proc_stat_sfx" 6 .r14 "fgcs" ++
  [ .label "fgc_poll_loop"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movImm32 .rsi 128)
  , .instr (.addReg .rsi .rbp)
  , .instr (.xorReg .rdx .rdx)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "fgc_done"
  , .instr (.movReg .r13 .rax)
  , .instr (.xorReg .rax .rax)
  , .instr (.movReg .rdi .r13)
  , .instr (.movImm32 .rsi 192)
  , .instr (.addReg .rsi .rbp)
  , .instr (.movImm32 .rdx 511)
  , .instr .syscall
  , .instr (.movReg .r14 .rax)
  , .instr (.movImm32 .rax 3)
  , .instr (.movReg .rdi .r13)
  , .instr .syscall
  , .instr (.movReg .rcx .r14)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "fgc_done"
  , .instr (.testReg .r14 .r14)
  , .jz "fgc_done"
  , .instr (.movImm32 .r8 192)
  , .instr (.addReg .r8 .rbp)
  , .instr (.movReg .r9 .r8)
  , .instr (.addReg .r9 .r14)
  , .instr (.movReg .rsi .r9)
  , .label "fgc_scan"
  , .instr (.cmpReg .rsi .r8)
  , .jz "fgc_sleep"
  , .instr (.decReg .rsi)
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.cmpImm8 .rax 41)
  , .jnz "fgc_scan"
  , .instr (.movReg .rdi .rsi)
  , .instr (.addImm8 .rdi 2)
  , .instr (.cmpReg .rdi .r9)
  , .jb "fgc_st_ok"
  , .jmp "fgc_sleep"
  , .label "fgc_st_ok"
  , .instr (.movLoad8 .rax .rdi)
  , .instr (.cmpImm8 .rax 90)
  , .jz "fgc_done"
  , .instr (.cmpImm8 .rax 88)
  , .jz "fgc_done"
  , .instr (.cmpImm8 .rax 84)
  , .jz "fgc_saw_stop"
  , .instr (.cmpImm8 .rax 116)
  , .jz "fgc_saw_stop"
  , .instr (.movImm32 .rax 1)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 72)
  , .instr (.movStore64 .rdi .rax)
  , .jmp "fgc_sleep"
  , .label "fgc_saw_stop"
  , .instr (.movLoad64Disp8 .rax .rbp 72)
  , .instr (.testReg .rax .rax)
  , .jnz "fgc_stopped"
  , .instr (.movLoad64Disp8 .rax .rbp 80)
  , .instr (.incReg .rax)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 80)
  , .instr (.movStore64 .rdi .rax)
  , .instr (.cmpImm8 .rax 5)
  , .jb "fgc_sleep"
  , .jmp "fgc_stopped"
  , .label "fgc_sleep"
  , .instr (.movImm32 .rax 35)
  , .instr (.movReg .rdi .rbp)
  , .instr (.addImm8 .rdi 56)
  , .instr (.xorReg .rsi .rsi)
  , .instr .syscall
  , .jmp "fgc_poll_loop"
  , .label "fgc_done"
  ] ++
  emitRestoreTtyPgrp 32 ++
  (emitExitGroup 0).map .instr ++
  [ .label "fgc_stopped" ] ++
  emitRestoreTtyPgrp 32 ++
  [ .label "fgc_stopped_raw" ] ++
  emitWriteStopStatus 704 "fgc" ++
  (emitExitGroup 148).map .instr

def leashAsm : List AsmItem :=
  headDispatchAsm ++
  catAsm ++
  headAsm ++
  tailAsm ++
  wcAsm ++
  grepAsm ++
  lsAsm ++
  statAsm ++
  fgJobAsm ++
  tailDispatchAsm

def leashAssembled : List Instr × List UInt8 :=
  assembleWithRodataBytes leashAsm leashBlobs

def leashProg : List Instr := leashAssembled.1

def leashRodata : List UInt8 := leashAssembled.2

def leashCode : List UInt8 := encodeProg leashProg

def buildLeashElf : ByteArray :=
  buildElf64 leashCode leashRodata

end LeanOS.X86

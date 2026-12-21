import LeanOS.X86.Verify

open LeanOS.X86

def statStrs : List (String × String) :=
  [ ("s_type", "type=")
  , ("s_mode", "mode=")
  , ("s_uid", "uid=")
  , ("s_gid", "gid=")
  , ("s_size", "size=")
  , ("t_file", "file\n")
  , ("t_dir", "dir\n")
  , ("t_lnk", "symlink\n")
  , ("t_chr", "char\n")
  , ("t_blk", "block\n")
  , ("t_fifo", "fifo\n")
  , ("t_sock", "socket\n")
  , ("t_oth", "other\n")
  ]

def copyToR14 (name : String) (len : UInt32) (lbl : String) : List AsmItem :=
  [ .movStr .rsi name
  , .instr (.movImm32 .rcx len)
  , .label lbl
  , .instr (.movLoad8 .rax .rsi)
  , .instr (.movStore8 .r14 .rax)
  , .instr (.incReg .rsi)
  , .instr (.incReg .r14)
  , .instr (.decReg .rcx)
  , .jnz lbl
  ]

def statAsm : List AsmItem :=
  [ .instr (.movLoad64RspDisp8 .rax 0)
  , .instr (.cmpImm8 .rax 2)
  , .jae "s_argc_ok"
  , .jmp "exit_usage"
  , .label "s_argc_ok"
  , .instr (.movLoad64RspDisp8 .rdi 16)
  , .instr (.movImm32 .rax 512)
  , .instr (.subReg .rsp .rax)
  , .instr (.movReg .r12 .rsp)
  , .instr (.movReg .r13 .rsp)
  , .instr (.movImm32 .rax 144)
  , .instr (.addReg .r13 .rax)
  , .instr (.movReg .r14 .r13)
  , .instr (.movImm32 .rax 6)
  , .instr (.movReg .rsi .r12)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "exit_fail"
  ] ++
  copyToR14 "s_type" 5 "cp_type" ++
  [ .instr (.movLoad32Disp8 .r15 .r12 24) ] ++
  emitStatType "t_" ++
  copyToR14 "s_mode" 5 "cp_mode" ++
  emitOctalMode ++
  copyToR14 "s_uid" 4 "cp_uid" ++
  [ .instr (.movLoad32Disp8 .rax .r12 28) ] ++
  emitFormatU64 "uid" ++
  copyToR14 "s_gid" 4 "cp_gid" ++
  [ .instr (.movLoad32Disp8 .rax .r12 32) ] ++
  emitFormatU64 "gid" ++
  copyToR14 "s_size" 5 "cp_size" ++
  [ .instr (.movLoad64Disp8 .rax .r12 48) ] ++
  emitFormatU64 "size" ++
  [ .instr (.movImm32 .rax 1)
  , .instr (.movImm32 .rdi 1)
  , .instr (.movReg .rsi .r13)
  , .instr (.movReg .rdx .r14)
  , .instr (.subReg .rdx .r13)
  , .instr .syscall
  , .instr (.movImm32 .rax 60)
  , .instr (.xorReg .rdi .rdi)
  , .instr .syscall
  , .label "exit_fail"
  , .instr (.movImm32 .rax 60)
  , .instr (.movImm32 .rdi 1)
  , .instr .syscall
  , .label "exit_usage"
  , .instr (.movImm32 .rax 60)
  , .instr (.movImm32 .rdi 2)
  , .instr .syscall
  ]

def writeRange (loop done : String) : List AsmItem :=
  [ .label loop
  , .instr (.cmpReg .r8 .r9)
  , .jz done
  , .instr (.movImm32 .rax 1)
  , .instr (.movImm32 .rdi 1)
  , .instr (.movReg .rsi .r8)
  , .instr (.movReg .rdx .r9)
  , .instr (.subReg .rdx .r8)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "exit_err"
  , .instr (.addReg .r8 .rax)
  , .jmp loop
  , .label done
  ]

def newlineUnless (endReg : Reg) (skip : String) : List AsmItem :=
  [ .instr (.movReg .rax endReg)
  , .instr (.decReg .rax)
  , .instr (.movLoad8 .rdi .rax)
  , .instr (.cmpImm8 .rdi 10)
  , .jz skip
  , .instr (.movImm32 .rax 10)
  , .instr (.pushReg .rax)
  , .instr (.movImm32 .rax 1)
  , .instr (.movImm32 .rdi 1)
  , .instr (.movReg .rsi .rsp)
  , .instr (.movImm32 .rdx 1)
  , .instr .syscall
  , .instr (.popReg .rax)
  ]

def grepAsm : List AsmItem :=
  [ .instr (.movLoad64RspDisp8 .rax 0)
  , .instr (.cmpImm8 .rax 3)
  , .jae "g_argc_ok"
  , .jmp "exit_err"
  , .label "g_argc_ok"
  , .instr (.movLoad64RspDisp8 .r12 16)
  , .instr (.movLoad64RspDisp8 .r15 24)
  , .instr (.xorReg .r13 .r13)
  , .label "pat_len_loop"
  , .instr (.movReg .rdi .r12)
  , .instr (.addReg .rdi .r13)
  , .instr (.movLoad8 .rax .rdi)
  , .instr (.testReg .rax .rax)
  , .jz "pat_len_done"
  , .instr (.incReg .r13)
  , .jmp "pat_len_loop"
  , .label "pat_len_done"
  , .instr (.movImm32 .rax 257)
  , .instr (.movImm64 .rdi 0xFFFFFFFFFFFFFF9C)
  , .instr (.movReg .rsi .r15)
  , .instr (.xorReg .rdx .rdx)
  , .instr (.xorReg .r10 .r10)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "exit_err"
  , .instr (.movReg .r8 .rax)
  , .instr (.movImm32 .rax 256)
  , .instr (.subReg .rsp .rax)
  , .instr (.movImm32 .rax 5)
  , .instr (.movReg .rdi .r8)
  , .instr (.movReg .rsi .rsp)
  , .instr .syscall
  , .instr (.testReg .rax .rax)
  , .jnz "exit_err"
  , .instr (.movLoad64Disp8 .r15 .rsp 48)
  , .instr (.testReg .r15 .r15)
  , .jz "exit_nomatch"
  , .instr (.movImm32 .rax 9)
  , .instr (.xorReg .rdi .rdi)
  , .instr (.movReg .rsi .r15)
  , .instr (.movImm32 .rdx 1)
  , .instr (.movImm32 .r10 2)
  , .instr (.xorReg .r9 .r9)
  , .instr .syscall
  , .instr (.movReg .rcx .rax)
  , .instr (.shrImm8 .rcx 63)
  , .instr (.testReg .rcx .rcx)
  , .jnz "exit_err"
  , .instr (.movReg .r14 .rax)
  , .instr (.addReg .r15 .r14)
  , .instr (.testReg .r13 .r13)
  , .jz "emit_all"
  , .instr (.movReg .rax .r15)
  , .instr (.subReg .rax .r14)
  , .instr (.cmpReg .rax .r13)
  , .jae "g_len_ok"
  , .jmp "exit_nomatch"
  , .label "g_len_ok"
  , .instr (.movLoad8 .r10 .r12)
  , .instr (.movqToXmm .xmm0 .r10)
  , .instr (.punpcklbw .xmm0 .xmm0)
  , .instr (.punpcklwd .xmm0 .xmm0)
  , .instr (.pshufd .xmm0 .xmm0 0)
  , .instr (.movReg .rbx .r14)
  , .instr (.xorReg .rbp .rbp)
  , .label "scan_loop"
  , .instr (.movReg .rax .r15)
  , .instr (.subReg .rax .rbx)
  , .instr (.cmpReg .rax .r13)
  , .jae "g_sd_ok_1"
  , .jmp "scan_done"
  , .label "g_sd_ok_1"
  , .instr (.cmpImm8 .rax 16)
  , .jae "g_sl_ok_1"
  , .jmp "scalar_loop"
  , .label "g_sl_ok_1"
  , .instr (.movReg .r11 .r15)
  , .instr (.subImm8 .r11 15)
  , .label "simd_loop"
  , .instr (.cmpReg .rbx .r11)
  , .jb "g_sl_ok_2"
  , .jmp "scalar_loop"
  , .label "g_sl_ok_2"
  , .instr (.movdquLoad .xmm1 .rbx)
  , .instr (.pcmpeqb .xmm1 .xmm0)
  , .instr (.pmovmskb .rcx .xmm1)
  , .instr (.testReg .rcx .rcx)
  , .jnz "simd_hit"
  , .instr (.addImm8 .rbx 16)
  , .jmp "simd_loop"
  , .label "simd_hit"
  , .instr (.bsfReg .rdx .rcx)
  , .instr (.movReg .rsi .rbx)
  , .instr (.addReg .rsi .rdx)
  , .instr (.movReg .rdi .r15)
  , .instr (.subReg .rdi .rsi)
  , .instr (.cmpReg .rdi .r13)
  , .jae "g_sd_ok_2"
  , .jmp "scan_done"
  , .label "g_sd_ok_2"
  , .instr (.movImm32 .rdi 1)
  , .label "simd_cmp_loop"
  , .instr (.cmpReg .rdi .r13)
  , .jb "g_em_ok_1"
  , .jmp "emit_match"
  , .label "g_em_ok_1"
  , .instr (.movReg .rax .r12)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r8 .rax)
  , .instr (.movReg .rax .rsi)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r9 .rax)
  , .instr (.cmpReg .r8 .r9)
  , .jnz "simd_next_bit"
  , .instr (.incReg .rdi)
  , .jmp "simd_cmp_loop"
  , .label "simd_next_bit"
  , .instr (.movReg .rax .rcx)
  , .instr (.decReg .rax)
  , .instr (.andReg .rcx .rax)
  , .jnz "simd_hit"
  , .instr (.addImm8 .rbx 16)
  , .jmp "simd_loop"
  , .label "scalar_loop"
  , .instr (.movReg .rax .r15)
  , .instr (.subReg .rax .rbx)
  , .instr (.cmpReg .rax .r13)
  , .jae "g_sd_ok_3"
  , .jmp "scan_done"
  , .label "g_sd_ok_3"
  , .instr (.movLoad8 .rax .rbx)
  , .instr (.cmpReg .rax .r10)
  , .jnz "scalar_adv"
  , .instr (.movReg .rsi .rbx)
  , .instr (.movImm32 .rdi 1)
  , .label "scalar_cmp_loop"
  , .instr (.cmpReg .rdi .r13)
  , .jb "g_em_ok_2"
  , .jmp "emit_match"
  , .label "g_em_ok_2"
  , .instr (.movReg .rax .r12)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r8 .rax)
  , .instr (.movReg .rax .rsi)
  , .instr (.addReg .rax .rdi)
  , .instr (.movLoad8 .r9 .rax)
  , .instr (.cmpReg .r8 .r9)
  , .jnz "scalar_adv"
  , .instr (.incReg .rdi)
  , .jmp "scalar_cmp_loop"
  , .label "scalar_adv"
  , .instr (.incReg .rbx)
  , .jmp "scalar_loop"
  , .label "emit_match"
  , .instr (.movImm32 .rbp 1)
  , .instr (.movReg .r8 .rsi)
  , .label "ls_loop"
  , .instr (.cmpReg .r8 .r14)
  , .jz "ls_done"
  , .instr (.movReg .rax .r8)
  , .instr (.decReg .rax)
  , .instr (.movLoad8 .rdi .rax)
  , .instr (.cmpImm8 .rdi 10)
  , .jz "ls_done"
  , .instr (.movReg .r8 .rax)
  , .jmp "ls_loop"
  , .label "ls_done"
  , .instr (.movReg .r9 .rsi)
  , .label "le_loop"
  , .instr (.cmpReg .r9 .r15)
  , .jz "le_done"
  , .instr (.movLoad8 .rdi .r9)
  , .instr (.cmpImm8 .rdi 10)
  , .jz "le_inc"
  , .instr (.incReg .r9)
  , .jmp "le_loop"
  , .label "le_inc"
  , .instr (.incReg .r9)
  , .label "le_done"
  ] ++
  writeRange "write_line" "write_done" ++
  newlineUnless .r9 "write_nl_done" ++
  [ .label "write_nl_done"
  , .instr (.movReg .rbx .r9)
  , .jmp "scan_loop"
  , .label "emit_all"
  , .instr (.movReg .r8 .r14)
  , .instr (.movReg .r9 .r15)
  ] ++
  writeRange "emit_all_loop" "emit_all_done" ++
  newlineUnless .r15 "exit_match" ++
  [ .jmp "exit_match"
  , .label "scan_done"
  , .instr (.testReg .rbp .rbp)
  , .jz "exit_nomatch"
  , .label "exit_match"
  , .instr (.movImm32 .rax 60)
  , .instr (.xorReg .rdi .rdi)
  , .instr .syscall
  , .label "exit_nomatch"
  , .instr (.movImm32 .rax 60)
  , .instr (.movImm32 .rdi 1)
  , .instr .syscall
  , .label "exit_err"
  , .instr (.movImm32 .rax 60)
  , .instr (.movImm32 .rdi 2)
  , .instr .syscall
  ]

def helloElf : ByteArray :=
  let rodata := stringBytes "LEANOS_X86_ELF_VERIFIED: 0_C 0_GCC 0_LIBC\n"
  let codeLen := (encodeProg (emitWriteAndExit 0 rodata.length.toUInt32 0)).length
  buildElf64 (encodeProg (emitWriteAndExit (rodataVaddr codeLen) rodata.length.toUInt32 0)) rodata

def arithElf : ByteArray :=
  let rodata := stringBytes "LEANOS_X86_ARITH_OK\n"
  let prog := emitArithWriteAndExit 0x123456789ABCDEF0 0x0FEDCBA987654321 0x2222222222222211
  let codeLen := (encodeProg (prog 0 rodata.length.toUInt32)).length
  buildElf64 (encodeProg (prog (rodataVaddr codeLen) rodata.length.toUInt32)) rodata

def asmElf (items : List AsmItem) (strs : List (String × String)) : ByteArray :=
  let (prog, rodata) := assembleWithRodata items strs
  buildElf64 (encodeProg prog) rodata

def x86Elfs : List (String × ByteArray) :=
  [ ("lean-x86-hello", helloElf), ("lean-x86-arith", arithElf),
    ("lean-x86-stat", asmElf statAsm statStrs), ("lean-x86-grep", asmElf grepAsm []) ]

def main (args : List String) : IO Unit := do
  let outDir := args.head?.getD "out"
  IO.FS.createDirAll outDir
  for (name, elf) in x86Elfs do
    let path := s!"{outDir}/{name}"
    IO.FS.writeBinFile path elf
    IO.println s!"emitted {path} ({elf.size} bytes)"

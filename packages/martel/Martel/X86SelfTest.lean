import Martel.X86
import Martel.Elf

namespace Martel.X86SelfTest

open Martel.X86

def goldens : List (String × AsmM Unit × List UInt8) :=
  [ ("mov rax, r9", movRR R.rax R.r9, [0x4c, 0x89, 0xc8])
  , ("mov r9, rax", movRR R.r9 R.rax, [0x49, 0x89, 0xc1])
  , ("mov ecx, r10d", movRR32 R.rcx R.r10, [0x44, 0x89, 0xd1])
  , ("push -5; pop r12", movImm64 R.r12 (-5), [0x6a, 0xfb, 0x41, 0x5c])
  , ("push 60; pop rax", movImm64 R.rax 60, [0x6a, 0x3c, 0x58])
  , ("mov eax, 0x80000000", movImm64 R.rax 0x80000000, [0xb8, 0x00, 0x00, 0x00, 0x80])
  , ("mov r11d, 0xffffffff", movImm64 R.r11 0xffffffff, [0x41, 0xbb, 0xff, 0xff, 0xff, 0xff])
  , ("mov r9, -200", movImm64 R.r9 (-200), [0x49, 0xc7, 0xc1, 0x38, 0xff, 0xff, 0xff])
  , ("mov rsp, -5", movImm64 R.rsp (-5), [0x48, 0xc7, 0xc4, 0xfb, 0xff, 0xff, 0xff])
  , ("movabs rdx, 0x1122334455667788", movImm64 R.rdx 0x1122334455667788, [0x48, 0xba, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11])
  , ("movabs r14, -0x8000000000000000", movImm64 R.r14 (-0x8000000000000000), [0x49, 0xbe, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80])
  , ("xor eax, eax", movImm64 R.rax 0, [0x31, 0xc0])
  , ("xor r10d, r10d", movImm64 R.r10 0, [0x45, 0x31, 0xd2])
  , ("mov rax, [rsp+8]", movRM64 R.rax (Mem.at R.rsp 8), [0x48, 0x8b, 0x44, 0x24, 0x08])
  , ("mov rax, [rbp-300]", movRM64 R.rax (Mem.at R.rbp (-300)), [0x48, 0x8b, 0x85, 0xd4, 0xfe, 0xff, 0xff])
  , ("mov rcx, [rbp+0]", movRM64 R.rcx (Mem.at R.rbp), [0x48, 0x8b, 0x4d, 0x00])
  , ("mov r9, [r13+0]", movRM64 R.r9 (Mem.at R.r13), [0x4d, 0x8b, 0x4d, 0x00])
  , ("mov rcx, [r12]", movRM64 R.rcx (Mem.at R.r12), [0x49, 0x8b, 0x0c, 0x24])
  , ("mov rdx, [rax]", movRM64 R.rdx (Mem.at R.rax), [0x48, 0x8b, 0x10])
  , ("mov [rsp+400], rcx", movMR64 (Mem.at R.rsp 400) R.rcx, [0x48, 0x89, 0x8c, 0x24, 0x90, 0x01, 0x00, 0x00])
  , ("mov [r12+r10*4-16], r11", movMR64 (Mem.idx R.r12 R.r10 .s4 (-16)) R.r11, [0x4f, 0x89, 0x5c, 0x94, 0xf0])
  , ("mov [rsp+rcx*8+16], rdx", movMR64 (Mem.idx R.rsp R.rcx .s8 16) R.rdx, [0x48, 0x89, 0x54, 0xcc, 0x10])
  , ("mov rax, [r13+r9*2]", movRM64 R.rax (Mem.idx R.r13 R.r9 .s2), [0x4b, 0x8b, 0x44, 0x4d, 0x00])
  , ("lea rax, [rcx*8+100]", leaNoBase R.rax R.rcx .s8 100, [0x48, 0x8d, 0x04, 0xcd, 0x64, 0x00, 0x00, 0x00])
  , ("lea rax, [rdi+rdi*2+1]", leaM R.rax (Mem.idx R.rdi R.rdi .s2 1), [0x48, 0x8d, 0x44, 0x7f, 0x01])
  , ("lea rsp, [rbp-40]", leaM R.rsp (Mem.at R.rbp (-40)), [0x48, 0x8d, 0x65, 0xd8])
  , ("add rax, r9", addRR R.rax R.r9, [0x4c, 0x01, 0xc8])
  , ("sub r8, rsi", subRR R.r8 R.rsi, [0x49, 0x29, 0xf0])
  , ("and rdx, r9", andRR R.rdx R.r9, [0x4c, 0x21, 0xca])
  , ("or rdx, rcx", orRR R.rdx R.rcx, [0x48, 0x09, 0xca])
  , ("xor r15, rax", xorRR R.r15 R.rax, [0x49, 0x31, 0xc7])
  , ("cmp r14, r8", cmpRR R.r14 R.r8, [0x4d, 0x39, 0xc6])
  , ("test rax, rax", testRR R.rax R.rax, [0x48, 0x85, 0xc0])
  , ("add rax, 5", aluRI 0 R.rax 5, [0x48, 0x83, 0xc0, 0x05])
  , ("cmp r9, 1000", aluRI 7 R.r9 1000, [0x49, 0x81, 0xf9, 0xe8, 0x03, 0x00, 0x00])
  , ("or rax, 15", orRI R.rax 15, [0x48, 0x83, 0xc8, 0x0f])
  , ("xor r10, -129", xorRI R.r10 (-129), [0x49, 0x81, 0xf2, 0x7f, 0xff, 0xff, 0xff])
  , ("and eax, 1000", andRI R.rax 1000, [0x25, 0xe8, 0x03, 0x00, 0x00])
  , ("and r9d, 15", andRI R.r9 15, [0x41, 0x83, 0xe1, 0x0f])
  , ("and ecx, 255", andRI R.rcx 255, [0x81, 0xe1, 0xff, 0x00, 0x00, 0x00])
  , ("and rcx, -64", andRI R.rcx (-64), [0x48, 0x83, 0xe1, 0xc0])
  , ("inc rcx", addRI R.rcx 1, [0x48, 0xff, 0xc1])
  , ("dec rcx", addRI R.rcx (-1), [0x48, 0xff, 0xc9])
  , ("dec r11", subRI R.r11 1, [0x49, 0xff, 0xcb])
  , ("sub rsp, 520", subRI R.rsp 520, [0x48, 0x81, 0xec, 0x08, 0x02, 0x00, 0x00])
  , ("add rsp, 8", addRI R.rsp 8, [0x48, 0x83, 0xc4, 0x08])
  , ("add qword ptr [rsp+8], 5", addMI (Mem.at R.rsp 8) 5, [0x48, 0x83, 0x44, 0x24, 0x08, 0x05])
  , ("add qword ptr [r13+0], 1000", addMI (Mem.at R.r13) 1000, [0x49, 0x81, 0x45, 0x00, 0xe8, 0x03, 0x00, 0x00])
  , ("test r9, r9", cmpRI R.r9 0, [0x4d, 0x85, 0xc9])
  , ("cmp rax, -1", cmpRI R.rax (-1), [0x48, 0x83, 0xf8, 0xff])
  , ("test al, 4", testRI R.rax 4, [0xa8, 0x04])
  , ("test sil, 1", testRI R.rsi 1, [0x40, 0xf6, 0xc6, 0x01])
  , ("test r9b, 1", testRI R.r9 1, [0x41, 0xf6, 0xc1, 0x01])
  , ("test ecx, 0x100", testRI R.rcx 0x100, [0xf7, 0xc1, 0x00, 0x01, 0x00, 0x00])
  , ("test eax, 0x100", testRI R.rax 0x100, [0xa9, 0x00, 0x01, 0x00, 0x00])
  , ("test r9, -8", testRI R.r9 (-8), [0x49, 0xf7, 0xc1, 0xf8, 0xff, 0xff, 0xff])
  , ("shl rax, 1", shlRI R.rax 1, [0x48, 0xd1, 0xe0])
  , ("sar r9, 3", sarRI R.r9 3, [0x49, 0xc1, 0xf9, 0x03])
  , ("shr rax, 2", shrRI R.rax 2, [0x48, 0xc1, 0xe8, 0x02])
  , ("shr rax, cl", shiftCL 5 R.rax, [0x48, 0xd3, 0xe8])
  , ("shl r10, cl", shiftCL 4 R.r10, [0x49, 0xd3, 0xe2])
  , ("setl sil; movzx esi, sil", setcc CC.l R.rsi, [0x40, 0x0f, 0x9c, 0xc6, 0x40, 0x0f, 0xb6, 0xf6])
  , ("sete r9b; movzx r9d, r9b", setcc CC.e R.r9, [0x41, 0x0f, 0x94, 0xc1, 0x45, 0x0f, 0xb6, 0xc9])
  , ("setb al; movzx eax, al", setcc CC.b R.rax, [0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0])
  , ("cmovl rsi, rdi", cmovRR CC.l R.rsi R.rdi, [0x48, 0x0f, 0x4c, 0xf7])
  , ("cmovg r8, r15", cmovRR CC.g R.r8 R.r15, [0x4d, 0x0f, 0x4f, 0xc7])
  , ("imul rax, rax, 3", imulRRI R.rax R.rax 3, [0x48, 0x6b, 0xc0, 0x03])
  , ("imul r9, rcx, 1000", imulRRI R.r9 R.rcx 1000, [0x4c, 0x69, 0xc9, 0xe8, 0x03, 0x00, 0x00])
  , ("imul rdx, rcx", imulRR R.rdx R.rcx, [0x48, 0x0f, 0xaf, 0xd1])
  , ("cqo", cqo, [0x48, 0x99])
  , ("idiv rcx", idivR R.rcx, [0x48, 0xf7, 0xf9])
  , ("div r11", divR R.r11, [0x49, 0xf7, 0xf3])
  , ("idiv qword ptr [rsp]", idivM (Mem.at R.rsp), [0x48, 0xf7, 0x3c, 0x24])
  , ("div qword ptr [rsp]", divM (Mem.at R.rsp), [0x48, 0xf7, 0x34, 0x24])
  , ("xor edx, edx", zeroEdx, [0x31, 0xd2])
  , ("neg rax", negR R.rax, [0x48, 0xf7, 0xd8])
  , ("not r12", notR R.r12, [0x49, 0xf7, 0xd4])
  , ("not ecx", not32 R.rcx, [0xf7, 0xd1])
  , ("ror r9d, 7", ror32RI R.r9 7, [0x41, 0xc1, 0xc9, 0x07])
  , ("bswap r9d", bswap32 R.r9, [0x41, 0x0f, 0xc9])
  , ("bswap eax", bswap32 R.rax, [0x0f, 0xc8])
  , ("tzcnt rcx, rax", tzcnt R.rcx R.rax, [0xf3, 0x48, 0x0f, 0xbc, 0xc8])
  , ("popcnt r12, r12", popcnt R.r12 R.r12, [0xf3, 0x4d, 0x0f, 0xb8, 0xe4])
  , ("popcnt rax, rax", popcnt R.rax R.rax, [0xf3, 0x48, 0x0f, 0xb8, 0xc0])
  , ("blsr rdx, rax", blsrRR R.rdx R.rax, [0xc4, 0xe2, 0xe8, 0xf3, 0xc8])
  , ("blsr r9, r10", blsrRR R.r9 R.r10, [0xc4, 0xc2, 0xb0, 0xf3, 0xca])
  , ("btr rax, 63", btrRI R.rax 63, [0x48, 0x0f, 0xba, 0xf0, 0x3f])
  , ("movzx ecx, sil", movzxRR 0xb6 R.rcx R.rsi, [0x40, 0x0f, 0xb6, 0xce])
  , ("movzx r9d, ax", movzxRR 0xb7 R.r9 R.rax, [0x44, 0x0f, 0xb7, 0xc8])
  , ("movzx eax, cl", movzxRR 0xb6 R.rax R.rcx, [0x0f, 0xb6, 0xc1])
  , ("movsx rax, cl", movsxRR 0xbe R.rax R.rcx, [0x48, 0x0f, 0xbe, 0xc1])
  , ("movsxd r9, eax", movsxdRR R.r9 R.rax, [0x4c, 0x63, 0xc8])
  , ("movzx ecx, byte ptr [rsp+64]", loadU8 R.rcx (Mem.at R.rsp 64), [0x0f, 0xb6, 0x4c, 0x24, 0x40])
  , ("movzx eax, byte ptr [rdi+rcx]", loadU8 R.rax (Mem.idx R.rdi R.rcx), [0x0f, 0xb6, 0x04, 0x0f])
  , ("movzx r8d, word ptr [r9+2]", loadU16 R.r8 (Mem.at R.r9 2), [0x45, 0x0f, 0xb7, 0x41, 0x02])
  , ("mov eax, [rsp+84]", loadU32 R.rax (Mem.at R.rsp 84), [0x8b, 0x44, 0x24, 0x54])
  , ("movsx rax, byte ptr [rsp+65]", loadI8 R.rax (Mem.at R.rsp 65), [0x48, 0x0f, 0xbe, 0x44, 0x24, 0x41])
  , ("movsx rcx, word ptr [rsp+66]", loadI16 R.rcx (Mem.at R.rsp 66), [0x48, 0x0f, 0xbf, 0x4c, 0x24, 0x42])
  , ("movsxd rcx, dword ptr [rsp+72]", loadI32 R.rcx (Mem.at R.rsp 72), [0x48, 0x63, 0x4c, 0x24, 0x48])
  , ("mov [rsp+65], sil", movMR8 (Mem.at R.rsp 65) R.rsi, [0x40, 0x88, 0x74, 0x24, 0x41])
  , ("mov [rsp+r10+90], r9b", movMR8 (Mem.idx R.rsp R.r10 .s1 90) R.r9, [0x46, 0x88, 0x4c, 0x14, 0x5a])
  , ("mov [rsi], dl", movMR8 (Mem.at R.rsi) R.rdx, [0x88, 0x16])
  , ("mov [rdi+rcx], al", movMR8 (Mem.idx R.rdi R.rcx) R.rax, [0x88, 0x04, 0x0f])
  , ("mov [r8], al", movMR8 (Mem.at R.r8) R.rax, [0x41, 0x88, 0x00])
  , ("or [rsp+80], al", orMR8 (Mem.at R.rsp 80) R.rax, [0x08, 0x44, 0x24, 0x50])
  , ("mov [rsp+66], ax", storeU16 (Mem.at R.rsp 66) R.rax, [0x66, 0x89, 0x44, 0x24, 0x42])
  , ("mov [rsp+72], r9d", storeU32 (Mem.at R.rsp 72) R.r9, [0x44, 0x89, 0x4c, 0x24, 0x48])
  , ("mov byte ptr [rsp+80], 0x7f", storeImm8 (Mem.at R.rsp 80) 0x7f, [0xc6, 0x44, 0x24, 0x50, 0x7f])
  , ("mov word ptr [rsp+82], 0x1234", storeImm16 (Mem.at R.rsp 82) 0x1234, [0x66, 0xc7, 0x44, 0x24, 0x52, 0x34, 0x12])
  , ("mov dword ptr [rsp+84], -1", storeImm32 (Mem.at R.rsp 84) (-1), [0xc7, 0x44, 0x24, 0x54, 0xff, 0xff, 0xff, 0xff])
  , ("mov qword ptr [rsp+88], -2", storeImm64 (Mem.at R.rsp 88) (-2), [0x48, 0xc7, 0x44, 0x24, 0x58, 0xfe, 0xff, 0xff, 0xff])
  , ("lock xadd [rbx], rax", lockXaddMem R.rax (Mem.at R.rbx), [0xf0, 0x48, 0x0f, 0xc1, 0x03])
  , ("lock xadd [r12+8], r9", lockXaddMem R.r9 (Mem.at R.r12 8), [0xf0, 0x4d, 0x0f, 0xc1, 0x4c, 0x24, 0x08])
  , ("lock cmpxchg [rbx], rcx", lockCmpxchgMem R.rcx (Mem.at R.rbx), [0xf0, 0x48, 0x0f, 0xb1, 0x0b])
  , ("lock cmpxchg [r13+rax*8], r10", lockCmpxchgMem R.r10 (Mem.idx R.r13 R.rax .s8), [0xf0, 0x4d, 0x0f, 0xb1, 0x54, 0xc5, 0x00])
  , ("call r11", callR R.r11, [0x41, 0xff, 0xd3])
  , ("call rax", callR R.rax, [0xff, 0xd0])
  , ("push r12", push R.r12, [0x41, 0x54])
  , ("push rbp", push R.rbp, [0x55])
  , ("pop r15", pop R.r15, [0x41, 0x5f])
  , ("pop rbx", pop R.rbx, [0x5b])
  , ("ret", ret, [0xc3])
  , ("syscall", syscall, [0x0f, 0x05])
  , ("xchg eax, edi", xchgEaxEdi, [0x97])
  , ("vpbroadcastb zmm17, eax", vpbroadcastbZG 17 R.rax, [0x62, 0xe2, 0x7d, 0x48, 0x7a, 0xc8])
  , ("vpbroadcastb zmm0, r9d", vpbroadcastbZG 0 R.r9, [0x62, 0xd2, 0x7d, 0x48, 0x7a, 0xc1])
  , ("vpbroadcastd zmm9, eax", vpbroadcastdZG 9 R.rax, [0x62, 0x72, 0x7d, 0x48, 0x7c, 0xc8])
  , ("vmovdqu64 zmm26, [r10+64]", vmovdqu64Load 26 (Mem.at R.r10 64), [0x62, 0x41, 0xfe, 0x48, 0x6f, 0x52, 0x01])
  , ("vmovdqu64 zmm1, [rdi+rcx]", vmovdqu64Load 1 (Mem.idx R.rdi R.rcx), [0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x0c, 0x0f])
  , ("vmovdqu64 zmm25, [r10]", vmovdqu64Load 25 (Mem.at R.r10), [0x62, 0x41, 0xfe, 0x48, 0x6f, 0x0a])
  , ("vmovdqu64 [rsp+130], zmm0", vmovdqu64Store (Mem.at R.rsp 130) 0, [0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x84, 0x24, 0x82, 0x00, 0x00, 0x00])
  , ("vmovdqu64 [r9+r11*2-128], zmm31", vmovdqu64Store (Mem.idx R.r9 R.r11 .s2 (-128)) 31, [0x62, 0x01, 0xfe, 0x48, 0x7f, 0x7c, 0x59, 0xfe])
  , ("vmovups [rsp+192], zmm3", vmovupsZmmStore (Mem.at R.rsp 192) 3, [0x62, 0xf1, 0x7c, 0x48, 0x11, 0x5c, 0x24, 0x03])
  , ("vmovups zmm20, [rax+4096]", vmovupsZmmLoad 20 (Mem.at R.rax 4096), [0x62, 0xe1, 0x7c, 0x48, 0x10, 0x60, 0x40])
  , ("vmovups zmm3, zmm0", vmovupsZmmRR 3 0, [0x62, 0xf1, 0x7c, 0x48, 0x10, 0xd8])
  , ("vmovups zmm16, zmm9", vmovupsZmmRR 16 9, [0x62, 0xc1, 0x7c, 0x48, 0x10, 0xc1])
  , ("vbroadcastss zmm2, [rsi+8]", vbroadcastssLoad 2 (Mem.at R.rsi 8), [0x62, 0xf2, 0x7d, 0x48, 0x18, 0x56, 0x02])
  , ("vpbroadcastd zmm5, [r8+12]", vpbroadcastdLoad 5 (Mem.at R.r8 12), [0x62, 0xd2, 0x7d, 0x48, 0x58, 0x68, 0x03])
  , ("vpcmpeqb k1, zmm1, zmm0", vpcmpeqbK 1 1 0, [0x62, 0xf1, 0x75, 0x48, 0x74, 0xc8])
  , ("vpcmpeqb k3, zmm26, zmm17", vpcmpeqbK 3 26 17, [0x62, 0xb1, 0x2d, 0x40, 0x74, 0xd9])
  , ("vpcmpeqb k2, zmm9, zmm24", vpcmpeqbK 2 9 24, [0x62, 0x91, 0x35, 0x48, 0x74, 0xd0])
  , ("kmovq rax, k1", kmovqGprK R.rax 1, [0xc4, 0xe1, 0xfb, 0x93, 0xc1])
  , ("kmovq r13, k3", kmovqGprK R.r13 3, [0xc4, 0x61, 0xfb, 0x93, 0xeb])
  , ("kmovq k4, rax", kmovqKGpr 4 R.rax, [0xc4, 0xe1, 0xfb, 0x92, 0xe0])
  , ("kmovq k5, r9", kmovqKGpr 5 R.r9, [0xc4, 0xc1, 0xfb, 0x92, 0xe9])
  , ("vaddps zmm1{k2}, zmm3, zmm4", evexRRK 1 0 0 2 1 3 4 2 0x58, [0x62, 0xf1, 0x64, 0x4a, 0x58, 0xcc])
  , ("vaddps zmm17{k7}, zmm19, zmm28", evexRRK 1 0 0 2 17 19 28 7 0x58, [0x62, 0x81, 0x64, 0x47, 0x58, 0xcc])
  , ("vmulps zmm2{k1}, zmm3, [rax+128]", evexMemK 1 0 0 2 2 3 (Mem.at R.rax 128) 64 1 0x59, [0x62, 0xf1, 0x64, 0x49, 0x59, 0x50, 0x02])
  , ("vfmadd231ps zmm0, zmm1, [rdi]{1to16}", evexMem 2 1 0 2 true 0 1 (Mem.at R.rdi) 4 0xb8, [0x62, 0xf2, 0x75, 0x58, 0xb8, 0x07])
  , ("vsqrtps zmm4, zmm5", evexRR 1 0 0 2 4 0 5 0x51, [0x62, 0xf1, 0x7c, 0x48, 0x51, 0xe5])
  , ("cvtsi2sd xmm0, rax", cvtsi2sd 0 R.rax, [0xf2, 0x48, 0x0f, 0x2a, 0xc0])
  , ("cvtsi2sd xmm10, r9", cvtsi2sd 10 R.r9, [0xf2, 0x4d, 0x0f, 0x2a, 0xd1])
  , ("cvtsi2ss xmm1, rcx", cvtsi2ss 1 R.rcx, [0xf3, 0x48, 0x0f, 0x2a, 0xc9])
  , ("cvttsd2si rax, xmm9", cvttsd2si R.rax 9, [0xf2, 0x49, 0x0f, 0x2c, 0xc1])
  , ("cvttsd2si r12, xmm0", cvttsd2si R.r12 0, [0xf2, 0x4c, 0x0f, 0x2c, 0xe0])
  , ("cvttss2si rax, xmm1", cvttss2si R.rax 1, [0xf3, 0x48, 0x0f, 0x2c, 0xc1])
  , ("cvtss2sd xmm1, xmm2", cvtss2sd 1 2, [0xf3, 0x0f, 0x5a, 0xca])
  , ("cvtsd2ss xmm3, xmm11", cvtsd2ss 3 11, [0xf2, 0x41, 0x0f, 0x5a, 0xdb])
  , ("addsd xmm0, xmm1", addsd 0 1, [0xf2, 0x0f, 0x58, 0xc1])
  , ("subsd xmm0, xmm1", subsd 0 1, [0xf2, 0x0f, 0x5c, 0xc1])
  , ("mulsd xmm9, xmm1", mulsd 9 1, [0xf2, 0x44, 0x0f, 0x59, 0xc9])
  , ("divsd xmm0, xmm12", divsd 0 12, [0xf2, 0x41, 0x0f, 0x5e, 0xc4])
  , ("minsd xmm2, xmm3", minsd 2 3, [0xf2, 0x0f, 0x5d, 0xd3])
  , ("maxsd xmm2, xmm3", maxsd 2 3, [0xf2, 0x0f, 0x5f, 0xd3])
  , ("sqrtsd xmm1, xmm1", sqrtsd 1 1, [0xf2, 0x0f, 0x51, 0xc9])
  , ("addsd xmm2, [rsp+8]", fpBinRM true 0x58 2 (Mem.at R.rsp 8), [0xf2, 0x0f, 0x58, 0x54, 0x24, 0x08])
  , ("mulss xmm2, [r9]", fpBinRM false 0x59 2 (Mem.at R.r9), [0xf3, 0x41, 0x0f, 0x59, 0x11])
  , ("movsd xmm9, [rsp+96]", movsdLoad 9 (Mem.at R.rsp 96), [0xf2, 0x44, 0x0f, 0x10, 0x4c, 0x24, 0x60])
  , ("movsd [rsp+96], xmm0", movsdStore (Mem.at R.rsp 96) 0, [0xf2, 0x0f, 0x11, 0x44, 0x24, 0x60])
  , ("movsd xmm1, [r12+rcx*8]", movsdLoad 1 (Mem.idx R.r12 R.rcx .s8), [0xf2, 0x41, 0x0f, 0x10, 0x0c, 0xcc])
  , ("movss xmm1, [rsp+4]", movssLoad 1 (Mem.at R.rsp 4), [0xf3, 0x0f, 0x10, 0x4c, 0x24, 0x04])
  , ("movss [rax], xmm8", movssStore (Mem.at R.rax) 8, [0xf3, 0x44, 0x0f, 0x11, 0x00])
  , ("movsd xmm1, xmm2", movsdRR 1 2, [0xf2, 0x0f, 0x10, 0xca])
  , ("ucomisd xmm0, xmm1", ucomisd 0 1, [0x66, 0x0f, 0x2e, 0xc1])
  , ("ucomiss xmm8, xmm1", ucomiss 8 1, [0x44, 0x0f, 0x2e, 0xc1])
  , ("movq xmm2, rax", movqXG 2 R.rax, [0x66, 0x48, 0x0f, 0x6e, 0xd0])
  , ("movd xmm3, r9d", movdXG 3 R.r9, [0x66, 0x41, 0x0f, 0x6e, 0xd9])
  , ("xorpd xmm1, xmm1", xorpd 1 1, [0x66, 0x0f, 0x57, 0xc9])
  , ("movups xmm1, xmm2", movupsRR 1 2, [0x0f, 0x10, 0xca])
  , ("movups xmm9, [rsp+16]", movupsLoad 9 R.rsp 16, [0x44, 0x0f, 0x10, 0x4c, 0x24, 0x10])
  , ("movups [rsp+32], xmm3", movupsStore R.rsp 32 3, [0x0f, 0x11, 0x5c, 0x24, 0x20])
  , ("movdqu xmm11, [r9]", sseMem 0xf3 [0x0f, 0x6f] 11 R.r9 0, [0xf3, 0x45, 0x0f, 0x6f, 0x19])
  , ("pshufd xmm1, xmm1, 0xb1", sseRR (some 0x66) [0x0f, 0x70] 1 1 (some 0xb1), [0x66, 0x0f, 0x70, 0xc9, 0xb1])
  , ("palignr xmm7, xmm2, 8", sseRR (some 0x66) [0x0f, 0x3a, 0x0f] 7 2 (some 8), [0x66, 0x0f, 0x3a, 0x0f, 0xfa, 0x08])
  , ("sha256rnds2 xmm2, xmm1", sseRR none [0x0f, 0x38, 0xcb] 2 1 none, [0x0f, 0x38, 0xcb, 0xd1])
  ]

def hexBytes (bs : List UInt8) : String :=
  " ".intercalate (bs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length < 2 then "0" ++ s else s)

def encode (m : AsmM Unit) : Except String (List UInt8) :=
  match m.exec (Asm.new 1 1) with
  | .ok (_, a) => .ok a.code.data.toList
  | .error e => .error e

def checkGoldens : List String :=
  goldens.filterMap fun (name, m, want) =>
    match encode m with
    | .ok got => if got == want then none else some s!"{name}: got [{hexBytes got}] want [{hexBytes want}]"
    | .error e => some s!"{name}: {e}"

def roCount : UInt32 := 0
def roNl : UInt32 := 6
def roOk : UInt32 := 7
def roFail : UInt32 := 21
def roQword : UInt32 := 32
def qwordConst : Nat := 0x0123456789abcdef

def rodata : ByteArray :=
  let s := "count=\nmartel x86 ok\nFAIL\n".toUTF8
  let pad := ByteArray.mk (Array.replicate (roQword.toNat - s.size) 0)
  s ++ pad ++ ByteArray.mk (Martel.Elf.le 8 qwordConst).toArray

def bssCounter : UInt32 := 0
def bssBuf : UInt32 := 64
def bssDigits : UInt32 := 1088
def bssSize : Nat := 1152
def bufLen : Nat := 1024

def fMain : UInt32 := 0
def fWrite : UInt32 := 1
def fTriple : UInt32 := 2

def lFail : Nat := 0
def lRet : Nat := 1
def lFill : Nat := 2
def lVec : Nat := 3
def lVec2 : Nat := 4
def lScalar : Nat := 5
def lSkip : Nat := 6
def lFar : Nat := 7
def lBig : Nat := 8
def lNear : Nat := 9
def lDigit : Nat := 10

def pattern (i : Nat) : Nat := ((i * 37) >>> 2) % 16

def expectedCount (needle : Nat) : Nat :=
  ((List.range bufLen).filter fun i => pattern i == needle).length

def expectedStdout (needle : Nat) : String :=
  s!"count={expectedCount needle}\nmartel x86 ok\n"

def ck (id : Nat) : AsmM Unit := movImm64 R.r15 id

def failNe : AsmM Unit := jccLocal CC.ne lFail
def failEq : AsmM Unit := jccLocal CC.e lFail

def expectRI (r : UInt8) (v : Int) : AsmM Unit := do
  if fitsI32 v then cmpRI r v
  else
    movImm64 R.r11 v
    cmpRR r R.r11
  failNe

def writeFn : AsmM Unit := do
  movImm64 R.rdi 1
  movImm64 R.rax 1
  syscall
  ret

def tripleFn : AsmM Unit := do
  leaM R.rax (Mem.idx R.rdi R.rdi .s2 1)
  ret

def stackChecks : AsmM Unit := do
  ck 1
  movImm64 R.rax 0x1122334455667788
  movMR64 (Mem.at R.rsp 8) R.rax
  movImm64 R.rcx (-5)
  movMR64 (Mem.at R.rsp 400) R.rcx
  movRM64 R.rdx (Mem.at R.rsp 8)
  movRM64 R.rsi (Mem.at R.rsp 400)
  addRR R.rdx R.rsi
  expectRI R.rdx 0x1122334455667783
  ck 2
  movMR64 (Mem.at R.rbp (-48)) R.rdx
  movMR64 (Mem.at R.rbp (-300)) R.rdx
  movRM64 R.rax (Mem.at R.rbp (-48))
  movRM64 R.rcx (Mem.at R.rbp (-300))
  cmpRR R.rax R.rcx
  failNe
  ck 3
  movImm64 R.rcx 2
  movMR64 (Mem.idx R.rsp R.rcx .s8 16) R.rdx
  movRM64 R.rax (Mem.at R.rsp 32)
  cmpRR R.rax R.rdx
  failNe
  leaM R.r13 (Mem.at R.rsp 32)
  movRM64 R.rax (Mem.at R.r13)
  cmpRR R.rax R.rdx
  failNe
  leaM R.r12 (Mem.at R.rsp 32)
  movRM64 R.r9 (Mem.at R.r12)
  cmpRR R.r9 R.rdx
  failNe
  movImm64 R.r10 4
  movRM64 R.r11 (Mem.idx R.r12 R.r10 .s4 (-16))
  cmpRR R.r11 R.rdx
  failNe
  leaNoBase R.rax R.rcx .s8 100
  expectRI R.rax 116

def aluChecks : AsmM Unit := do
  ck 4
  movImm64 R.rax 1000
  imulRRI R.rax R.rax 3
  imulRRI R.rax R.rax 1000
  expectRI R.rax 3000000
  movImm64 R.rcx 7
  cqo
  idivR R.rcx
  expectRI R.rax 428571
  expectRI R.rdx 3
  movImm64 R.rax (-100)
  cqo
  idivR R.rcx
  expectRI R.rax (-14)
  expectRI R.rdx (-2)
  movImm64 R.rax (-1)
  zeroEdx
  movImm64 R.rcx 16
  divR R.rcx
  expectRI R.rdx 15
  expectRI R.rax 0x0fffffffffffffff
  ck 5
  movImm64 R.rax 0xF0
  orRI R.rax 0x0F
  andRI R.rax 0x3C
  xorRI R.rax 0xFF
  shlRI R.rax 4
  shrRI R.rax 1
  negR R.rax
  sarRI R.rax 3
  notR R.rax
  expectRI R.rax 194
  movImm64 R.rcx 3
  movImm64 R.rax 5
  shiftCL 4 R.rax
  movImm64 R.rdx 100
  subRR R.rdx R.rax
  movImm64 R.r9 0x3c
  andRR R.rdx R.r9
  orRR R.rdx R.rcx
  xorRR R.rdx R.rax
  imulRR R.rdx R.rcx
  expectRI R.rdx 69
  addRI R.rdx 1
  subRI R.rdx 1
  addRI R.rdx (-1)
  addRI R.rdx 200
  subRI R.rdx 68
  expectRI R.rdx 200
  addMI (Mem.at R.rsp 8) 5
  movRM64 R.rax (Mem.at R.rsp 8)
  expectRI R.rax 0x112233445566778d
  ck 6
  movImm64 R.rax 5
  cmpRI R.rax 7
  setcc CC.l R.rdx
  expectRI R.rdx 1
  cmpRI R.rax 5
  setcc CC.e R.rsi
  setcc CC.ne R.r9
  addRR R.rsi R.r9
  expectRI R.rsi 1
  movImm64 R.rsi 10
  movImm64 R.rdi 20
  cmpRR R.rsi R.rdi
  cmovRR CC.l R.rsi R.rdi
  expectRI R.rsi 20
  testRI R.rax 4
  failEq
  testRI R.rax 2
  failNe
  testRI R.rsi 0x100
  failNe
  testRR R.rax R.rax
  failEq
  ck 7
  movImm64 R.rax 0x12345678
  bswap32 R.rax
  expectRI R.rax 0x78563412
  movImm64 R.rax 0x50
  tzcnt R.rcx R.rax
  expectRI R.rcx 4
  blsrRR R.rdx R.rax
  expectRI R.rdx 0x40
  popcnt R.r8 R.rax
  expectRI R.r8 2
  movImm64 R.rax (-1)
  btrRI R.rax 63
  expectRI R.rax 0x7fffffffffffffff
  movImm64 R.rax 0x1ff
  movzxRR 0xb6 R.rcx R.rax
  expectRI R.rcx 255
  movImm64 R.rax 0x12345
  movzxRR 0xb7 R.r9 R.rax
  expectRI R.r9 0x2345
  movImm64 R.rax (-1)
  movRR32 R.rcx R.rax
  expectRI R.rcx 0xffffffff
  not32 R.rcx
  testRR R.rcx R.rcx
  failNe
  movImm64 R.rax 1
  ror32RI R.rax 1
  expectRI R.rax 0x80000000
  movImm64 R.rax (-3)
  movsxdRR R.rcx R.rax
  expectRI R.rcx (-3)

def memChecks : AsmM Unit := do
  ck 8
  movImm64 R.rax 0x1ff
  movMR8 (Mem.at R.rsp 64) R.rax
  loadU8 R.rcx (Mem.at R.rsp 64)
  expectRI R.rcx 255
  loadI8 R.rcx (Mem.at R.rsp 64)
  expectRI R.rcx (-1)
  movImm64 R.rsi 0x80
  movMR8 (Mem.at R.rsp 65) R.rsi
  loadI8 R.rax (Mem.at R.rsp 65)
  expectRI R.rax (-128)
  movImm64 R.rax 0x18001
  storeU16 (Mem.at R.rsp 66) R.rax
  loadU16 R.rcx (Mem.at R.rsp 66)
  expectRI R.rcx 0x8001
  loadI16 R.rcx (Mem.at R.rsp 66)
  expectRI R.rcx (-32767)
  movImm64 R.rax 0x80000000
  storeU32 (Mem.at R.rsp 72) R.rax
  loadU32 R.rcx (Mem.at R.rsp 72)
  expectRI R.rcx 0x80000000
  loadI32 R.rcx (Mem.at R.rsp 72)
  expectRI R.rcx (-2147483648)
  storeImm8 (Mem.at R.rsp 80) 0x7f
  storeImm16 (Mem.at R.rsp 82) 0x1234
  storeImm32 (Mem.at R.rsp 84) (-1)
  storeImm64 (Mem.at R.rsp 88) (-2)
  loadU8 R.rax (Mem.at R.rsp 80)
  expectRI R.rax 0x7f
  loadU16 R.rax (Mem.at R.rsp 82)
  expectRI R.rax 0x1234
  loadU32 R.rax (Mem.at R.rsp 84)
  expectRI R.rax 0xffffffff
  movRM64 R.rax (Mem.at R.rsp 88)
  expectRI R.rax (-2)
  movImm64 R.rax 0x80
  orMR8 (Mem.at R.rsp 80) R.rax
  loadU8 R.rcx (Mem.at R.rsp 80)
  expectRI R.rcx 255
  movImm64 R.r9 0x42
  movImm64 R.r10 3
  movMR8 (Mem.idx R.rsp R.r10 .s1 90) R.r9
  loadU8 R.rax (Mem.at R.rsp 93)
  expectRI R.rax 0x42
  storeImm32 (Mem.at R.rsp 100) 0x78563412
  loadU32Be R.rax (Mem.at R.rsp 100)
  expectRI R.rax 0x12345678

def callChecks : AsmM Unit := do
  ck 9
  movImm64 R.rdi 20
  callFunc fTriple
  expectRI R.rax 61
  leaFunc R.r11 fTriple
  movImm64 R.rdi 5
  callR R.r11
  expectRI R.rax 16
  leaFunc R.rax fTriple
  movImm64 R.rdi 1
  callR R.rax
  expectRI R.rax 4

def atomicChecks : AsmM Unit := do
  ck 10
  leaBss R.rbx bssCounter
  movImm64 R.rax 5
  lockXaddMem R.rax (Mem.at R.rbx)
  testRR R.rax R.rax
  failNe
  movImm64 R.r9 7
  lockXaddMem R.r9 (Mem.at R.rbx)
  expectRI R.r9 5
  movRM64 R.rax (Mem.at R.rbx)
  expectRI R.rax 12
  movImm64 R.rax 12
  movImm64 R.rcx 100
  lockCmpxchgMem R.rcx (Mem.at R.rbx)
  failNe
  movImm64 R.rax 12
  lockCmpxchgMem R.rcx (Mem.at R.rbx)
  failEq
  expectRI R.rax 100
  cmpRipI8 true .bss bssCounter 100
  failNe
  memRip true [0x8b] R.rax .ro roQword
  expectRI R.rax qwordConst

def vecChecks (needle : Nat) : AsmM Unit := do
  ck 11
  leaBss R.rdi bssBuf
  movImm64 R.rcx 0
  localLabel lFill
  movRR R.rax R.rcx
  imulRRI R.rax R.rax 37
  shrRI R.rax 2
  andRI R.rax 15
  movMR8 (Mem.idx R.rdi R.rcx) R.rax
  addRI R.rcx 1
  cmpRI R.rcx bufLen
  jccLocal CC.l lFill
  movImm64 R.rax needle
  vpbroadcastbZG 0 R.rax
  movImm64 R.r8 0
  movImm64 R.rcx 0
  localLabel lVec
  vmovdqu64Load 1 (Mem.idx R.rdi R.rcx)
  vpcmpeqbK 1 1 0
  kmovqGprK R.rax 1
  popcnt R.rax R.rax
  addRR R.r8 R.rax
  addRI R.rcx 64
  cmpRI R.rcx bufLen
  jccLocal CC.l lVec
  ck 12
  movImm64 R.rax needle
  vpbroadcastbZG 17 R.rax
  movRR R.r10 R.rdi
  movImm64 R.r11 (bufLen / 128)
  movImm64 R.r14 0
  localLabel lVec2
  vmovdqu64Load 25 (Mem.at R.r10)
  vmovdqu64Load 26 (Mem.at R.r10 64)
  vpcmpeqbK 2 25 17
  vpcmpeqbK 3 26 17
  kmovqGprK R.r12 2
  kmovqGprK R.r13 3
  popcnt R.r12 R.r12
  popcnt R.r13 R.r13
  addRR R.r14 R.r12
  addRR R.r14 R.r13
  addRI R.r10 128
  subRI R.r11 1
  jccLocal CC.ne lVec2
  cmpRR R.r14 R.r8
  failNe
  ck 13
  movImm64 R.rsi 0
  movImm64 R.rcx 0
  localLabel lScalar
  loadU8 R.rax (Mem.idx R.rdi R.rcx)
  cmpRI R.rax needle
  jccLocal CC.ne lSkip
  addRI R.rsi 1
  localLabel lSkip
  addRI R.rcx 1
  cmpRI R.rcx bufLen
  jccLocal CC.ne lScalar
  cmpRR R.rsi R.r8
  failNe
  ck 14
  expectRI R.r8 (expectedCount needle)
  movImm64 R.rax 0x5a5a
  kmovqKGpr 4 R.rax
  kmovqGprK R.rcx 4
  expectRI R.rcx 0x5a5a
  movImm64 R.r9 77
  kmovqKGpr 5 R.r9
  kmovqGprK R.r10 5
  expectRI R.r10 77
  vmovdqu64Store (Mem.at R.rsp 128) 0
  loadU8 R.rax (Mem.at R.rsp 190)
  expectRI R.rax needle
  vmovupsZmmRR 3 0
  vmovupsZmmStore (Mem.at R.rsp 192) 3
  loadU8 R.rax (Mem.at R.rsp 255)
  expectRI R.rax needle

def fpChecks : AsmM Unit := do
  ck 15
  movImm64 R.rax 7
  cvtsi2sd 0 R.rax
  mulsd 0 0
  movImm64 R.rax 2
  cvtsi2sd 1 R.rax
  addsd 0 1
  subsd 0 1
  divsd 0 1
  movsdStore (Mem.at R.rsp 96) 0
  movsdLoad 9 (Mem.at R.rsp 96)
  mulsd 9 1
  cvttsd2si R.rax 9
  expectRI R.rax 49
  cvttsd2si R.rcx 0
  expectRI R.rcx 24
  ucomisd 0 1
  jccLocal CC.be lFail
  ucomisd 1 0
  jccLocal CC.ae lFail
  movImm64 R.rax 0x3ff8000000000000
  movqXG 2 R.rax
  mulsd 2 1
  cvttsd2si R.rax 2
  expectRI R.rax 3

def branchChecks : AsmM Unit := do
  ck 16
  cmpRR R.rax R.rax
  jccLocal CC.e lFar
  emitList (List.replicate 200 0xcc)
  localLabel lFar
  movImm64 R.rcx 2
  movImm64 R.rdx 0
  movImm64 R.rsi 1
  localLabel lBig
  for _ in List.range 50 do addRR R.rdx R.rsi
  subRI R.rcx 1
  jccLocal CC.ne lBig
  expectRI R.rdx 100
  jmpLocal lNear
  emitList [0xcc, 0xcc]
  localLabel lNear

def outputSeq : AsmM Unit := do
  ck 17
  leaRodata R.rsi roCount
  movImm64 R.rdx 6
  callFunc fWrite
  leaBss R.rsi (bssDigits + 32)
  movRR R.rax R.r8
  movImm64 R.rcx 10
  localLabel lDigit
  zeroEdx
  divR R.rcx
  addRI R.rdx 48
  subRI R.rsi 1
  movMR8 (Mem.at R.rsi) R.rdx
  testRR R.rax R.rax
  jccLocal CC.ne lDigit
  leaBss R.rdx (bssDigits + 32)
  subRR R.rdx R.rsi
  callFunc fWrite
  leaRodata R.rsi roNl
  movImm64 R.rdx 1
  callFunc fWrite
  leaRodata R.rsi roOk
  movImm64 R.rdx 14
  callFunc fWrite
  expectRI R.rax 14

def mainFn (needle : Nat) : AsmM Unit := do
  push R.rbp
  movRR R.rbp R.rsp
  for r in [R.rbx, R.r12, R.r13, R.r14, R.r15] do push r
  subRI R.rsp 520
  stackChecks
  aluChecks
  memChecks
  callChecks
  atomicChecks
  vecChecks needle
  fpChecks
  branchChecks
  outputSeq
  movImm64 R.rax 0
  localLabel lRet
  leaM R.rsp (Mem.at R.rbp (-40))
  for r in [R.r15, R.r14, R.r13, R.r12, R.rbx] do pop r
  pop R.rbp
  ret
  localLabel lFail
  leaRodata R.rsi roFail
  movImm64 R.rdx 5
  callFunc fWrite
  movRR R.rax R.r15
  jmpLocal lRet

def runtime : AsmM Unit := do
  label 0
  callFunc fMain
  xchgEaxEdi
  movImm64 R.rax 60
  syscall

def program (needle : Nat) : AsmM (ByteArray × Nat) := do
  emitFunc fWrite.toNat writeFn
  emitFunc fTriple.toNat tripleFn
  alignTo 16
  emitFunc fMain.toNat (mainFn needle)
  runtime
  finish 0 rodata.size bssSize

def build (needle : Nat) : Except String (ByteArray × Nat × Array FuncStat) :=
  match (program needle).exec (Asm.new 1 3) with
  | .ok ((code, entry), a) => .ok (code, entry, a.stats)
  | .error e => .error e

def us (ns : Nat) : String :=
  let d := (ns % 1000) / 10
  s!"{ns / 1000}.{if d < 10 then "0" else ""}{d}"

def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  s.getD (s.size / 2) 0

def countSub (hay needle : String) : Nat := (hay.splitOn needle).length - 1

def run (args : List String) : IO UInt32 := do
  let outPath : System.FilePath := match args with
    | p :: _ => p
    | [] => "martel-x86-selftest.elf"
  let bad := checkGoldens
  IO.println s!"goldens: {goldens.length - bad.length}/{goldens.length} encodings match GNU as"
  for b in bad do IO.eprintln s!"  mismatch {b}"
  let needleRef ← IO.mkRef 5
  let mut times : Array Nat := #[]
  let mut last : Option (ByteArray × Nat × Array FuncStat) := none
  for _ in List.range 51 do
    let needle ← needleRef.get
    let t0 ← IO.monoNanosNow
    let r := build needle
    match r with
    | .ok v =>
      let t1 ← IO.monoNanosNow
      times := times.push (t1 - t0)
      last := some v
    | .error e =>
      IO.eprintln s!"emit error: {e}"
      return 1
  let some (code, entry, stats) := last | return 1
  let needle ← needleRef.get
  let t0 ← IO.monoNanosNow
  Martel.Elf.writeElf64 outPath code entry rodata bssSize
  let t1 ← IO.monoNanosNow
  let img := Martel.Elf.image code entry rodata bssSize
  IO.println s!"emit: first {us times[0]!} us, median(N=51) {us (median times)} us; elf write {us (t1 - t0)} us"
  IO.println s!"elf: {img.size} bytes (hdr {Martel.Elf.codeOffset 2}, code {code.size}, rodata {rodata.size}, bss {bssSize}), entry +{entry} -> 0x{String.ofList (Nat.toDigits 16 (Martel.Elf.codeVaddr bssSize + entry))}"
  for s in stats do
    IO.println s!"fn #{s.fidx}: @{s.start} {s.size} bytes, branches rel8={s.short} rel32={s.long}, passes={s.passes}"
  let r0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := outPath.toString, env := #[] }
  let r1 ← IO.monoNanosNow
  let want := expectedStdout needle
  let okRun := out.exitCode == 0 && out.stdout == want
  IO.println s!"run: exit={out.exitCode} stdout={repr out.stdout} expected={repr want} {us (r1 - r0)} us -> {if okRun then "PASS" else "FAIL"}"
  let ldd ← IO.Process.output { cmd := "ldd", args := #[outPath.toString] }
  let okLdd := countSub (ldd.stdout ++ ldd.stderr) "not a dynamic executable" == 1
  IO.println s!"ldd: {repr ((ldd.stdout ++ ldd.stderr).replace "\t" "" |>.replace "\n" "")} -> {if okLdd then "PASS" else "FAIL"}"
  let longOk := stats.any (·.long > 0) && stats.any (·.short > 0)
  IO.println s!"relaxation: rel8+rel32 mix {if longOk then "PASS" else "FAIL"}"
  return if bad.isEmpty && okRun && okLdd && longOk then 0 else 1

end Martel.X86SelfTest

def main (args : List String) : IO UInt32 := Martel.X86SelfTest.run args

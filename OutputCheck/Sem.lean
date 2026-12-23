import OutputCheck.X86
import OutputCheck.Store
import OutputCheck.Files

namespace OutputCheck

structure Regs where
  rax : Nat
  rcx : Nat
  rdx : Nat
  rbx : Nat
  rsp : Nat
  rbp : Nat
  rsi : Nat
  rdi : Nat
  r8 : Nat
  r9 : Nat
  r10 : Nat
  r11 : Nat
  r12 : Nat
  r13 : Nat
  r14 : Nat
  r15 : Nat

def regsGet (rs : Regs) : Reg → Nat
  | .rax => rs.rax | .rcx => rs.rcx | .rdx => rs.rdx | .rbx => rs.rbx
  | .rsp => rs.rsp | .rbp => rs.rbp | .rsi => rs.rsi | .rdi => rs.rdi
  | .r8 => rs.r8 | .r9 => rs.r9 | .r10 => rs.r10 | .r11 => rs.r11
  | .r12 => rs.r12 | .r13 => rs.r13 | .r14 => rs.r14 | .r15 => rs.r15

def regsSet (rs : Regs) : Reg → Nat → Regs
  | .rax, v => { rs with rax := v } | .rcx, v => { rs with rcx := v }
  | .rdx, v => { rs with rdx := v } | .rbx, v => { rs with rbx := v }
  | .rsp, v => { rs with rsp := v } | .rbp, v => { rs with rbp := v }
  | .rsi, v => { rs with rsi := v } | .rdi, v => { rs with rdi := v }
  | .r8, v => { rs with r8 := v } | .r9, v => { rs with r9 := v }
  | .r10, v => { rs with r10 := v } | .r11, v => { rs with r11 := v }
  | .r12, v => { rs with r12 := v } | .r13, v => { rs with r13 := v }
  | .r14, v => { rs with r14 := v } | .r15, v => { rs with r15 := v }

def merge (w old v : Nat) : Nat :=
  match w with
  | 8 => v &&& m64
  | 4 => v &&& 0xffffffff
  | _ => (old &&& (m64 ^^^ mw w)) ||| (v &&& mw w)

def setRegW (rs : Regs) (r : Reg) (w v : Nat) : Regs :=
  regsSet rs r (merge w (regsGet rs r) v)

def writeBytesSlow (m : Mem) (a w v : Nat) : Mem :=
  match w with
  | 0 => m
  | k + 1 => writeBytesSlow (pageAlter m (a >>> 10) (a &&& 1023) 1 (v &&& 0xff)) (a + 1) k (v >>> 8)

def writeBytes (m : Mem) (a w v : Nat) : Mem :=
  match memWriteWord m a w v with
  | some m' => m'
  | none => writeBytesSlow m a w v

def readByte (bg : Nat → Nat) (m : Mem) (a : Nat) : Nat :=
  let v := memGet m a
  if v == 256 then bg a else v

def readBytesSlow (bg : Nat → Nat) (m : Mem) (a w : Nat) : Nat :=
  match w with
  | 0 => 0
  | k + 1 => readByte bg m a ||| (readBytesSlow bg m (a + 1) k <<< 8)

def readBytes (bg : Nat → Nat) (m : Mem) (a w : Nat) : Nat :=
  match memGetWord m a w with
  | some v => v
  | none => readBytesSlow bg m a w

inductive Event where
  | mmap (addr len prot flags fd off : Nat)
  | write (fd bytes len : Nat)
  | fcntl (fd cmd arg : Nat)
  | exit (status : Nat)
  deriving DecidableEq, Repr

structure Prog where
  img : Nat → Nat
  textHi : Nat
  dataLo : Nat
  dataHi : Nat
  entry : Nat
  argv : List (List Nat)

structure World where
  sp : Nat
  strs : Nat
  mmap : Nat
  stack : Nat → Nat
  reply : List Event → Event → Nat
  r11 : List Event → Nat
  rcx : List Event → Nat
  overflow : Nat → List Event → Regs → Bool

structure St where
  regs : Regs
  fl : Fl
  rip : Nat
  writes : Mem
  events : List Event
  heap : List (Nat × Nat)
  outcome : Option Nat

def within (lo hi a w : Nat) : Bool := Nat.ble lo a && Nat.ble (a + w) hi

def cString (s : List Nat) : List Nat := s ++ [0]

def strBytes : List (List Nat) → List Nat
  | [] => []
  | s :: rest => cString s ++ strBytes rest

def stackLo (w : World) : Nat := w.sp - 0x10000

def stackHi (w : World) (p : Prog) : Nat := w.strs + (strBytes p.argv).length

def bg (w : World) (p : Prog) (a : Nat) : Nat :=
  if within 0x400000 p.textHi a 1 then p.img a &&& 255
  else if within (stackLo w) (stackHi w p) a 1 then w.stack a &&& 255
  else 0

def writable (w : World) (p : Prog) (st : St) (a n : Nat) : Bool :=
  within (stackLo w) (stackHi w p) a n || within p.dataLo p.dataHi a n ||
  st.heap.any (fun h => within h.1 (h.1 + h.2) a n)

def readable (w : World) (p : Prog) (st : St) (a n : Nat) : Bool :=
  within 0x400000 p.textHi a n || writable w p st a n

def load (w : World) (p : Prog) (st : St) (a n : Nat) : Option Nat :=
  if readable w p st a n then some (readBytes (bg w p) st.writes a n) else none

def store (w : World) (p : Prog) (st : St) (a n v : Nat) : Option St :=
  if writable w p st a n then some { st with writes := writeBytes st.writes a n v } else none

def optReg (rs : Regs) : Option Reg → Nat
  | some r => regsGet rs r
  | none => 0

def addrOf (rs : Regs) (m : MemOp) : Nat :=
  (optReg rs m.base + optReg rs m.index * m.scale + m.disp + m.ripNext) &&& m64

def getOp (w : World) (p : Prog) (st : St) (n : Nat) : Op → Option Nat
  | .reg r => some (regsGet st.regs r &&& mw n)
  | .imm v => some (v &&& mw n)
  | .mem m => load w p st (addrOf st.regs m) n

def putOp (w : World) (p : Prog) (st : St) (n : Nat) (o : Op) (v : Nat) : Option St :=
  match o with
  | .reg r => some { st with regs := setRegW st.regs r n v }
  | .imm _ => none
  | .mem m => store w p st (addrOf st.regs m) n v

def flagsSub (w a b : Nat) : Fl :=
  let m := mw w
  let r := (a + m + 1 - b) &&& m
  let h := mh w
  ⟨Nat.blt a b, r == 0, Nat.ble h r, (Nat.ble h a != Nat.ble h b) && (Nat.ble h r != Nat.ble h a)⟩

def flagsAdd (w a b : Nat) : Fl :=
  let m := mw w
  let r := (a + b) &&& m
  let h := mh w
  ⟨Nat.blt m (a + b), r == 0, Nat.ble h r, (Nat.ble h a == Nat.ble h b) && (Nat.ble h r != Nat.ble h a)⟩

def flagsLogic (w r : Nat) : Fl := ⟨false, r == 0, Nat.ble (mh w) r, false⟩

def cond (fl : Fl) : Cc → Bool
  | .e => fl.zf
  | .ne => !fl.zf
  | .a => !fl.cf && !fl.zf
  | .ae => !fl.cf
  | .b => fl.cf
  | .be => fl.cf || fl.zf
  | .l => fl.sf != fl.of
  | .g => fl.sf == fl.of && !fl.zf
  | .le => fl.zf || fl.sf != fl.of
  | .ge => fl.sf == fl.of

def alu (op : Alu) (w a b : Nat) : Nat × Fl :=
  match op with
  | .add => ((a + b) &&& mw w, flagsAdd w a b)
  | .sub => ((a + mw w + 1 - b) &&& mw w, flagsSub w a b)
  | .cmp => (a, flagsSub w a b)
  | .and => (a &&& b, flagsLogic w (a &&& b))
  | .xor => (a ^^^ b, flagsLogic w (a ^^^ b))
  | .or => (a ||| b, flagsLogic w (a ||| b))

def shiftCount (w n : Nat) : Nat := n &&& (if w = 8 then 63 else 31)

def shrVal (w a s : Nat) (old : Fl) (undef : Bool) : Nat × Fl :=
  if s = 0 then (a, old)
  else
    let r := a >>> s
    (r, ⟨(a >>> (s - 1)) &&& 1 == 1, r == 0, Nat.ble (mh w) r, if s = 1 then Nat.ble (mh w) a else undef⟩)

def shlVal (w a s : Nat) (old : Fl) (undef : Bool) : Nat × Fl :=
  if s = 0 then (a, old)
  else
    let r := (a <<< s) &&& mw w
    let cf := (a >>> (8 * w - s)) &&& 1 == 1
    (r, ⟨cf, r == 0, Nat.ble (mh w) r, if s = 1 then cf != Nat.ble (mh w) r else undef⟩)

def push (w : World) (p : Prog) (st : St) (v : Nat) : Option St :=
  store w p { st with regs := { st.regs with rsp := st.regs.rsp - 8 } } (st.regs.rsp - 8) 8 v

def stop (st : St) (n : Nat) : St := { st with outcome := some n }

def syscallStep (w : World) (p : Prog) (st : St) (next : Nat) : Option St :=
  let rs := st.regs
  let after := fun (ev : Event) =>
    { st with regs := { rs with rcx := w.rcx st.events &&& m64, r11 := w.r11 st.events &&& m64, rax := w.reply st.events ev &&& m64 },
              rip := next, events := st.events ++ [ev] }
  if rs.rax = 9 then
    if rs.rdi = 0 && rs.rdx = 3 && rs.r10 = 0x22 then
      let st' := after (.mmap 0 rs.rsi 3 0x22 rs.r8 rs.r9)
      some { st' with heap := (st'.regs.rax, rs.rsi) :: st.heap }
    else none
  else if rs.rax = 1 then
    match load w p st rs.rsi rs.rdx with
    | none => none
    | some bytes => some (after (.write rs.rdi bytes rs.rdx))
  else if rs.rax = 72 then
    if rs.rsi = 1 then some (after (.fcntl rs.rdi 1 rs.rdx)) else none
  else if rs.rax = 60 then
    some { st with events := st.events ++ [.exit (rs.rdi &&& 0xff)], outcome := some (rs.rdi &&& 0xff) }
  else none

def exec (w : World) (p : Prog) (st : St) (ins : Ins) (next : Nat) : Option St :=
  let st1 := { st with rip := next }
  match ins with
  | .mov n dst src =>
    match getOp w p st n src with
    | none => none
    | some v => putOp w p st1 n dst v
  | .movzx n dst src =>
    match getOp w p st n src with
    | none => none
    | some v => putOp w p st1 4 dst v
  | .lea dst m => some { st1 with regs := setRegW st.regs dst 8 (addrOf st.regs m) }
  | .alu op n dst src =>
    match getOp w p st n dst, getOp w p st n src with
    | some a, some b =>
      let r := alu op n a b
      match op with
      | .cmp => some { st1 with fl := r.2 }
      | _ => putOp w p { st1 with fl := r.2 } n dst r.1
    | _, _ => none
  | .test n dst src =>
    match getOp w p st n dst, getOp w p st n src with
    | some a, some b => some { st1 with fl := flagsLogic n (a &&& b) }
    | _, _ => none
  | .shr n dst k =>
    match getOp w p st n dst with
    | none => none
    | some a =>
      if 8 * n ≤ shiftCount n k then none
      else
        let r := shrVal n a (shiftCount n k) st.fl (w.overflow st.rip st.events st.regs)
        putOp w p { st1 with fl := r.2 } n dst r.1
  | .shl n dst k =>
    match getOp w p st n dst with
    | none => none
    | some a =>
      if 8 * n ≤ shiftCount n k then none
      else
        let r := shlVal n a (shiftCount n k) st.fl (w.overflow st.rip st.events st.regs)
        putOp w p { st1 with fl := r.2 } n dst r.1
  | .inc n dst =>
    match getOp w p st n dst with
    | none => none
    | some a =>
      putOp w p { st1 with fl := { flagsAdd n a 1 with cf := st.fl.cf } } n dst ((a + 1) &&& mw n)
  | .dec n dst =>
    match getOp w p st n dst with
    | none => none
    | some a =>
      putOp w p { st1 with fl := { flagsSub n a 1 with cf := st.fl.cf } } n dst ((a + mw n) &&& mw n)
  | .hint => some st1
  | .jcc cc target => some { st with rip := if cond st.fl cc then target else next }
  | .jmp target => some { st with rip := target }
  | .callReg r => push w p { st with rip := regsGet st.regs r } next
  | .call target => push w p { st with rip := target } next
  | .ret =>
    match load w p st st.regs.rsp 8 with
    | none => none
    | some target => some { st with regs := { st.regs with rsp := (st.regs.rsp + 8) &&& m64 }, rip := target }
  | .push src =>
    match getOp w p st 8 src with
    | none => none
    | some v => push w p st1 v
  | .pop dst =>
    match load w p st st.regs.rsp 8 with
    | none => none
    | some v => putOp w p { st1 with regs := { st.regs with rsp := (st.regs.rsp + 8) &&& m64 } } 8 dst v
  | .syscall => syscallStep w p st next
  | .xchg32 a b =>
    let av := regsGet st.regs a
    let bv := regsGet st.regs b
    some { st1 with regs := setRegW (setRegW st.regs a 4 bv) b 4 av }
  | .setcc cc dst => putOp w p st1 1 dst (if cond st.fl cc then 1 else 0)

def refused : Nat := 1000

def step (w : World) (p : Prog) (st : St) : St :=
  match decode p.img st.rip with
  | none => stop st refused
  | some (ins, len) =>
    if within 0x400000 p.textHi st.rip len then
      match exec w p st ins (st.rip + len) with
      | none => stop st refused
      | some st' => st'
    else stop st refused

def run (w : World) (p : Prog) : Nat → St → St × List Nat
  | 0, st => (st, [])
  | k + 1, st =>
    match st.outcome with
    | some _ => (st, [])
    | none =>
      let r := run w p k (step w p st)
      (r.1, st.rip :: r.2)

def fileByte (rd : Nat → Nat) (base : Nat) (addr : Nat) : Nat :=
  if addr ≥ base then rd (addr - base) else 0

def poke (off : Nat) (v : Nat) (rd : Nat → Nat) : Nat → Nat :=
  fun a => if a = off then v else rd a

def le64 (rd : Nat → Nat) (i : Nat) : Nat := leN rd i 8

def headerOk (rd : Nat → Nat) (size : Nat) : Bool :=
  leN rd 0 4 == 0x464c457f && leN rd 4 3 == 0x010102 && leN rd 16 4 == 0x003e0002 &&
  le64 rd 32 == 64 && leN rd 54 4 == 0x00020038 &&
  leN rd 64 4 == 1 && leN rd 68 4 == 5 && le64 rd 72 == 0 && le64 rd 80 == 0x400000 &&
  le64 rd 96 == size && le64 rd 104 == size && le64 rd 112 == 4096 &&
  leN rd 120 4 == 1 && leN rd 124 4 == 6 && le64 rd 128 == 0 && le64 rd 152 == 0 && le64 rd 168 == 4096 &&
  le64 rd 136 % 4096 == 0 && Nat.ble (0x400000 + size) (le64 rd 136) &&
  Nat.ble (le64 rd 136 + le64 rd 160) 0x10000000

def progOf (rd : Nat → Nat) (size : Nat) (argv : List (List Nat)) : Prog :=
  { img := fileByte rd 0x400000, textHi := 0x400000 + size, dataLo := le64 rd 136,
    dataHi := le64 rd 136 + le64 rd 160, entry := le64 rd 24, argv := argv }

def putArgs (m : Mem) (ptr str : Nat) : List (List Nat) → Mem
  | [] => writeBytes m ptr 8 0
  | s :: rest => putArgs (writeBytes m ptr 8 str) (ptr + 8) (str + s.length + 1) rest

def putStr (m : Mem) (a : Nat) : List Nat → Mem
  | [] => m
  | b :: rest => putStr (writeBytes m a 1 b) (a + 1) rest

def zeroRegs : Regs := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def noFlags : Fl := ⟨false, false, false, false⟩

def startMem (sp strs : Nat) (argv : List (List Nat)) : Mem :=
  putArgs (writeBytes (putStr [] strs (strBytes argv)) sp 8 argv.length) (sp + 8) strs argv

def start (w : World) (p : Prog) : St :=
  { regs := { zeroRegs with rsp := w.sp }, fl := noFlags, rip := p.entry,
    writes := startMem w.sp w.strs p.argv, events := [], heap := [], outcome := none }

structure World.Linux (w : World) (p : Prog) : Prop where
  sp_aligned : w.sp % 16 = 0
  sp_low : 0x10020000 ≤ w.sp
  strs_above : w.sp + 8 * (p.argv.length + 3) ≤ w.strs
  strs_high : w.strs + (strBytes p.argv).length ≤ 0x7ffffffff000
  mmap_aligned : w.mmap % 4096 = 0
  mmap_low : 0x10000 ≤ w.mmap
  mmap_high : w.mmap + 0x1000000 ≤ 0x7ffffffff000
  mmap_off_file : w.mmap + 0x1000000 ≤ 0x400000 ∨ p.dataHi ≤ w.mmap
  mmap_off_stack : w.mmap + 0x1000000 ≤ w.sp - 0x10000 ∨ stackHi w p ≤ w.mmap
  mmap_reply : ∀ before fd off, off % 4096 = 0 → w.reply before (.mmap 0 0x1000000 3 0x22 fd off) = w.mmap
  write_reply : ∀ before bytes len, w.reply before (.write 1 bytes len) = len
  fcntl_reply : ∀ before fd arg, fd < 3 → w.reply before (.fcntl fd 1 arg) = 0

end OutputCheck

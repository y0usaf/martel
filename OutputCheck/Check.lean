import OutputCheck.Sem

namespace OutputCheck

def sp0 : Nat := 0x7ffffffde000

def strs0 : Nat := 0x7fffffffe000

def mmap0 : Nat := 0x7f0000000000

def alignOf : Nat → Nat
  | 1 => 16
  | 2 => 4096
  | 3 => 1
  | _ => 0

structure CSt where
  regs : Regs
  tags : Regs
  fl : Fl
  flOk : Bool
  ofOk : Bool
  rip : Nat
  writes : Mem
  slots : Mem
  events : List Event
  mapped : Bool
  outcome : Option Nat

abbrev V := Nat × Nat

def region (p : Prog) (mapped : Bool) (t a n : Nat) : Bool :=
  match t with
  | 0 => within 0x400000 p.textHi a n || within p.dataLo p.dataHi a n
  | 1 => within (sp0 - 0x10000) (sp0 + 8 * (p.argv.length + 2)) a n
  | 2 => mapped && within mmap0 (mmap0 + 0x1000000) a n
  | 3 => within strs0 (strs0 + (strBytes p.argv).length) a n
  | _ => false

def slotAt (m : Mem) (a : Nat) : Nat :=
  let t := memGet m (a >>> 3)
  if t == 256 then 0 else t

def plain (m : Mem) (a : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => slotAt m (a + k) == 0 && plain m a k

def written (m : Mem) (a : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => !(memGet m (a + k) == 256) && written m a k

def writtenWord (m : Mem) (a n : Nat) : Bool := (memGetWord m a n).isSome || written m a n

def plainWord (m : Mem) (a n : Nat) : Bool := slotAt m a == 0 && slotAt m (a + n - 1) == 0

def cbg (p : Prog) (a : Nat) : Nat :=
  if within 0x400000 p.textHi a 1 then p.img a &&& 255 else 0

def known (st : CSt) (t a n : Nat) : Bool := t == 0 || t == 2 || writtenWord st.writes a n

def cload (p : Prog) (st : CSt) (a : V) (n : Nat) : Option V :=
  if Nat.ble n 8 && region p st.mapped a.2 a.1 n && known st a.2 a.1 n then
    if n == 8 && a.1 % 8 == 0 then some (readBytes (cbg p) st.writes a.1 8, slotAt st.slots a.1)
    else if plainWord st.slots a.1 n then some (readBytes (cbg p) st.writes a.1 n, 0)
    else none
  else none

def cbuffer (p : Prog) (st : CSt) (a : V) (n : Nat) : Option Nat :=
  if Nat.ble n 4096 && region p st.mapped a.2 a.1 n && known st a.2 a.1 n && plain st.slots a.1 n then
    some (readBytes (cbg p) st.writes a.1 n)
  else none

def cwritable (p : Prog) (mapped : Bool) (t a n : Nat) : Bool :=
  match t with
  | 0 => within p.dataLo p.dataHi a n
  | 3 => false
  | _ => region p mapped t a n

def setSlot (m : Mem) (a t : Nat) : Mem :=
  if t == slotAt m a then m else pageAlter m ((a >>> 3) >>> 10) ((a >>> 3) &&& 1023) 1 t

def cstore (p : Prog) (st : CSt) (a : V) (n : Nat) (v : V) : Option CSt :=
  if Nat.ble n 8 && cwritable p st.mapped a.2 a.1 n then
    if n == 8 && a.1 % 8 == 0 then
      some { st with writes := writeBytes st.writes a.1 8 v.1, slots := setSlot st.slots a.1 v.2 }
    else if v.2 == 0 && plainWord st.slots a.1 n then
      some { st with writes := writeBytes st.writes a.1 n v.1 }
    else none
  else none

def addTag (a b : Nat) : Option Nat :=
  if b == 0 then some a else if a == 0 then some b else none

def caddr (st : CSt) (m : MemOp) : Option V :=
  let tb := optReg st.tags m.base
  let ti := optReg st.tags m.index
  if ti == 0 || m.scale == 1 then
    match addTag tb ti with
    | none => none
    | some t => some (addrOf st.regs m, t)
  else none

def narrow (n : Nat) (v : V) : Option V :=
  if n == 8 || v.2 == 0 then some (v.1 &&& mw n, v.2)
  else if n == 1 && (v.2 == 2 || v.2 == 5) then some (v.1 &&& 255, 0)
  else none

def cget (p : Prog) (st : CSt) (n : Nat) : Op → Option V
  | .reg r => narrow n (regsGet st.regs r, regsGet st.tags r)
  | .imm v => if Nat.ble (v &&& mw n) m64 then some (v &&& mw n, 0) else none
  | .mem m =>
    match caddr st m with
    | none => none
    | some a => cload p st a n

def csetReg (st : CSt) (r : Reg) (n : Nat) (v : V) : Option CSt :=
  let old := regsGet st.tags r
  if n == 8 then some { st with regs := setRegW st.regs r 8 v.1, tags := regsSet st.tags r v.2 }
  else if v.2 == 0 && (n == 4 || n == 1 || n == 2 && old == 0) then
    some { st with regs := setRegW st.regs r n v.1, tags := regsSet st.tags r (if n == 4 || old == 0 then 0 else 5) }
  else none

def cput (p : Prog) (st : CSt) (n : Nat) (o : Op) (v : V) : Option CSt :=
  match o with
  | .reg r => csetReg st r n v
  | .imm _ => none
  | .mem m =>
    match caddr st m with
    | none => none
    | some a => cstore p st a n v

def inside (p : Prog) (mapped : Bool) (v : V) : Bool := !(v.2 == 0) && region p mapped v.2 v.1 0

def aluTag (p : Prog) (mapped : Bool) (op : Alu) (n : Nat) (a b : V) : Option (Nat × Bool) :=
  if !Nat.ble n 8 then none
  else if a.2 == 0 && b.2 == 0 then some (0, true)
  else if n == 8 then
    match op with
    | .add =>
      match addTag a.2 b.2 with
      | none => none
      | some t => some (t, false)
    | .sub =>
      if a.2 == b.2 && inside p mapped a && inside p mapped b then some (0, true)
      else if b.2 == 0 then some (a.2, false)
      else none
    | .cmp =>
      if a.2 == b.2 && inside p mapped a && inside p mapped b then some (0, true)
      else if b.2 == 0 && (Nat.blt b.1 4096 || Nat.blt (m64 - 4096) b.1) && inside p mapped a then some (a.2, true)
      else none
    | .and =>
      if b.2 == 0 && Nat.blt b.1 (alignOf a.2) then some (0, true)
      else if b.2 == 0 && Nat.blt (m64 ^^^ b.1) (alignOf a.2) then some (a.2, false)
      else none
    | _ => none
  else none

def testOk (p : Prog) (mapped : Bool) (n : Nat) (a b : V) : Bool :=
  a.2 == 0 && b.2 == 0 ||
  n == 8 && (a.1 == b.1 && a.2 == b.2 && inside p mapped a || b.2 == 0 && Nat.blt b.1 (alignOf a.2))

def ccOk (st : CSt) : Cc → Bool
  | .l | .g | .le | .ge => st.flOk && st.ofOk
  | _ => st.flOk

def cpush (p : Prog) (st : CSt) (v : V) : Option CSt :=
  cstore p { st with regs := { st.regs with rsp := st.regs.rsp - 8 } } (st.regs.rsp - 8, st.tags.rsp) 8 v

def csyscall (p : Prog) (st : CSt) (next : Nat) : Option CSt :=
  let rs := st.regs
  let ts := st.tags
  let after := fun (ev : Event) (rax tag : Nat) =>
    { st with regs := { rs with rcx := 0, r11 := 0, rax := rax },
              tags := { ts with rcx := 4, r11 := 4, rax := tag },
              rip := next, events := st.events ++ [ev] }
  if !(ts.rax == 0 && ts.rdi == 0 && ts.rdx == 0) then none
  else if rs.rax == 9 then
    if ts.rsi == 0 && ts.r10 == 0 && ts.r8 == 0 && ts.r9 == 0 && rs.rdi == 0 && rs.rdx == 3 &&
        rs.r10 == 0x22 && rs.rsi == 0x1000000 && !st.mapped && rs.r9 % 4096 == 0 then
      some { after (.mmap 0 0x1000000 3 0x22 rs.r8 rs.r9) mmap0 2 with mapped := true }
    else none
  else if rs.rax == 1 then
    if rs.rdi == 1 then
      match cbuffer p st (rs.rsi, ts.rsi) rs.rdx with
      | none => none
      | some v => some (after (.write 1 v rs.rdx) rs.rdx 0)
    else none
  else if rs.rax == 72 then
    if ts.rsi == 0 && rs.rsi == 1 && Nat.blt rs.rdi 3 then some (after (.fcntl rs.rdi 1 rs.rdx) 0 0) else none
  else if rs.rax == 60 then
    some { st with events := st.events ++ [.exit (rs.rdi &&& 0xff)], outcome := some (rs.rdi &&& 0xff) }
  else none

def sameReg : Op → Op → Bool
  | .reg a, .reg b => a.idx == b.idx
  | _, _ => false

def isXor : Alu → Bool
  | .xor => true
  | _ => false

def isCmp : Alu → Bool
  | .cmp => true
  | _ => false

def cshift (p : Prog) (st : CSt) (n : Nat) (dst : Op) (s next : Nat) (val : Nat → Nat × Fl) : Option CSt :=
  match cget p st n dst with
  | none => none
  | some a =>
    if Nat.ble (8 * n) s || !(a.2 == 0) || !Nat.ble n 8 then none
    else
      let r := val a.1
      cput p { st with rip := next, fl := r.2, flOk := if s == 0 then st.flOk else true,
                       ofOk := if s == 0 then st.ofOk else s == 1 } n dst (r.1, 0)

def cexec (p : Prog) (st : CSt) (ins : Ins) (next : Nat) : Option CSt :=
  let st1 := { st with rip := next }
  match ins with
  | .mov n dst src =>
    match cget p st n src with
    | none => none
    | some v => cput p st1 n dst v
  | .movzx n dst src =>
    match cget p st n src with
    | none => none
    | some v => if v.2 == 0 then cput p st1 4 dst v else none
  | .lea dst m =>
    match caddr st m with
    | none => none
    | some a => csetReg st1 dst 8 a
  | .alu op n dst src =>
    if isXor op && sameReg dst src && Nat.ble 4 n then
      cput p { st1 with fl := ⟨false, true, false, false⟩, flOk := true, ofOk := true } n dst (0, 0)
    else
    match cget p st n dst, cget p st n src with
    | some a, some b =>
      match aluTag p st.mapped op n a b with
      | none => none
      | some (t, ok) =>
        let r := alu op n a.1 b.1
        let st2 := { st1 with fl := r.2, flOk := ok, ofOk := ok }
        if isCmp op then some st2 else cput p st2 n dst (r.1, t)
    | _, _ => none
  | .test n dst src =>
    match cget p st n dst, cget p st n src with
    | some a, some b =>
      if testOk p st.mapped n a b then
        some { st1 with fl := flagsLogic n (a.1 &&& b.1), flOk := true, ofOk := true }
      else none
    | _, _ => none
  | .shr n dst k => cshift p st n dst (shiftCount n k) next (fun a => shrVal n a (shiftCount n k) st.fl false)
  | .shl n dst k => cshift p st n dst (shiftCount n k) next (fun a => shlVal n a (shiftCount n k) st.fl false)
  | .inc n dst =>
    match cget p st n dst with
    | none => none
    | some a =>
      if a.2 == 0 && Nat.ble n 8 then
        cput p { st1 with fl := { flagsAdd n a.1 1 with cf := st.fl.cf }, ofOk := true } n dst ((a.1 + 1) &&& mw n, 0)
      else none
  | .dec n dst =>
    match cget p st n dst with
    | none => none
    | some a =>
      if a.2 == 0 && Nat.ble n 8 then
        cput p { st1 with fl := { flagsSub n a.1 1 with cf := st.fl.cf }, ofOk := true } n dst ((a.1 + mw n) &&& mw n, 0)
      else none
  | .hint => some st1
  | .jcc cc target => if ccOk st cc then some { st with rip := if cond st.fl cc then target else next } else none
  | .jmp target => some { st with rip := target }
  | .callReg r => if regsGet st.tags r == 0 then cpush p { st with rip := regsGet st.regs r } (next, 0) else none
  | .call target => cpush p { st with rip := target } (next, 0)
  | .ret =>
    match cload p st (st.regs.rsp, st.tags.rsp) 8 with
    | none => none
    | some v =>
      if v.2 == 0 then some { st with regs := { st.regs with rsp := (st.regs.rsp + 8) &&& m64 }, rip := v.1 }
      else none
  | .push src =>
    match cget p st 8 src with
    | none => none
    | some v => cpush p st1 v
  | .pop dst =>
    match cload p st (st.regs.rsp, st.tags.rsp) 8 with
    | none => none
    | some v => cput p { st1 with regs := { st.regs with rsp := (st.regs.rsp + 8) &&& m64 } } 8 dst v
  | .syscall => csyscall p st next
  | .xchg32 a b =>
    if regsGet st.tags a == 0 && regsGet st.tags b == 0 then
      let av := regsGet st.regs a
      let bv := regsGet st.regs b
      some { st1 with regs := setRegW (setRegW st.regs a 4 bv) b 4 av }
    else none
  | .setcc cc dst => if ccOk st cc then cput p st1 1 dst (if cond st.fl cc then 1 else 0, 0) else none

def forceBool (b : Bool) : Bool :=
  match b with
  | true => true
  | false => false

def forceFl (fl : Fl) : Fl :=
  match fl with
  | ⟨cf, zf, sf, of⟩ => ⟨forceBool cf, forceBool zf, forceBool sf, forceBool of⟩

def forceRegs (rs : Regs) : Regs :=
  match rs with
  | ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p⟩ =>
    ⟨forceNat a, forceNat b, forceNat c, forceNat d, forceNat e, forceNat f,
     forceNat g, forceNat h, forceNat i, forceNat j, forceNat k, forceNat l,
     forceNat m, forceNat n, forceNat o, forceNat p⟩

def forceMem : Mem → Mem
  | [] => []
  | p :: rest => { key := forceNat p.key, vals := forceNat p.vals, mask := forceNat p.mask } :: forceMem rest

def forceEvents : List Event → List Event
  | [] => []
  | e :: rest => e :: rest

def forceOutcome : Option Nat → Option Nat
  | none => none
  | some n => some n

def force (st : CSt) : CSt :=
  match st with
  | ⟨regs, tags, fl, flOk, ofOk, rip, writes, slots, events, mapped, outcome⟩ =>
    ⟨forceRegs regs, forceRegs tags, forceFl fl, forceBool flOk, forceBool ofOk, forceNat rip, forceMem writes,
      forceMem slots, forceEvents events, forceBool mapped, forceOutcome outcome⟩

def cstep (p : Prog) (st : CSt) : Option CSt :=
  match decode p.img st.rip with
  | none => none
  | some (ins, len) =>
    if within 0x400000 p.textHi st.rip len then
      match cexec p st ins (st.rip + len) with
      | none => none
      | some st' => some (force st')
    else none

def crun (p : Prog) : Nat → CSt → Option (CSt × List Nat)
  | 0, st => some (st, [])
  | k + 1, st =>
    match st.outcome with
    | some _ => some (st, [])
    | none =>
      match cstep p st with
      | none => none
      | some st' =>
        match crun p k st' with
        | none => none
        | some r => some (r.1, st.rip :: r.2)

def cputArgs (p : Prog) (st : CSt) (ptr str : Nat) : List (List Nat) → Option CSt
  | [] => cstore p st (ptr, 1) 8 (0, 0)
  | s :: rest =>
    match cstore p st (ptr, 1) 8 (str, 3) with
    | none => none
    | some st' => cputArgs p st' (ptr + 8) (str + s.length + 1) rest

def cstart (p : Prog) : Option CSt :=
  match cstore p
    { regs := { zeroRegs with rsp := sp0 }, tags := { zeroRegs with rsp := 1 }, fl := noFlags, flOk := true, ofOk := true,
      rip := p.entry, writes := putStr [] strs0 (strBytes p.argv), slots := [], events := [], mapped := false,
      outcome := none }
    (sp0, 1) 8 (p.argv.length, 0) with
  | none => none
  | some st =>
    match cputArgs p st (sp0 + 8) strs0 p.argv with
    | none => none
    | some st' => some (force st')

def progOk (p : Prog) : Bool :=
  Nat.ble 0x400000 p.textHi && Nat.ble p.textHi p.dataLo && Nat.ble p.dataLo p.dataHi &&
  Nat.ble p.dataHi 0x10000000 && Nat.ble p.argv.length 100 && Nat.ble (strBytes p.argv).length 4096

def result (p : Prog) (n : Nat) : Option (CSt × List Nat) :=
  if progOk p then
    match cstart p with
    | none => none
    | some st => crun p n st
  else none

def accepts (p : Prog) (n status : Nat) (events : List Event) : Bool :=
  match result p n with
  | none => false
  | some r => r.1.outcome == some status && r.1.events == events

def acceptsTrace (p : Prog) (n status : Nat) (events : List Event) (rips : List Nat) : Bool :=
  match result p n with
  | none => false
  | some r => r.1.outcome == some status && r.1.events == events && r.2 == rips

end OutputCheck

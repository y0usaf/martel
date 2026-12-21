import Martel

open Martel.Lir
open Martel.Ir

def fnvStep (h : UInt64) (s : String) : UInt64 :=
  let h := s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) h
  (h ^^^ 10) * 0x100000001b3

def fnvInit : UInt64 := 0xcbf29ce484222325

def hex16 (v : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 v.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def bodyHash (m : Module) : UInt64 × Nat :=
  m.decls.foldl (fun (h, n) d => match d with
    | .fdecl name _ _ body =>
      let cs := body.callees #[]
      (cs.foldl fnvStep (fnvStep h name), n + cs.size)
    | .extern .. => (h, n)) (fnvInit, 0)

def us (a b : Nat) : Nat := (b - a) / 1000


def instSig (args : CallArgs) (i : Inst) : String :=
  let d := match i.def? with
    | some v => s!"{v.id}"
    | none => "-"
  let t := match i with
    | .label l => s!"L{l}"
    | _ => match i.branchTarget? with
      | some x => s!"B{x}"
      | none => ""
  s!"{t}{d}<{",".intercalate ((i.uses args).map (fun v => s!"{v.id}")).toList}>"

def funcSig (f : IrFunc) : String := " ".intercalate (f.insts.map (instSig f.callArgs)).toList

def rcStubs : RtStubs := { inc := 1, dec := 2, allocCtor := 3, mtBss := 0 }

def buildRcFunc : IrFunc :=
  let b : Builder := {}
  let (p, b) := b.param (.ptr .i64)
  let (x, b) := b.load .i64 p 0
  let (y, b) := b.load .i64 p 8
  let b := b.callVoid rcStubs.inc #[p]
  let (s, b) := b.ibin .add x y
  let b := b.callVoid rcStubs.dec #[p]
  let (t, b) := b.ibin .add s x
  (b.ret t).finish .i64

def buildOptFunc : IrFunc :=
  let b : Builder := {}
  let (p, b) := b.param .i64
  let (c5, b) := b.constI64 5
  let (c7, b) := b.constI64 7
  let (a, b) := b.ibin .add c5 c7
  let (_, b) := b.ibin .mul p c5
  let (m, b) := b.mov a
  let (r, b) := b.ibin .add p m
  let (l1, b) := b.newLabel
  let (l2, b) := b.newLabel
  let b := b.emit (.jmp l2)
  let b := b.emit (.label l1)
  let (z, b) := b.ibin .sub r c7
  let b := b.ret z
  let b := b.emit (.label l2)
  let (q, b) := b.ibin .shl r c5
  (b.ret q).finish .i64

def buildVecFunc : IrFunc :=
  let b : Builder := {}
  let (p, b) := b.param (.ptr .f32)
  let (v0, b) := b.alloc .v16f32
  let b := b.emit (.vzero v0)
  let (v1, b) := b.alloc .v16f32
  let b := b.emit (.load v1 .v16F { base := p })
  let (k, b) := b.alloc .k64
  let b := b.emit (.vcmp16F k .lt v0 v1)
  let b := b.callVoid 9 #[p]
  let (v2, b) := b.alloc .v16f32
  let b := b.emit (.vbin16F v2 .add v0 v1)
  let (v3, b) := b.alloc .v16f32
  let b := b.emit (.vblendM16F v3 v2 v1 k)
  let b := b.emit (.store .v16F { base := p } v3)
  let (x, b) := b.load .i64 p 0
  (b.ret x).finish .i64

def locStr : Loc → String
  | .reg r => s!"r{r}"
  | .spill o => s!"s{o}"

def raLine (tag : String) (a : Allocation) : String :=
  s!"{tag} frame={a.frameBytes} callee={a.usedCalleeGprs.toList} vecspill={a.hasVecSpill} maxlbl={a.maxLbl} locs={" ".intercalate (a.locs.map locStr).toList}"

def loadsAt (b : Builder) (p : VReg) (base n : Nat) : Array VReg × Builder :=
  (List.range n).foldl (fun (vs, b) k =>
    let (v, b) := b.load .i64 p (Martel.I32.ofNat (base + 8 * k))
    (vs.push v, b)) (#[], b)

def sumAll (b : Builder) (vs : Array VReg) (init : VReg) : VReg × Builder :=
  vs.foldl (fun (acc, b) v => b.ibin .add acc v) (init, b)

def buildPressureFunc : IrFunc :=
  let b : Builder := {}
  let (p, b) := b.param (.ptr .i64)
  let (va, b) := loadsAt b p 0 32
  let b := b.callVoid 9 #[p]
  let (h, b) := b.newLabel
  let b := (b.emit (.label h)).withDepth 3
  let hv := va.extract 0 12
  let (hot, b) := sumAll b (hv ++ hv ++ hv) p
  let b := b.emit (.branchICmpImm .ne hot 0 h)
  let b := (b.withDepth 0)
  let (sa, b) := sumAll b va hot
  let (vb, b) := loadsAt b p 512 32
  let (sb, b) := sumAll b vb sa
  (b.ret sb).finish .i64

def raDump : IO Unit := do
  IO.println (raLine "rc_stubs" (allocate (some rcStubs) buildRcFunc))
  IO.println (raLine "rc_plain" (allocate none buildRcFunc))
  IO.println (raLine "pressure" (allocate none buildPressureFunc))
  IO.println (raLine "pressure_rc" (allocate (some rcStubs) buildPressureFunc))
  IO.println (raLine "vec" (allocate none buildVecFunc))


structure Rng where
  x : UInt64

def Rng.next (g : Rng) (n : Nat) : Nat × Rng :=
  let x := g.x * 6364136223846793005 + 1442695040888963407
  (((x >>> 33).toNat) % n, ⟨x⟩)

def pickV (g : Rng) (pool : Array VReg) : VReg × Rng :=
  let (far, g) := g.next 4
  if far == 0 then
    let (i, g) := g.next pool.size
    (pool.getD i VReg.none, g)
  else
    let (i, g) := g.next (Nat.min pool.size 16)
    (pool.getD (pool.size - 1 - i) VReg.none, g)

def pickArgs (g : Rng) (pool : Array VReg) : Array VReg × Rng :=
  let (n, g) := g.next 3
  (List.range (n + 1)).foldl (fun (acc, g) _ => let (v, g) := pickV g pool; (acc.push v, g)) (#[], g)

def genOps : Nat → Rng → Builder → Array VReg → Array UInt32 → Builder × Array VReg
  | 0, _, b, pool, _ => (b, pool)
  | k + 1, g, b, pool, labels =>
    let (op, g) := g.next 13
    if op == 12 then
      if labels.isEmpty then genOps k g b pool labels else
      let (li, g) := g.next labels.size
      genOps k g (b.emit (.jmp (labels.getD li 0))) pool labels
    else if op == 10 then
      let (a, g) := pickV g pool
      let (v, b) := b.mov a
      genOps k g b (pool.push v) labels
    else if op == 11 then
      let (c, g) := g.next 100
      let (v, b) := b.constI64 (Martel.I64.ofInt c)
      genOps k g b (pool.push v) labels
    else if op ≤ 2 then
      let (a, g) := pickV g pool
      let (d, g) := g.next 8
      let (v, b) := b.load .i64 a (Martel.I32.ofNat (8 * d))
      genOps k g b (pool.push v) labels
    else if op ≤ 4 then
      let (oi, g) := g.next 5
      let o := #[IBinOp.add, .sub, .shl, .mul, .xor].getD oi .add
      let (a, g) := pickV g pool
      let (c, g) := pickV g pool
      let (v, b) := b.ibin o a c
      genOps k g b (pool.push v) labels
    else if op == 5 then
      let (ti, g) := g.next 3
      let (args, g) := pickArgs g pool
      genOps k g (b.callVoid (#[1, 2, 9].getD ti 9) args) pool labels
    else if op == 6 then
      let (args, g) := pickArgs g pool
      let (v, b) := b.call 9 args
      genOps k g b (pool.push v) labels
    else if op == 7 then
      let (l, b) := b.newLabel
      let (d, g) := g.next 4
      genOps k g ((b.emit (.label l)).withDepth d.toUInt8) pool (labels.push l)
    else if op == 8 then
      if labels.isEmpty then genOps k g b pool labels else
      let (a, g) := pickV g pool
      let (li, g) := g.next labels.size
      genOps k g (b.emit (.branchICmpImm .ne a 0 (labels.getD li 0))) pool labels
    else
      let (args, g) := pickArgs g pool
      let (v, b) := b.syscall 1 args
      genOps k g b (pool.push v) labels

def genFunc (seed : Nat) : IrFunc :=
  let g : Rng := ⟨seed.toUInt64⟩
  let (n, g) := g.next 180
  let b : Builder := {}
  let (p, b) := b.param (.ptr .i64)
  let (q, b) := b.param .i64
  let (b, pool) := genOps (n + 20) g b #[p, q] #[]
  let tail := pool.extract (pool.size - Nat.min pool.size 4) pool.size
  let (r, b) := tail.foldl (fun (acc, b) v => b.ibin .add acc v) (q, b)
  (b.ret r).finish .i64

def optFuzz (n : Nat) : IO Unit := do
  for seed in [0:n] do
    let f := genFunc seed
    let (f1, c1) := copyProp f
    let (f2, c2) := cfgGc f1
    let (f3, c3) := dce f2
    IO.println s!"opt{seed} cp={c1} gc={c2} dce={c3} n={f3.insts.size} {funcSig f3}"

def raFuzz (n : Nat) : IO Unit := do
  for seed in [0:n] do
    let f := genFunc seed
    IO.println (raLine s!"fuzz{seed}_rc" (allocate (some rcStubs) f))
    IO.println (raLine s!"fuzz{seed}_plain" (allocate none f))

def spilledGpr (f : IrFunc) (a : Allocation) : Array (Nat × Nat) :=
  (List.range f.nVRegs).foldl (fun acc r => match a.locs.getD r (.reg 0) with
    | .spill o => if f.vregClasses.getD r .gpr == .gpr then acc.push (r, o) else acc
    | .reg _ => acc) #[]

def span (f : IrFunc) (r : Nat) : Nat × Nat :=
  f.insts.zipIdx.foldl (fun (lo, hi) (i, k) =>
    let hit := (i.uses f.callArgs).any (·.idx == r) || (i.def?.map (·.idx == r)).getD false
    if hit then (Nat.min lo k, Nat.max hi k) else (lo, hi)) (noPos, 0)

def noOverlap (f : IrFunc) (sp : Array (Nat × Nat)) : Bool :=
  sp.all fun (r1, o1) => sp.all fun (r2, o2) =>
    r1 == r2 || o1 != o2 ||
      (let (a1, b1) := span f r1; let (a2, b2) := span f r2; b1 < a2 || b2 < a1 || b1 == a2 || b2 == a1)

def vweight (f : IrFunc) (r : Nat) : Nat × Nat :=
  f.insts.zipIdx.foldl (fun (n, w) (i, k) =>
    let c := (i.uses f.callArgs).foldl (fun c u => if u.idx == r then c + 1 else c) 0 +
      (if (i.def?.map (·.idx == r)).getD false then 1 else 0)
    (n + c, w + c * depthWeights.getD (f.loopDepths.getD k 0).toNat 1)) (0, 0)

def slotRanks (f : IrFunc) (sp : Array (Nat × Nat)) : Array (Nat × Nat × Nat) :=
  let offs := sp.foldl (fun (acc : Array Nat) (_, o) => if acc.contains o then acc else acc.push o) #[]
  let offs := offs.qsort (· < ·)
  offs.map fun o => sp.foldl (fun (o', n, w) (r, ro) =>
    if ro == o then let (a, b) := vweight f r; (o', n + a, w + b) else (o', n, w)) (o, 0, 0)

def ranksSorted (rs : Array (Nat × Nat × Nat)) : Bool :=
  (List.range (rs.size - 1)).all fun i =>
    let (_, n1, w1) := rs.getD i (0, 0, 0)
    let (_, n2, w2) := rs.getD (i + 1) (0, 0, 0)
    n1 > n2 || (n1 == n2 && w1 ≥ w2)

def isCaller (l : Loc) : Bool := match l with
  | .reg r => (gprCallerMask &&& bit r.toNat) != 0
  | .spill _ => false

def isCallee (l : Loc) : Bool := match l with
  | .reg r => (gprCallee6Mask &&& bit r.toNat) != 0
  | .spill _ => false

def check (name : String) (ok : Bool) : IO Bool := do
  IO.println s!"check {name}={if ok then "ok" else "FAIL"}"
  pure ok

def runIr : IO Bool := do
  let t0 ← IO.monoNanosNow
  let rcf := buildRcFunc
  let aRc := allocate (some rcStubs) rcf
  let aNo := allocate none rcf
  let optf := buildOptFunc
  let (optd, ost) := optimizeIr optf
  let aOpt := allocate none optd
  let pf := buildPressureFunc
  let aP := allocate none pf
  let t1 ← IO.monoNanosNow
  let x := 1
  let sp := spilledGpr pf aP
  let offs := sp.foldl (fun (acc : Array Nat) (_, o) => if acc.contains o then acc else acc.push o) #[]
  let hotOff := (sp.filter fun (r, _) => r ≥ 1 && r ≤ 12).map (·.2)
  let ranks := slotRanks pf sp
  IO.println s!"ir rc_x_with_stubs={repr (aRc.locs.getD x (.spill 0))} rc_x_without={repr (aNo.locs.getD x (.spill 0))} callee_with={aRc.usedCalleeGprs} callee_without={aNo.usedCalleeGprs}"
  IO.println s!"ir opt insts {ost.instsBefore}->{ost.instsAfter} rounds={ost.rounds} frame={aOpt.frameBytes}"
  IO.println s!"ir opt out={funcSig optd}"
  IO.println s!"ir pressure vregs={pf.nVRegs} insts={pf.insts.size} spilled={sp.size} slots={aP.gprSlots} distinct_offsets={offs.size} frame={aP.frameBytes} callee={aP.usedCalleeGprs} disp8_spills={aP.disp8Spills} hot_spilled_offsets={hotOff}"
  IO.println s!"ir slot_ranks(off,n_acc,weight)={ranks.extract 0 6}"
  IO.println s!"time_us ir_opt_regalloc={us t0 t1}"
  let c1 ← check "rc_zero_clobber" (isCaller (aRc.locs.getD x (.spill 0)) && isCallee (aNo.locs.getD x (.spill 0)))
  let c2 ← check "opt_fold_dce" (ost.instsAfter < ost.instsBefore && optd.insts.any (fun i => match i with
    | .ibinImm _ .add _ 12 => true
    | _ => false))
  let c3 ← check "spill_slot_reuse" (offs.size == aP.gprSlots && aP.gprSlots < sp.size)
  let c4 ← check "spill_no_live_overlap" (noOverlap pf sp)
  let c5 ← check "hot_disp8" (!hotOff.isEmpty && hotOff.all (· ≤ 127) && ranksSorted ranks && aP.frameBytes % 16 == 0)
  pure (c1 && c2 && c3 && c4 && c5)

def initCheck (bytes : ByteArray) (m : Module) (entry : String) (pins : Array String) : IO Bool := do
  let (m0, st0) := foldModule m (#[entry] ++ pins)
  let kept : Martel.HSet String := m0.decls.foldl (fun s d => s.insert d.name) {}
  let victims := (m.decls.filter fun d => d.isFDecl && !kept.contains d.name).extract 0 2
  match readStringPool bytes with
  | .error e =>
    IO.eprintln e
    pure false
  | .ok (pool, _) =>
    let ids := victims.filterMap fun d => (pool.zipIdx.find? (·.1 == d.name)).map (·.2.toUInt32)
    match decodeLir (appendInitSection bytes ids) with
    | .error e =>
      IO.eprintln e
      pure false
    | .ok mi =>
      let (m1, st1) := foldModule mi (#[entry] ++ pins)
      let names : Martel.HSet String := m1.decls.foldl (fun s d => s.insert d.name) {}
      let keptAll := mi.inits.all names.contains
      IO.println s!"init section inits={mi.inits.toList} removed_without={st0.removed} removed_with={st1.removed} kept={keptAll}"
      let bad := decodeLir (bytes ++ "JUNK".toUTF8)
      let rejects := match bad with
        | .error _ => true
        | .ok _ => false
      check "init_roots_kept" (ids.size == 2 && mi.inits.size == 2 && keptAll && st1.removed < st0.removed && rejects)

def runLir (path : String) (entryArg : Option String) (pins : Array String := defaultPins) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let bytes ← IO.FS.readBinFile path
  let t1 ← IO.monoNanosNow
  match decodeLir bytes with
  | .error e =>
    IO.eprintln e
    pure 1
  | .ok m =>
    let t2 ← IO.monoNanosNow
    let nf := m.fdeclCount
    let ne := m.externCount
    let entry := entryArg.getD (m.entries[0]?.getD "main")
    let (m2, st) := foldModule m (#[entry] ++ pins)
    let nf2 := m2.fdeclCount
    let t3 ← IO.monoNanosNow
    let (lay, names) := fdeclLayout m2 entry
    let oh := lay.order.foldl (fun h i => fnvStep h (names.getD i "")) fnvInit
    let t4 ← IO.monoNanosNow
    let (bh, ncalls) := bodyHash m2
    let head := (lay.order.extract 0 4).map fun i => names.getD i ""
    IO.println s!"fdecls_before={nf} externs={ne} entries={m.entries.size} inits={m.inits.size}"
    IO.println s!"fold const_sites={st.constSites} aliases={st.aliases} merged={st.merged} icf_rounds={st.icfRounds} removed={st.removed}"
    IO.println s!"fdecls_after={nf2} call_sites={ncalls} body_hash={hex16 bh}"
    IO.println s!"layout order_len={lay.order.size} order_hash={hex16 oh} reachable={lay.reachable} hot_first={lay.hotCount} head={head}"
    IO.println s!"time_us read={us t0 t1} parse={us t1 t2} fold={us t2 t3} layout={us t3 t4} parse_fold={us t1 t3}"
    let ok ← initCheck bytes m entry pins
    pure (if ok then 0 else 1)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--ra-fuzz", n] => do
    raFuzz n.toNat!
    pure 0
  | ["--opt-fuzz", n] => do
    optFuzz n.toNat!
    pure 0
  | ["--ra-dump"] => do
    raDump
    pure 0
  | ["--ir"] => do
    let ok ← runIr
    pure (if ok then 0 else 1)
  | [path] => do
    let ok ← runIr
    let r ← runLir path none
    pure (if ok then r else 1)
  | [path, "--entry", e] => do
    let ok ← runIr
    let r ← runLir path (some e)
    pure (if ok then r else 1)
  | _ =>
    IO.eprintln "usage: martel-core-check <file.lir> [--entry <name>] | --ir"
    pure 2

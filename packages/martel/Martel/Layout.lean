import Martel.Bits
import Martel.Compat
import Martel.LirAst

namespace Martel.Lir

def coldWords : Array String := #["panic", "Panic", "rror", "nreachable", "help", "Help", "usage", "Usage"]

def costScale : UInt64 := 1073741824
def coldCost : UInt64 := 10737418240
def boolCost : UInt64 := 536870912
def eqHitCost : UInt64 := 1073741824
def infCost : UInt64 := 0xffffffffffffffff

def log2K (v : Nat) (k : UInt64) : Nat → UInt64
  | 0 => k
  | f + 1 => if v < 2 then k else log2K (v / 2) (k + 1) f

def log2Fp30 (n : Nat) : UInt64 := Id.run do
  if n ≤ 1 then return 0
  let k : UInt64 := log2K n 0 64
  let pow2k : Nat := 1 <<< k.toNat
  let mut x : UInt64 := ((n * costScale.toNat) / pow2k).toUInt64
  let mut frac : UInt64 := 0
  let mut bit : UInt64 := costScale >>> 1
  for _ in [0:30] do
    x := (x * x) >>> 30
    if x ≥ (costScale <<< 1) then
      x := x >>> 1
      frac := frac ||| bit
    bit := bit >>> 1
  return (k <<< 30) + frac

def coldNameGo (n : String) (i : Nat) : Nat → Bool
  | 0 => false
  | f + 1 => if strContains n (arrGetD coldWords i "") then true else coldNameGo n (i + 1) f

def coldName (n : String) : Bool := coldNameGo n 0 coldWords.size

def eqTest (n : String) : Bool :=
  strContains n "decEq" || strContains n "beq" || strContains n "DecidableEq" || strEndsWith n "Eq"

abbrev NameFlags := HMap String (Bool × Bool)

def NameFlags.cold (nf : NameFlags) (n : String) : Bool :=
  match nf.get? n with
  | some (c, _) => c
  | none => coldName n

def NameFlags.eq (nf : NameFlags) (n : String) : Bool :=
  match nf.get? n with
  | some (_, e) => e
  | none => eqTest n

def nameFlags (m : Module) : NameFlags :=
  m.decls.foldl (fun h d => h.insert d.name (coldName d.name, eqTest d.name)) (.withCap m.decls.size)

def coldBody (nf : NameFlags) : FnBody → Bool
  | .unreachable => true
  | .vdecl _ _ e rest =>
    match e with
    | .fap fn _ => nf.cold fn || coldBody nf rest
    | _ => coldBody nf rest
  | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
  | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r | .jdecl _ _ _ r => coldBody nf r
  | _ => false

structure HotWalk where
  nf : NameFlags
  eqs : HSet UInt32 := {}
  out : HMap String UInt64 := {}

def HotWalk.edge (w : HotWalk) (var : UInt32) (fn : String) (cost : UInt64) : HotWalk :=
  let eqs := if w.nf.eq fn then w.eqs.insert var else w.eqs
  let c := if w.nf.cold fn then cost + coldCost else cost
  let out := match w.out.get? fn with
    | some e => if c < e then w.out.insert fn c else w.out
    | none => w.out.insert fn c
  { w with eqs, out }

def altSplit (n : Nat) : UInt64 :=
  if n == 2 then boolCost else log2Fp30 (Nat.max n 1)

mutual
def Alt.hotWalk (eq : Bool) (split cost : UInt64) (w : HotWalk) (a : Alt) : HotWalk :=
  match a with
  | .ctor info b =>
    let c := if coldBody w.nf b then coldCost else if eq && info.cidx == 1 then eqHitCost else split
    b.hotWalk (cost + c) w
  | .dflt b =>
    let c := if coldBody w.nf b then coldCost else split
    b.hotWalk (cost + c) w
  termination_by sizeOf a

def FnBody.hotWalk (cost : UInt64) (w : HotWalk) (b : FnBody) : HotWalk :=
  match b with
  | .vdecl var _ e rest =>
    match e with
    | .fap fn _ | .pap fn _ => rest.hotWalk cost (w.edge var fn cost)
    | _ => rest.hotWalk cost w
  | .jdecl _ _ val rest => rest.hotWalk cost (val.hotWalk cost w)
  | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
  | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => r.hotWalk cost w
  | .case _ var _ alts =>
    let eq := alts.size == 2 && w.eqs.contains var
    let split := altSplit alts.size
    alts.foldl (fun acc a => a.hotWalk eq split cost acc) w
  | _ => w
  termination_by sizeOf b
end

def qLt (a b : UInt64 × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def heapSwap (h : Array (UInt64 × Nat)) (i j : Nat) : Array (UInt64 × Nat) :=
  let x := arrGetD h i (0, 0)
  let y := arrGetD h j (0, 0)
  aset (aset h i y) j x

def siftUp : Nat → Array (UInt64 × Nat) → Nat → Array (UInt64 × Nat)
  | 0, h, _ => h
  | f + 1, h, i =>
    if i == 0 then h else
    let p := (i - 1) / 2
    if qLt (arrGetD h i (0, 0)) (arrGetD h p (0, 0)) then siftUp f (heapSwap h i p) p else h

def siftDown : Nat → Array (UInt64 × Nat) → Nat → Array (UInt64 × Nat)
  | 0, h, _ => h
  | f + 1, h, i =>
    let l := 2 * i + 1
    let r := l + 1
    let m := if l < h.size && qLt (arrGetD h l (0, 0)) (arrGetD h i (0, 0)) then l else i
    let m := if r < h.size && qLt (arrGetD h r (0, 0)) (arrGetD h m (0, 0)) then r else m
    if m == i then h else siftDown f (heapSwap h i m) m

def heapPush (h : Array (UInt64 × Nat)) (x : UInt64 × Nat) : Array (UInt64 × Nat) :=
  siftUp (h.size + 1) (h.push x) h.size

def heapPop (h : Array (UInt64 × Nat)) : Option ((UInt64 × Nat) × Array (UInt64 × Nat)) :=
  if h.size == 0 then none
  else
    let top := arrGetD h 0 (0, 0)
    let last := arrGetD h (h.size - 1) (0, 0)
    let h := h.pop
    if h.size == 0 then some (top, h) else some (top, siftDown (h.size + 1) (aset h 0 last) 0)

def dijkstra (graph : Array (Array (Nat × UInt64))) : Nat → Array UInt64 → Array (UInt64 × Nat) → Array UInt64
  | 0, dist, _ => dist
  | f + 1, dist, heap =>
    match heapPop heap with
    | none => dist
    | some ((d, u), heap) =>
      if d > arrGetD dist u infCost then dijkstra graph f dist heap else
      let (dist, heap) := (arrGetD graph u #[]).foldl (fun (dist, heap) (t, c) =>
        let nd := d + c
        if nd < arrGetD dist t infCost then (aset dist t nd, heapPush heap (nd, t))
        else (dist, heap)) (dist, heap)
      dijkstra graph f dist heap

structure HotLayout where
  order : Array Nat
  dist : Array UInt64

def HotLayout.reachable (l : HotLayout) : Nat :=
  l.dist.foldl (fun n d => if d != infCost then n + 1 else n) 0

def HotLayout.hotCount (l : HotLayout) : Nat :=
  l.dist.foldl (fun n d => if d < coldCost then n + 1 else n) 0

def callGraph (m : Module) (fnIds : HMap String Nat) (nFuncs : Nat) : Array (Array (Nat × UInt64)) :=
  let nf := nameFlags m
  m.decls.foldl (fun g d => match d with
    | .fdecl name _ _ body =>
      match fnIds.get? name with
      | some src =>
        let w := body.hotWalk 0 { nf }
        let es : Array (Nat × UInt64) := w.out.fold (fun acc n c => match fnIds.get? n with
          | some t => acc.push (t, c)
          | none => acc) #[]
        aset g src (arrStableSort es fun a b => a.1 < b.1)
      | none => g
    | .extern .. => g) (arrReplicate nFuncs #[])

def hotOrder (m : Module) (fnIds : HMap String Nat) (nFuncs : Nat) (entry : String)
    (first : Array Nat) : HotLayout :=
  let graph := callGraph m fnIds nFuncs
  let nEdges := graph.foldl (fun n es => n + es.size) 0
  let dist0 := arrReplicate nFuncs infCost
  let (dist0, heap0) := match fnIds.get? entry with
    | some e => if e < nFuncs then (aset dist0 e 0, #[((0 : UInt64), e)]) else (dist0, #[])
    | none => (dist0, #[])
  let dist := dijkstra graph (nEdges + 2) dist0 heap0
  let (pinned, order) := first.foldl (fun (pin, ord) f =>
    if f < nFuncs && !arrGetD pin f true then (aset pin f true, ord.push f) else (pin, ord))
    (arrReplicate nFuncs false, (Array.mkEmpty nFuncs : Array Nat))
  let rest := Id.run do
    let mut r : Array Nat := #[]
    for f in [0:nFuncs] do
      if !arrGetD pinned f true then r := r.push f
    return r
  let rest := arrStableSort rest fun a b =>
    let da := arrGetD dist a infCost
    let db := arrGetD dist b infCost
    da < db || (da == db && a < b)
  { order := order ++ rest, dist }

def fdeclLayout (m : Module) (entry : String) : HotLayout × Array String :=
  let names := m.decls.foldl (fun acc d => if d.isFDecl then acc.push d.name else acc) #[]
  let fnIds : HMap String Nat := (arrZipIdx names).foldl (fun h (n, i) => h.insert n i) {}
  let first := match fnIds.get? entry with
    | some e => #[e]
    | none => #[]
  (hotOrder m fnIds names.size entry first, names)

end Martel.Lir

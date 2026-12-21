import Cleanker.Arr

namespace Cleanker.Rewrite

structure Node where
  s : Nat
  e : Nat
  rep : ByteArray := ByteArray.empty
  keep : Bool := false
  doc : Bool := false

def isSp (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13 || b == 11 || b == 12

def blankRange (d : ByteArray) (a z : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | f + 1, k => if k ≥ z then true else if !isSp (d.get! k) then false else go f (k + 1)
  go (z - a) a

def isBlank (d : ByteArray) : Bool := blankRange d 0 d.size

def rstripLen (d : ByteArray) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => if isSp (d.get! k) then go k else k + 1
  go d.size

def lstripStart (d : ByteArray) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, i => i
    | f + 1, i => if i < d.size && isSp (d.get! i) then go f (i + 1) else i
  go d.size 0

def concat (parts : Array ByteArray) : ByteArray :=
  let total := parts.foldl (fun n p => n + p.size) 0
  parts.foldl (fun acc p => p.copySlice 0 acc acc.size p.size false) (ByteArray.emptyWithCapacity total)

def lineStarts (d : ByteArray) : Array Nat :=
  let rec go : Nat → Nat → Array Nat → Array Nat
    | 0, _, out => out
    | f + 1, i, out => go f (i + 1) (if d.get! i == 10 then out.push (i + 1) else out)
  go d.size 0 #[0]

def bisect (starts : Array Nat) (x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | f + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if Arr.At.ix starts mid ≤ x then go f (mid + 1) hi else go f lo mid
      else lo
  go 64 0 starts.size - 1

def cmpBytes (a z : ByteArray) : Ordering :=
  let n := min a.size z.size
  let rec go : Nat → Nat → Ordering
    | 0, _ => if a.size < z.size then .lt else if a.size > z.size then .gt else .eq
    | f + 1, i =>
      let x := a.get! i; let y := z.get! i
      if x < y then .lt else if x > y then .gt else go f (i + 1)
  go n 0

def cutLt (x y : Nat × Nat × ByteArray) : Bool :=
  if x.1 != y.1 then x.1 > y.1 else if x.2.1 != y.2.1 then x.2.1 > y.2.1 else cmpBytes x.2.2 y.2.2 == .gt

def nodeLt (x y : Node) : Bool := x.s < y.s || (x.s == y.s && x.e > y.e)

def onlyBraceSp (d : ByteArray) (a z : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | f + 1, k => if k ≥ z then true else let c := d.get! k; if isSp c || c == 123 || c == 125 then go f (k + 1) else false
  go (z - a) a

def containerSpan (d : ByteArray) (uniq : List Node) (cs : Array (Nat × Nat)) (s e : Nat) : Nat × Nat :=
  let inner := cs.filter (fun (a, z) => a ≤ s && e ≤ z)
  if inner.isEmpty then (s, e)
  else
    let (a, z) := inner.foldl (fun best x => if x.2 - x.1 < best.2 - best.1 then x else best) (Arr.At.ix inner 0)
    if uniq.any (fun n => n.keep && a ≤ n.s && n.e ≤ z) then (s, e)
    else
      let sorted := ((uniq.filter (!·.keep)).map (fun n => (n.s, n.e))).mergeSort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2))
      let (pos, ok) := sorted.foldl (fun (pos, ok) (x, y) =>
        if a ≤ x && y ≤ z then (max pos y, ok && (x ≤ pos || onlyBraceSp d pos x)) else (pos, ok)) (a, true)
      if ok && (pos ≥ z || onlyBraceSp d pos z) then (a, z) else (s, e)

def collapses (d : ByteArray) (nodes : Array Node) (c : Nat × Nat) : Bool :=
  let uniq := nodes.toList.mergeSort (fun x y => !nodeLt y x)
  match uniq.find? (fun n => !n.keep && c.1 ≤ n.s && n.e ≤ c.2) with
  | some n => containerSpan d uniq #[c] n.s n.e == c
  | none => false

def markDrop (dropped : Array Bool) (a z : Nat) : Array Bool :=
  let rec go : Nat → Nat → Array Bool → Array Bool
    | 0, _, dr => dr
    | f + 1, k, dr => if k ≥ z then dr else go f (k + 1) (Arr.aset dr k true)
  go (z - a) a dropped

def applyLineCuts (orig : ByteArray) (cs : List (Nat × Nat × ByteArray)) : ByteArray :=
  let l := (cs.mergeSort cutLt).foldl (fun l (a0, b0, rep) =>
    let left := l.extract 0 a0
    let right := l.extract (min l.size b0) l.size
    if !rep.isEmpty then left ++ rep ++ right
    else if rstripLen left > 0 && lstripStart right < right.size then
      let sp := left.size > 0 && (left.get! (left.size - 1) == 32 || left.get! (left.size - 1) == 9)
      let sp2 := right.size > 0 && (right.get! 0 == 32 || right.get! 0 == 9)
      if sp || sp2 then left ++ right else left ++ ByteArray.mk #[32] ++ right
    else left ++ right) orig
  let l := l.extract 0 (rstripLen l)
  if orig.size > 0 && orig.get! (orig.size - 1) == 13 then l ++ ByteArray.mk #[13] else l

def trimEol (d : ByteArray) (s : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => if e + 1 > s && (d.get! e == 10 || d.get! e == 13) then trimEol d s e else e + 1

def applySpanCuts (starts : Array Nat) (dsize nl s e i j : Nat)
    (cuts : Array (List (Nat × Nat × ByteArray))) (dropped : Array Bool) :
    Array (List (Nat × Nat × ByteArray)) × Array Bool :=
  let rec go : Nat → Nat → Array (List (Nat × Nat × ByteArray)) → Array Bool → Array (List (Nat × Nat × ByteArray)) × Array Bool
    | 0, _, c, dr => (c, dr)
    | f + 1, k, c, dr =>
      if k > j then (c, dr)
      else
        let st := Arr.At.ix starts k
        let le := if k + 1 < nl then Arr.At.ix starts (k + 1) - 1 else dsize
        let lo := if k == i then s else st
        let hi := if k == j then e else le
        if k < j && lo == st && hi == le then go f (k + 1) c (Arr.aset dr k true)
        else go f (k + 1) (Arr.amodify c k (fun l => (lo - st, hi - st, ByteArray.empty) :: l)) dr
  go (j + 1 - i) i cuts dropped

def stripSrc (d : ByteArray) (nodes : Array Node) (containers : Array (Nat × Nat) := #[]) : ByteArray :=
  if !nodes.any (!·.keep) then d
  else
    let starts := lineStarts d
    let nl := starts.size
    let lineEnd (k : Nat) : Nat := if k + 1 < nl then Arr.At.ix starts (k + 1) - 1 else d.size
    let uniq := nodes.toList.mergeSort (fun x y => !nodeLt y x)
    let (cuts, dropped, _) := uniq.foldl (fun (cuts, dropped, covered) n =>
      if n.keep then (cuts, dropped, covered)
      else
        let (s, e0) := if containers.isEmpty then (n.s, n.e) else containerSpan d uniq containers n.s n.e
        if covered.any (fun (a, z) => !(e0 ≤ a || z ≤ s)) then (cuts, dropped, covered)
        else
          let covered' := covered.push (s, e0)
          let e := if n.rep.isEmpty then trimEol d s e0 else e0
          let i := bisect starts s
          let j := bisect starts e
          let si := Arr.At.ix starts i
          if !n.rep.isEmpty then
            if i == j then (Arr.amodify cuts i (fun l => (s - si, e - si, n.rep) :: l), dropped, covered')
            else
              let tail := d.extract e (lineEnd j)
              let r := if isBlank tail then n.rep else n.rep ++ tail
              (Arr.amodify cuts i (fun l => (s - si, lineEnd i - si, r) :: l), markDrop dropped (i + 1) (j + 1), covered')
          else
            let preBlank := blankRange d si s
            if i == j && preBlank && blankRange d e (lineEnd i) then (cuts, Arr.aset dropped i true, covered')
            else if i < j && preBlank && blankRange d e (lineEnd j) then (cuts, markDrop dropped i (j + 1), covered')
            else if i < j && preBlank then
              (Arr.amodify cuts j (fun l => (0, e - Arr.At.ix starts j, d.extract si s) :: l), markDrop dropped i j, covered')
            else
              let (c', dr') := applySpanCuts starts d.size nl s e i j cuts dropped
              (c', dr', covered')
      ) (Arr.arep nl [], Arr.arep nl false, (#[] : Array (Nat × Nat)))
    let rec emit : Nat → Nat → Bool → Array ByteArray → Array ByteArray
      | 0, _, _, out => out
      | f + 1, i, afterDrop, out =>
        if i ≥ nl then out
        else if Arr.At.ix dropped i then emit f (i + 1) true out
        else
          let orig := d.extract (Arr.At.ix starts i) (lineEnd i)
          let cs := Arr.At.ix cuts i
          let l := if cs.isEmpty then orig else applyLineCuts orig cs
          let blk := isBlank l
          if afterDrop && blk && out.size > 0 && isBlank (Arr.At.ix out (out.size - 1)) then
            emit f (i + 1) false out
          else emit f (i + 1) (if blk then afterDrop else false) (out.push l)
    let out := emit nl 0 false #[]
    let parts : Array ByteArray := Array.emptyWithCapacity (out.size * 2)
    let rec joinLines : Nat → Array ByteArray → Array ByteArray
      | 0, ps => ps
      | k + 1, ps =>
        let idx := out.size - 1 - k
        let ps := if idx > 0 then ps.push (ByteArray.mk #[10]) else ps
        joinLines k (ps.push (Arr.At.ix out idx))
    concat (joinLines out.size parts)

end Cleanker.Rewrite

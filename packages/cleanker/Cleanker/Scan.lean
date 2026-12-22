import Cleanker.Loop
import Cleanker.Policy
import Cleanker.Regex
import Cleanker.Rewrite
import Cleanker.Python
import Cleanker.Sys
import Cleanker.Directives
import Cleanker.Arr

namespace Cleanker.Scan

open Cleanker.Core Cleanker.Policy Cleanker.Sys

structure SNode where
  s : Nat
  e : Nat
  text : String
  doc : Bool := false
  rep : ByteArray := ByteArray.empty

def keepRe : Regex.Re := Regex.compile Directives.keepPat (ml := true)

def keepIndex : Regex.Index keepRe := Regex.index keepRe

def keeps (t : String) : {b // b = Regex.test keepRe (strip t)} := Regex.testIndexed keepIndex (strip t)

def isKeep (t : String) : Bool := (keeps t).1

def findFrom (d : ByteArray) (p : List UInt8) (st : Nat) : {o // Read.Found (Meaning.Has d · p) st o} := Read.find d p st

abbrev Hots (L : Spec) := {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → Read.hot L b = false}

def scanSpans (sp : Spec) (d : ByteArray) : {a : Array (Nat × Nat) // ∃ ps, Meaning.Reading sp d ps ∧ a.toList = Read.comments ps} :=
  Read.scanWith sp (Read.hotTable sp) d

def skipTagEnd (d : ByteArray) : Nat → Nat → UInt8 → Nat
  | 0, j, _ => j
  | f + 1, j, q =>
    if j ≥ d.size then j
    else
      let c := d.get! j
      if q != 0 then skipTagEnd d f (j + 1) (if c == q then 0 else q)
      else if c == 34 || c == 39 then skipTagEnd d f (j + 1) c
      else if c == 62 then j
      else skipTagEnd d f (j + 1) 0

def embedRegions (d : ByteArray) (tag : String) : Array (Nat × Nat) :=
  let ld := Arr.bmap Core.lower d
  let op := b ("<" ++ tag)
  let cl := b ("</" ++ tag)
  let rec go : Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat)
    | 0, _, out => out
    | f + 1, i, out =>
      match (findFrom ld op i).1 with
      | none => out
      | some k =>
        let after := k + op.length
        let nx := byte ld after
        if !(nx == 62 || nx == 32 || nx == 9 || nx == 10 || nx == 13 || nx == 47) then go f after out
        else
          let j := skipTagEnd d (d.size - after) after 0
          if j ≥ d.size then out
          else match (findFrom ld cl (j + 1)).1 with
            | none => out.push (j + 1, d.size)
            | some e => go f (e + cl.length) (out.push (j + 1, e))
  go (d.size + 1) 0 #[]

def nodeOrd (x y : SNode) : Bool :=
  x.s < y.s || (x.s == y.s && (x.e > y.e || (x.e == y.e && (x.doc || !y.doc))))

def dedupGo : List SNode → Option (Nat × Nat) → List SNode
  | [], _ => []
  | n :: rest, last => if last = some (n.s, n.e) then dedupGo rest last else n :: dedupGo rest (some (n.s, n.e))

def dedup (ns : List SNode) : {out : List SNode // ∀ n, n ∈ out → n ∈ ns} :=
  ⟨dedupGo (ns.mergeSort nodeOrd) none, fun n h => by
    have key : ∀ (l : List SNode) o, n ∈ dedupGo l o → n ∈ l := by
      intro l
      induction l with
      | nil => intro o h; exact h
      | cons m l ih =>
        intro o h
        unfold dedupGo at h
        split at h
        · exact List.mem_cons_of_mem _ (ih _ h)
        · rcases List.mem_cons.mp h with h | h
          · exact h ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih _ h)
    exact List.mem_mergeSort.mp (key _ _ h)⟩

def nodeAt (d : ByteArray) (base : Nat) (c : Nat × Nat) : SNode :=
  { s := base + c.1, e := base + c.2, text := utf8 (d.extract (base + c.1) (base + c.2)) }

def embedded (d : ByteArray) (tag : String) (sp : Spec) : List SNode :=
  (embedRegions d tag).toList.flatMap fun (a, z) => (scanSpans sp (d.extract a z)).1.toList.map (nodeAt d a)

def docStrings (d : ByteArray) : List SNode :=
  (Python.docNodes d).toList.map fun n => { s := n.s, e := n.e, text := utf8 (d.extract n.s n.e), doc := true, rep := n.rep }

def extras (lang : String) (d : ByteArray) : List SNode :=
  if lang = "Html" then embedded d "script" jsSpec ++ embedded d "style" cssSpec
  else if lang = "Python" then docStrings d
  else []

def mixed (lang : String) : Prop := lang = "Html" ∨ lang = "Python"

instance (lang : String) : Decidable (mixed lang) := inferInstanceAs (Decidable (_ ∨ _))

def Found (lang : String) (d : ByteArray) (ns : List SNode) : Prop :=
  ∃ ps, Meaning.Reading (specOf lang) d ps ∧
    ns = if mixed lang then (dedup ((Read.comments ps).map (nodeAt d 0) ++ extras lang d)).1 else (Read.comments ps).map (nodeAt d 0)

def scanDataWith (lang : String) (hot : Hots (specOf lang)) (d : ByteArray) : {ns // Found lang d ns} :=
  let r := Read.scanWith (specOf lang) hot d
  let main := r.1.toList.map (nodeAt d 0)
  ⟨if mixed lang then (dedup (main ++ extras lang d)).1 else main, by
    obtain ⟨ps, h1, h2⟩ := r.2
    exact ⟨ps, h1, congrArg (fun l => if mixed lang then (dedup (l.map (nodeAt d 0) ++ extras lang d)).1 else l.map (nodeAt d 0)) h2⟩⟩

def scanData (lang : String) (d : ByteArray) : {ns // Found lang d ns} := scanDataWith lang (Read.hotTable (specOf lang)) d

def regions (lang : String) (d : ByteArray) : List (Spec × Nat × Nat) :=
  if lang = "Html" then (embedRegions d "script").toList.map (jsSpec, ·) ++ (embedRegions d "style").toList.map (cssSpec, ·) else []

def Within (r : Spec × Nat × Nat) (t : Nat) : Prop := r.2.1 ≤ t ∧ t < r.2.2

def Protected (lang : String) (d : ByteArray) (t : Nat) : Prop :=
  (∃ r ∈ regions lang d, Within r t ∧ Read.InString r.1 (d.extract r.2.1 r.2.2) (t - r.2.1)) ∨
    ((¬ ∃ r ∈ regions lang d, Within r t) ∧ Read.InString (specOf lang) d t)

abbrev Masks := ByteArray × List (Nat × Nat × ByteArray)

def insideOf : List (Nat × Nat × ByteArray) → Nat → Option Bool
  | [], _ => none
  | (a, z, m) :: ms, t => if a ≤ t ∧ t < z then some (byte m (t - a) == 1 || insideOf ms t == some true) else insideOf ms t

def marked (m : Masks) (t : Nat) : Bool := (insideOf m.2 t).getD (byte m.1 t == 1)

theorem marked_iff {m : Masks} {t : Nat} : marked m t = true ↔ insideOf m.2 t = some true ∨ (insideOf m.2 t = none ∧ byte m.1 t = 1) := by
  unfold marked
  cases insideOf m.2 t <;> simp

def inner (d : ByteArray) (rs : List (Spec × Nat × Nat)) :
    {ms : List (Nat × Nat × ByteArray) // ∀ t, (insideOf ms t = none ↔ ¬ ∃ r ∈ rs, Within r t) ∧
      (insideOf ms t = some true ↔ ∃ r ∈ rs, Within r t ∧ Read.InString r.1 (d.extract r.2.1 r.2.2) (t - r.2.1))} :=
  match rs with
  | [] => ⟨[], fun t => by simp [insideOf]⟩
  | r :: rs =>
    let m := Read.strings r.1 (d.extract r.2.1 r.2.2)
    let ms := inner d rs
    ⟨(r.2.1, r.2.2, m.1) :: ms.1, fun t => by
      have h1 := m.2 (t - r.2.1)
      have h2 := ms.2 t
      unfold insideOf
      by_cases h : r.2.1 ≤ t ∧ t < r.2.2
      · have h3 : Within r t := h
        simp only [ite_eq_left h, List.mem_cons, exists_eq_or_imp, h3, ← h1, ← h2.2]
        simp
      · have h3 : ¬ Within r t := h
        simp only [ite_eq_right h, List.mem_cons, exists_eq_or_imp, h3, false_or, false_and]
        exact h2⟩

def guard (lang : String) (d : ByteArray) (hot : Hots (specOf lang) := Read.hotTable (specOf lang)) : {m : Masks // ∀ t, marked m t = true ↔ Protected lang d t} :=
  let m := Read.strings (specOf lang) d hot
  let ms := inner d (regions lang d)
  ⟨(m.1, ms.1), fun t => by
    rw [marked_iff, (ms.2 t).1, (ms.2 t).2, m.2 t]; rfl⟩

def isIdentB (b : UInt8) : Bool := Core.isIdent b || b == 36

def jsxOpenAt (d : ByteArray) (k : Nat) : Bool :=
  let nx := byte d (k + 1)
  let pv := if k > 0 then d.get! (k - 1) else 32
  d.get! k == 60 && (nx == 47 || ((Core.isAlpha nx || nx == 62) && !isIdentB pv && pv != 41 && pv != 93 && pv != 60))

def tagStart (d mask : ByteArray) (from_ : Nat) : Option Nat :=
  let rec go : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | f + 1, k, depth =>
      if mask.get! k == 1 then
        let c := d.get! k
        if c == 125 then if k == 0 then none else go f (k - 1) (depth + 1)
        else if c == 123 then if depth == 0 || k == 0 then none else go f (k - 1) (depth - 1)
        else if depth == 0 && c == 59 then none
        else if depth == 0 && c == 60 then if jsxOpenAt d k then some k else none
        else if depth == 0 && c == 62 && k != from_ then none
        else if k == 0 then none else go f (k - 1) depth
      else if k == 0 then none else go f (k - 1) depth
  go (from_ + 1) from_ 0

def jsxLookBack (d mask : ByteArray) (ends : List Nat) : Nat → Nat → Bool → Bool × Bool
  | 0, _, _ => (false, false)
  | f + 1, k, first =>
    if k == 0 then (false, false)
    else
      let k' := k - 1
      if mask.get! k' == 0 then jsxLookBack d mask ends f k' false
      else
        let x := d.get! k'
        if Meaning.isSp x then jsxLookBack d mask ends f k' first
        else if first && x == 61 then
          let j := k' > 0 && isIdentB (d.get! (k' - 1)) && (tagStart d mask (k' - 1)).isSome
          (j, j)
        else if x == 62 then (!(k' > 0 && d.get! (k' - 1) == 61) && (tagStart d mask k').isSome, false)
        else if x == 125 then (ends.contains (k' + 1), false)
        else if x == 123 || x == 60 || x == 59 || x == 40 || x == 41 || x == 44 || x == 63 || x == 58 || x == 61 then (false, false)
        else jsxLookBack d mask ends f k' false

def jsxContainers (d : ByteArray) (spec : Core.Spec) : Array (Nat × Nat) × Array (Nat × Nat) :=
  let mask := (Read.codeMask spec d).1
  let rec go : Nat → Nat → List (Nat × Bool × Bool) → List Nat → Array (Nat × Nat) → Array (Nat × Nat) → Array (Nat × Nat) × Array (Nat × Nat)
    | 0, _, _, _, out, attrs => (out, attrs)
    | f + 1, i, stack, ends, out, attrs =>
      if i ≥ d.size then (out, attrs)
      else if mask.get! i == 0 then go f (i + 1) stack ends out attrs
      else
        let c := d.get! i
        if c == 123 then
          let (j, a) := jsxLookBack d mask ends i i true
          go f (i + 1) ((i, j, a) :: stack) ends out attrs
        else if c == 125 then
          match stack with
          | (a, true, isAttr) :: rest =>
            go f (i + 1) rest ((i + 1) :: ends) (out.push (a, i + 1)) (if isAttr then attrs.push (a, i + 1) else attrs)
          | _ :: rest => go f (i + 1) rest ends out attrs
          | [] => go f (i + 1) stack ends out attrs
        else go f (i + 1) stack ends out attrs
  go d.size 0 [] [] #[] #[]

def codeBrackets (spec : Core.Spec) (d : ByteArray) (braces : Bool) (hot : Hots spec := Read.hotTable spec) : ByteArray :=
  let mask := (Read.codeMask spec d hot).1
  let rec go : Nat → Nat → Array UInt8 → ByteArray
    | 0, _, out => ByteArray.mk out
    | f + 1, i, out =>
      if i ≥ d.size then ByteArray.mk out
      else if mask.get! i == 1 then
        let c := d.get! i
        let out' := if c == 40 || c == 41 || c == 91 || c == 93 || (braces && (c == 123 || c == 125)) then out.push c else out
        go f (i + 1) out'
      else go f (i + 1) out
  go d.size 0 #[]

theorem codeBrackets_hots {spec d braces} (t u) : codeBrackets spec d braces t = codeBrackets spec d braces u := by
  simp only [codeBrackets, Read.codeMask, Read.kindMask_hots t u]

def toRw (n : SNode) : Rewrite.Node := { s := n.s, e := n.e, rep := n.rep, keep := isKeep n.text, doc := n.doc }

end Cleanker.Scan

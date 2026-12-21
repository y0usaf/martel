import Cleanker.Rewrite

namespace Cleanker.Python

open Cleanker.Rewrite

structure Tok where
  kind : Nat
  s : Nat
  e : Nat
  docOk : Bool := false
  ch : UInt8 := 0
  name : String := ""
  deriving Inhabited

structure Line where
  indent : Nat
  toks : Array Tok
  deriving Inhabited

def isNameStart (b : UInt8) : Bool := (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122) || b == 95 || b ≥ 128

def isNameChar (b : UInt8) : Bool := isNameStart b || (b ≥ 48 && b ≤ 57)

def lowerB (b : UInt8) : UInt8 := if b ≥ 65 && b ≤ 90 then b + 32 else b

def prefixKind (d : ByteArray) (s e : Nat) : Option Bool :=
  let len := e - s
  if len == 1 then
    let c := lowerB (d.get! s)
    if c == 114 || c == 117 then some true
    else if c == 102 || c == 98 || c == 116 then some false
    else none
  else if len == 2 then
    let a := lowerB (d.get! s)
    let b := lowerB (d.get! (s + 1))
    if (a == 114 && (b == 98 || b == 102 || b == 116)) || (b == 114 && (a == 98 || a == 102 || a == 116)) then some false
    else none
  else none

def strEnd (d : ByteArray) (q : UInt8) (triple : Bool) (i0 : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | f + 1, i =>
      if i ≥ d.size then none
      else
        let c := d.get! i
        if c == 92 then go f (i + 2)
        else if triple then
          if c == q && i + 2 < d.size && d.get! (i + 1) == q && d.get! (i + 2) == q then some (i + 3) else go f (i + 1)
        else if c == q then some (i + 1)
        else if c == 10 then none
        else go f (i + 1)
  go (d.size - i0 + 1) i0

def skipWhile (d : ByteArray) (p : UInt8 → Bool) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if i < d.size && p (d.get! i) then skipWhile d p f (i + 1) else i

def tokLoop (d : ByteArray) : Nat → Nat → Array Line → Array Tok → Nat → Bool → Int → Option (Array Line)
  | 0, _, ls, cur, ind, _, dep =>
    if dep != 0 then none else some (if cur.isEmpty then ls else ls.push { indent := ind, toks := cur })
  | f + 1, i, ls, cur, ind, bol, dep =>
    let n := d.size
    if i ≥ n then
      if dep != 0 then none else some (if cur.isEmpty then ls else ls.push { indent := ind, toks := cur })
    else if bol then
      let k := skipWhile d (fun c => c == 32 || c == 9 || c == 12) (n - i) i
      tokLoop d f k ls cur (k - i) false dep
    else
      let c := d.get! i
      if c == 32 || c == 9 || c == 12 || c == 13 then tokLoop d f (i + 1) ls cur ind false dep
      else if c == 35 then tokLoop d f (skipWhile d (· != 10) (n - i) i) ls cur ind false dep
      else if c == 92 && i + 1 < n && (d.get! (i + 1) == 10 || (d.get! (i + 1) == 13 && i + 2 < n && d.get! (i + 2) == 10)) then
        tokLoop d f (if d.get! (i + 1) == 13 then i + 3 else i + 2) ls cur ind false dep
      else if c == 10 then
        if dep ≤ 0 then
          tokLoop d f (i + 1) (if cur.isEmpty then ls else ls.push { indent := ind, toks := cur }) #[] ind true dep
        else tokLoop d f (i + 1) ls cur ind false dep
      else if isNameStart c then
        let k := skipWhile d isNameChar (n - i) i
        match (if k < n && (d.get! k == 34 || d.get! k == 39) then prefixKind d i k else none) with
        | some docOk =>
          let q := d.get! k
          let tri := k + 2 < n && d.get! (k + 1) == q && d.get! (k + 2) == q
          match strEnd d q tri (if tri then k + 3 else k + 1) with
          | some e => tokLoop d f e ls (cur.push { kind := 1, s := i, e := e, docOk := docOk }) ind false dep
          | none => none
        | none =>
          let nmS := (String.fromUTF8? (d.extract i k)).getD ""
          tokLoop d f k ls (cur.push { kind := 0, s := i, e := k, name := nmS }) ind false dep
      else if c == 34 || c == 39 then
        let tri := i + 2 < n && d.get! (i + 1) == c && d.get! (i + 2) == c
        match strEnd d c tri (if tri then i + 3 else i + 1) with
        | some e => tokLoop d f e ls (cur.push { kind := 1, s := i, e := e, docOk := true }) ind false dep
        | none => none
      else if c ≥ 48 && c ≤ 57 then
        let k := skipWhile d (fun x => isNameChar x || x == 46) (n - i) i
        tokLoop d f k ls (cur.push { kind := 3, s := i, e := k }) ind false dep
      else
        let dep' := if c == 40 || c == 91 || c == 123 then dep + 1 else if c == 41 || c == 93 || c == 125 then dep - 1 else dep
        if dep' < 0 then none
        else tokLoop d f (i + 1) ls (cur.push { kind := 2, s := i, e := i + 1, ch := c }) ind false dep'

def tokenize (d : ByteArray) : Option (Array Line) := tokLoop d (d.size + 2) 0 #[] #[] 0 true 0

def isOp (t : Tok) (c : UInt8) : Bool := t.kind == 2 && t.ch == c
def isName (t : Tok) (s : String) : Bool := t.kind == 0 && t.name == s

def docAt (toks : Array Tok) (k : Nat) : Option (Nat × Nat × Nat) :=
  let rec findSemi : Nat → Nat → Nat
    | 0, j => j
    | f + 1, j => if j < toks.size && !isOp (Arr.At.ix toks j) 59 then findSemi f (j + 1) else j
  let j := findSemi (toks.size - k) k
  if j == k then none
  else
    let rec allDoc : Nat → Nat → Bool
      | 0, _ => true
      | f + 1, i =>
        let t := Arr.At.ix toks i
        t.kind == 1 && t.docOk && allDoc f (i + 1)
    if allDoc (j - k) k then some ((Arr.At.ix toks k).s, (Arr.At.ix toks (j - 1)).e, j) else none

def moreAfter (toks : Array Tok) (j : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, k => k < toks.size
    | f + 1, k => if k < toks.size && isOp (Arr.At.ix toks k) 59 then go f (k + 1) else k < toks.size
  go (toks.size - j) j

def semiTail (d : ByteArray) (e : Nat) : Nat :=
  let k := skipWhile d (fun c => c == 32 || c == 9) (d.size - e) e
  if k < d.size && d.get! k == 59 then skipWhile d (fun c => c == 32 || c == 9) (d.size - k) (k + 1) else e

def headerColon (toks : Array Tok) : Option Nat :=
  let rec go : Nat → Nat → Int → Option Nat
    | 0, _, _ => none
    | f + 1, k, dep =>
      let t := Arr.At.ix toks k
      if t.kind == 2 then
        let dep' := if t.ch == 40 || t.ch == 91 || t.ch == 123 then dep + 1 else if t.ch == 41 || t.ch == 93 || t.ch == 125 then dep - 1 else dep
        if t.ch == 58 && dep' == 0 then some k else go f (k + 1) dep'
      else go f (k + 1) dep
  go toks.size 0 0

def isDefHead (toks : Array Tok) : Bool :=
  toks.size > 0 && (isName (Arr.At.ix toks 0) "def" || isName (Arr.At.ix toks 0) "class" ||
    (toks.size > 1 && isName (Arr.At.ix toks 0) "async" && isName (Arr.At.ix toks 1) "def"))

def readsDoc (lines : Array Line) : Bool :=
  lines.any fun l => (List.range l.toks.size).any fun k =>
    isName (Arr.At.ix l.toks k) "__doc__" && !(k > 0 && isOp (Arr.At.ix l.toks (k - 1)) 46)

def docNodes (d : ByteArray) : Array Node :=
  match tokenize d with
  | none => #[]
  | some lines =>
    let mkNode (s e : Nat) (one : Bool) : Node :=
      { s := s, e := if one then e else semiTail d e, rep := if one then "pass".toUTF8 else ByteArray.empty, doc := true }
    let out0 : Array Node :=
      if lines.size > 0 && !readsDoc lines then
        let l := Arr.At.ix lines 0
        match docAt l.toks 0 with
        | some (s, e, j) => #[mkNode s e (!moreAfter l.toks j && lines.size == 1)]
        | none => #[]
      else #[]
    let rec go : Nat → Nat → List (Nat × Bool) → Option (Nat × Bool) → Array Node → Array Node
      | 0, _, _, _, out => out
      | f + 1, li, st0, pend, out =>
        let l := Arr.At.ix lines li
        let st1 := st0.dropWhile (·.1 ≥ l.indent)
        let vis := st1.all (·.2)
        let out1 := match pend with
          | some (hind, pvis) =>
            if l.indent > hind && pvis then
              match docAt l.toks 0 with
              | some (s, e, j) =>
                let nextIn := li + 1 < lines.size && (Arr.At.ix lines (li + 1)).indent > hind
                out.push (mkNode s e (!moreAfter l.toks j && !nextIn))
              | none => out
            else out
          | none => out
        let toks := l.toks
        if isDefHead toks then
          match headerColon toks with
          | some c =>
            if c + 1 < toks.size then
              let out2 := if vis then match docAt toks (c + 1) with | some (s, e, j) => out1.push (mkNode s e (!moreAfter toks j)) | none => out1 else out1
              go f (li + 1) st1 none out2
            else go f (li + 1) ((l.indent, vis) :: st1) (some (l.indent, vis)) out1
          | none => go f (li + 1) st1 none out1
        else if toks.size > 0 && isOp (Arr.At.ix toks (toks.size - 1)) 58 then
          go f (li + 1) ((l.indent, false) :: st1) none out1
        else go f (li + 1) st1 none out1
    go lines.size 0 [] none out0

end Cleanker.Python

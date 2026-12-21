import Cleanker.Core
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

def isKeep (t : String) : Bool := Regex.test keepRe (strip t)

def findFrom (d : ByteArray) (p : List UInt8) (st : Nat) : Option Nat :=
  (baFindSub p d st).map (st + ·)

def isBoundary (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10 || b == 59 || b == 124 || b == 38 || b == 40 || b == 41 || b == 60 || b == 62 || b == 96

def isRegexSig (b : UInt8) : Bool :=
  b == 0 || b == 40 || b == 44 || b == 61 || b == 58 || b == 91 || b == 33 || b == 38 || b == 124 || b == 63 ||
    b == 123 || b == 125 || b == 59 || b == 43 || b == 45 || b == 42 || b == 37 || b == 60 || b == 62 || b == 126 || b == 94

def regexKwStr : String := " return typeof instanceof in of new delete void throw case do else yield await "

def baRegexOk (d : ByteArray) (prev sig : UInt8) (we wl : Nat) : Bool :=
  prev != 60 && (isRegexSig sig || (isIdent sig && wl ≥ 2 && wl ≤ 10 && Arr.inWords regexKwStr (utf8 (d.extract (we - wl) we))))

def baPyPrefix (d : ByteArray) (we wl : Nat) : Bool :=
  if wl == 0 || wl > 2 then false
  else
    let st := we - wl
    let b0 := d.get! st
    if wl == 1 then b0 == 102 || b0 == 70
    else
      let b1 := d.get! (st + 1)
      let ok0 := b0 == 102 || b0 == 70 || b0 == 114 || b0 == 82
      let ok1 := b1 == 102 || b1 == 70 || b1 == 114 || b1 == 82
      ok0 && ok1 && (b0 == 102 || b0 == 70 || b1 == 102 || b1 == 70)

def baWordOk (d : ByteArray) (we wl : Nat) (inW : Bool) : Nat → Bool
  | 1 => inW && baPyPrefix d we wl
  | 2 => inW
  | 3 => !(inW && wl == 1 && d.get! (we - 1) == 114)
  | _ => true

def baLineEnd (d : ByteArray) (i plen : Nat) : Nat :=
  let st := i + plen
  let k := baUntilNl d st
  if st + k < d.size && k > 0 && d.get! (st + k - 1) == 13 then plen + k - 1 else plen + k

def baWhile (p : UInt8 → Bool) (d : ByteArray) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if h : k < d.size then if p d[k] then baWhile p d f (k + 1) else k else k

def baFlagsLen (d : ByteArray) (i : Nat) : Nat := baWhile isAlpha d (d.size - i) i - i

def baParensA (d : ByteArray) : Nat → Nat → UInt8 → Nat → Nat → Nat → Nat
  | 0, a, _, _, _, _ => a
  | f + 1, a, q, k + 1, dep, i => if i < d.size then baParensA d f (a + 1) q k dep (i + 1) else a
  | f + 1, a, q, 0, dep, i =>
    if h : i < d.size then
      let b := d[i]
      if q != 0 then
        if b == q then baParensA d f (a + 1) 0 0 dep (i + 1)
        else if b == 92 then baParensA d f (a + 1) q 1 dep (i + 1)
        else baParensA d f (a + 1) q 0 dep (i + 1)
      else if b == 34 || b == 39 then baParensA d f (a + 1) b 0 dep (i + 1)
      else if b == 40 then baParensA d f (a + 1) 0 0 (dep + 1) (i + 1)
      else if b == 41 then (if dep ≤ 1 then a + 1 else baParensA d f (a + 1) 0 0 (dep - 1) (i + 1))
      else baParensA d f (a + 1) 0 0 dep (i + 1)
    else a

def baReBodyA (d : ByteArray) : Nat → Nat → Bool → Nat → Nat → Option Nat
  | 0, _, _, _, _ => none
  | f + 1, a, cls, k + 1, i => if i < d.size then baReBodyA d f (a + 1) cls k (i + 1) else none
  | f + 1, a, cls, 0, i =>
    if h : i < d.size then
      let b := d[i]
      if b == 10 || b == 13 then none
      else if b == 92 then baReBodyA d f (a + 1) cls 1 (i + 1)
      else if cls then baReBodyA d f (a + 1) (b != 93) 0 (i + 1)
      else if b == 91 then baReBodyA d f (a + 1) true 0 (i + 1)
      else if b == 47 then some (a + 1 + baFlagsLen d (i + 1))
      else baReBodyA d f (a + 1) false 0 (i + 1)
    else none

def baIpLitA (m : IM) (d : ByteArray) : Nat → Nat → Nat → Nat → Nat × Bool
  | 0, a, _, _ => (a, false)
  | f + 1, a, k + 1, i => if i < d.size then baIpLitA m d f (a + 1) k (i + 1) else (a, false)
  | f + 1, a, 0, i =>
    if h : i < d.size then
      match m.lits.find? (fun l => baPre l.1 d i) with
      | some l => baIpLitA m d f (a + 1) (l.1.length - 1 + l.2) (i + 1)
      | none =>
        match m.opens.find? (fun o => baPre o.1 d i) with
        | some o => (a + o.2, true)
        | none =>
          let b := d[i]
          if m.esc && b == 92 then baIpLitA m d f (a + 1) 1 (i + 1)
          else if baPre m.cl d i then (a + m.cl.length, false)
          else if !m.multi && b == 10 then (a, false)
          else baIpLitA m d f (a + 1) 0 (i + 1)
    else (a, false)

def baIpLit (m : IM) (d : ByteArray) (i : Nat) : Nat × Bool := baIpLitA m d (d.size - i) 0 0 i

def baSigilBodyA (cl : UInt8) (d : ByteArray) : Nat → Nat → Nat → Nat → Nat
  | 0, a, _, _ => a
  | f + 1, a, k + 1, i => if i < d.size then baSigilBodyA cl d f (a + 1) k (i + 1) else a
  | f + 1, a, 0, i =>
    if h : i < d.size then
      let b := d[i]
      if b == 92 then baSigilBodyA cl d f (a + 1) 1 (i + 1)
      else if b == cl then a + 1
      else baSigilBodyA cl d f (a + 1) 0 (i + 1)
    else a

def baCharEsc (d : ByteArray) (i lim : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, j =>
    if j ≥ lim then none
    else
      let c := d.get! j
      if c == 10 then none
      else if c == 39 then some (j - i + 1)
      else baCharEsc d i lim f (j + 1)

def baCharLen (d : ByteArray) (i : Nat) : Option Nat :=
  let n := d.size
  if baAt d (i + 1) == 92 then baCharEsc d i (min n (i + 16)) 14 (i + 2)
  else
    let c := baAt d (i + 1)
    let l := utf8Len c
    if i + 1 + l < n && d.get! (i + 1 + l) == 39 && c != 10 && c != 39 then some (l + 2) else none

def baRawLen (d : ByteArray) (i : Nat) : Option Nat :=
  let p := if baAt d i == 98 then 1 else 0
  if baAt d (i + p) != 114 then none
  else
    let hlen := baTakeEq 35 d (i + p + 1)
    let q := i + p + 1 + hlen
    if baAt d q != 34 then none
    else
      let close := 34 :: List.replicate hlen 35
      match baFindSub close d (q + 1) with
      | some k => some (p + 1 + hlen + 1 + k + 1 + hlen)
      | none => some (d.size - i)

def baCppRawLen (d : ByteArray) (i : Nat) : Option Nat :=
  if baAt d i != 82 || baAt d (i + 1) != 34 then none
  else
    let k := baWhile (fun c => c != 40 && c != 41 && c != 92 && !isWs c && c != 34) d (min 17 (d.size - (i + 2))) (i + 2)
    let dlen := k - (i + 2)
    if dlen > 16 || baAt d k != 40 then none
    else
      let close := [41] ++ (d.extract (i + 2) k).toList ++ [34]
      match baFindSub close d (k + 1) with
      | some m => some (3 + dlen + m + close.length)
      | none => some (d.size - i)

def baSigilLen (d : ByteArray) (i : Nat) : Option Nat :=
  if !isAlpha (baAt d (i + 1)) then none
  else
    let k := baWhile isAlpha d (d.size - (i + 1)) (i + 1)
    let o := baAt d k
    let st := k + 1
    if (o == 34 || o == 39) && baAt d st == o && baAt d (st + 1) == o then
      match baFindSub [o, o, o] d (st + 2) with
      | some m => some (st + 2 + m + 3 - i + baFlagsLen d (st + 5 + m))
      | none => some (d.size - i)
    else if o == 47 || o == 124 || o == 34 || o == 39 || o == 40 || o == 91 || o == 123 || o == 60 then
      let len := baSigilBodyA (sigilClose o) d (d.size - st) 0 0 st
      some (st - i + len + baFlagsLen d (st + len))
    else none

def baEqRange (d : ByteArray) (a b : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => if d.get! (a + k) == d.get! (b + k) then baEqRange d a b k else false

def baHdLoop (d : ByteArray) (i j mlen : Nat) (tabs : Bool) : Nat → Nat → Nat
  | 0, _ => d.size - i
  | f + 1, p =>
    if p ≥ d.size then d.size - i
    else
      let lk := baUntilNl d p
      let ce := if lk > 0 && d.get! (p + lk - 1) == 13 then p + lk - 1 else p + lk
      let cs := if tabs then p + baTakeEq 9 d p else p
      if ce - cs == mlen && baEqRange d cs j mlen then ce - i
      else if p + lk < d.size then baHdLoop d i j mlen tabs f (p + lk + 1) else d.size - i

def baHeredocLen (d : ByteArray) (i : Nat) : Option Nat :=
  let tabs := baAt d (i + 2) == 45
  let j := i + (if tabs then 3 else 2)
  let k := baWhile (fun c => !(c == 10 || c == 13 || c == 32 || c == 9)) d (d.size - j) j
  let mlen := k - j
  if mlen == 0 || baWhile (fun c => c != 39 && c != 34) d mlen j < k then none
  else match baFindSub [10] d k with
    | none => none
    | some q =>
      let st := k + q + 1
      some (baHdLoop d i j mlen tabs (d.size - st + 1) st)

def baHereLoop (cl : Bytes) (d : ByteArray) (i : Nat) : Nat → Nat → Nat
  | 0, _ => d.size - i
  | f + 1, p =>
    if baPre cl d p then p + cl.length - i
    else match baFindSub [10] d p with
      | none => d.size - i
      | some q => baHereLoop cl d i f (p + q + 1)

def baHereLen (op cl : Bytes) (d : ByteArray) (i : Nat) : Option Nat :=
  let j0 := i + op.length
  let j := if baAt d j0 == 13 then j0 + 1 else j0
  if j ≥ d.size || d.get! j != 10 then none
  else some (baHereLoop cl d i (d.size - j + 1) (j + 1))

def baLongClose (lv : Nat) (d : ByteArray) (i st : Nat) : Nat :=
  let close := 93 :: List.replicate lv 61 ++ [93]
  match baFindSub close d st with
  | some k => st - i + k + close.length
  | none => d.size - i

def baDollarTag (d : ByteArray) (i : Nat) : Option Nat :=
  if baAt d (i + 1) == 36 then some 2
  else
    let c := baAt d (i + 1)
    if !(c == 95 || isAlpha c) then none
    else
      let k := baWhile (fun x => x == 95 || isAlpha x || isDigit x) d (d.size - (i + 2)) (i + 2)
      if baAt d k == 36 then some (k - i + 1) else none

def baYamlLoop (base : Nat) (d : ByteArray) : Nat → Nat → Nat
  | 0, p => p
  | f + 1, p =>
    if p ≥ d.size then p
    else
      let k := baUntilNl d p
      let blank := baWhile (fun c => c == 32 || c == 9 || c == 13) d k p ≥ p + k
      if blank || baTakeEq 32 d p > base then
        if p + k < d.size then baYamlLoop base d f (p + k + 1) else d.size
      else p

def baYamlHeader (d : ByteArray) (i : Nat) : Bool :=
  let k1 := baWhile (fun c => c == 43 || c == 45 || isDigit c) d (d.size - (i + 1)) (i + 1)
  let k := baWhile (fun c => c == 32 || c == 9) d (d.size - k1) k1
  if k ≥ d.size then true else let c := d.get! k; c == 10 || c == 13 || c == 35

def baLineOk (sp : Spec) (start bol : Bool) (prev : UInt8) (d : ByteArray) (i : Nat) (p : Bytes) : Bool :=
  baPre p d i
    && (!sp.lineStartOnly || bol)
    && (!(sp.hashWord && p == [35]) || start || isBoundary prev)
    && (!sp.yaml || bol || prev == 32 || prev == 9)
    && (!sp.hashNoBracket || p != [35] || baAt d (i + 1) != 91)
    && (!sp.hsDash || p != [45, 45] || !hsSym (baAt d (i + baTakeEq 45 d i)))

def hasRare (sp : Spec) : Bool :=
  sp.php || sp.tabsRecipe || sp.yaml || sp.heredoc || !sp.here.isEmpty || !sp.chars.isEmpty ||
    !sp.lineStrs.isEmpty || sp.longBracket || !sp.cdata.isEmpty || sp.dollar || sp.url ||
    !sp.escape.isEmpty || sp.rubyDoc || sp.cppRaw || sp.qmark || sp.sigils

def findStrBA (d : ByteArray) (i : Nat) : List StrSpec → Option Tok
  | [] => none
  | s :: rest => if baPre s.op d i then some (mk .lit (s.op.length + baStrBody s d (i + s.op.length))) else findStrBA d i rest

def findBlkBA (d : ByteArray) (i : Nat) : List BlockSpec → Option Tok
  | [] => none
  | bl :: rest => if baPre bl.op d i then some (mk .com (bl.op.length + baBlockBody bl d (i + bl.op.length))) else findBlkBA d i rest

def findLineBA (sp : Spec) (start bol : Bool) (prev : UInt8) (d : ByteArray) (i : Nat) : List Bytes → Option Tok
  | [] => none
  | p :: rest =>
    if baLineOk sp start bol prev d i p then
      some (mk .com (if sp.lineCont then p.length + baContBody d (i + p.length) else baLineEnd d i p.length))
    else findLineBA sp start bol prev d i rest

def findIStrBA (d : ByteArray) (i we wl : Nat) (inW : Bool) (ip : List (Nat × IM)) : List ISpec → Option Tok
  | [] => none
  | is :: rest =>
    if baPre is.op d i && baWordOk d we wl inW is.word then
      let r := baIpLit is.m d (i + is.op.length)
      some { kind := .lit, len := is.op.length + r.1, ip := if r.2 then some ((0, is.m) :: ip) else none }
    else findIStrBA d i we wl inW ip rest

structure ScanSt where
  bol : Bool := true
  recipe : Bool := false
  php : Bool := false
  sig : UInt8 := 0
  we : Nat := 0
  wl : Nat := 0
  inW : Bool := false
  col : Nat := 0
  kc : Option Nat := none
  yblk : Option Nat := none
  ip : List (Nat × IM) := []

def baTokRare1 (sp : Spec) (d : ByteArray) (i : Nat) (b prev : UInt8) (start : Bool) (st : ScanSt) : Option Tok :=
  let n := d.size
  if sp.tabsRecipe && (st.recipe || (b == 9 && (start || prev == 10))) then
    let k := baUntilNl d i
    let e := if k > 0 && d.get! (i + k - 1) == 13 then k - 1 else k
    some { kind := .code, len := if i + k < n then k + 1 else n - i, recipe := e > 0 && d.get! (i + e - 1) == 92 }
  else if sp.yaml && b == 10 && st.yblk.isSome then
    some { kind := .lit, len := baYamlLoop (st.yblk.getD 0) d (n - i) (i + 1) - i, yblk := some none }
  else if sp.php && b == 63 && baAt d (i + 1) == 62 then some { kind := .code, len := 2, php := some false }
  else if sp.heredoc && b == 60 && baAt d (i + 1) == 60 && baAt d (i + 2) != 60 then (baHeredocLen d i).map (mk .lit)
  else match sp.here.findSome? (fun h => if baPre h.1 d i then (baHereLen h.1 h.2 d i).map (mk .lit) else none) with
  | some t => some t
  | none =>
    match sp.chars.find? (baPre · d i) with
    | some p => some (mk .lit (p.length + (if i + p.length < n then 1 else 0)))
    | none =>
      if sp.lineStrs.any (baPre · d i) then some (mk .lit (baUntilNl d i))
      else if sp.longBracket && b == 45 && baAt d (i + 1) == 45 && baAt d (i + 2) == 91 then
        let lv := baTakeEq 61 d (i + 3)
        if baAt d (i + 3 + lv) == 91 then some (mk .com (baLongClose lv d i (i + 4 + lv))) else none
      else if sp.longBracket && b == 91 then
        let lv := baTakeEq 61 d (i + 1)
        if baAt d (i + 1 + lv) == 91 then some (mk .lit (baLongClose lv d i (i + 2 + lv))) else none
      else match sp.cdata.find? (fun cd => baPre cd.1 d i) with
      | some cd => some (mk .lit (match baFindSub cd.2 d (i + cd.1.length) with | some k => cd.1.length + k + cd.2.length | none => n - i))
      | none =>
        if sp.dollar && b == 36 then
          (baDollarTag d i).map (fun te => mk .lit (match baFindSub (d.extract i (i + te)).toList d (i + te) with | some k => te + k + te | none => n - i))
        else if sp.url && (b == 85 || b == 117) && lower (baAt d (i + 1)) == 114 && lower (baAt d (i + 2)) == 108 && baAt d (i + 3) == 40 then
          some (mk .lit (3 + baParensA d (n - (i + 3)) 0 0 0 0 (i + 3)))
        else if !sp.escape.isEmpty && baPre sp.escape d i then some (mk .lit (sp.escape.length + 1))
        else if sp.rubyDoc && b == 61 && (start || prev == 10) && baPre [61, 98, 101, 103, 105, 110] d i then
          some (mk .com (match baFindSub [10, 61, 101, 110, 100] d i with | some k => k + 1 + baUntilNl d (i + k + 1) | none => n - i))
        else none

def baTokRare2 (sp : Spec) (d : ByteArray) (i : Nat) (b prev : UInt8) : Option Tok :=
  if sp.cppRaw && b == 82 && !isIdent prev then (baCppRawLen d i).map (mk .lit)
  else if sp.qmark && b == 63 && !isIdent prev && i + 1 < d.size then
    some (mk .lit (if baAt d (i + 1) == 92 then min 3 (d.size - i) else 1 + utf8Len (baAt d (i + 1))))
  else if sp.sigils && b == 126 then (baSigilLen d i).map (mk .lit)
  else none

def baTokMid (sp : Spec) (rare : Bool) (d : ByteArray) (i : Nat) (b prev : UInt8) (start : Bool) (st : ScanSt) : Tok :=
  let afterIp : Option Tok :=
    match (if rare then baTokRare2 sp d i b prev else none) with
    | some t => some t
    | none =>
      if sp.istrs.isEmpty then none
      else
        let ib : Option Tok := match st.ip with
          | [] => none
          | (dep, m) :: rest =>
            if b == m.ob then some { kind := .code, len := 1, ip := some ((dep + 1, m) :: rest) }
            else if b == m.cb then
              match dep with
              | 0 =>
                let r := baIpLit m d (i + 1)
                some { kind := .lit, len := 1 + r.1, ip := some (if r.2 then (0, m) :: rest else rest) }
              | dep + 1 => some { kind := .code, len := 1, ip := some ((dep, m) :: rest) }
            else none
        match ib with | some t => some t | none => findIStrBA d i st.we st.wl st.inW st.ip sp.istrs
  match afterIp with
  | some t => t
  | none =>
    let quoteOk := !sp.yaml || st.bol || prev == 32 || prev == 9 || prev == 58 || prev == 91 || prev == 123 || prev == 44 || prev == 45 || prev == 63
    match (if quoteOk || (b != 39 && b != 34) then findStrBA d i sp.strs else none) with
    | some t => t
    | none =>
      match findBlkBA d i sp.blocks with
      | some t => t
      | none =>
        match findLineBA sp start st.bol prev d i sp.line with
        | some t => t
        | none =>
          if sp.regex && b == 47 && baRegexOk d prev st.sig st.we st.wl then
            match baReBodyA d (d.size - (i + 1)) 0 false 0 (i + 1) with | some k => mk .lit (1 + k) | none => mk .code 1
          else if sp.yaml && (b == 124 || b == 62) && (prev == 32 || prev == 58 || prev == 45) && baYamlHeader d i then
            { kind := .code, len := 1, yblk := some (some (st.kc.getD 0)) }
          else mk .code 1

def baTok (sp : Spec) (rare : Bool) (d : ByteArray) (i : Nat) (st : ScanSt) : Tok :=
  let b := d.get! i
  let start := i == 0
  let prev : UInt8 := if start then 0 else d.get! (i - 1)
  if sp.php && !st.php then
    match baFindSub [60, 63] d i with
    | none => mk .lit (d.size - i)
    | some k =>
      let extra := if baPre [112, 104, 112] d (i + k + 2) then 3 else if baAt d (i + k + 2) == 61 then 1 else 0
      { kind := .lit, len := k + 2 + extra, php := some true }
  else if sp.shebang && start && b == 35 && baAt d (i + 1) == 33 && baAt d (i + 2) != 91 then
    mk .lit (baUntilNl d i)
  else
    let r0 : Option Tok :=
      match (if rare then baTokRare1 sp d i b prev start st else none) with
      | some t => some t
      | none =>
        if sp.charLit && b == 39 && (!sp.charIdent || !(isIdent prev || prev == 39 || prev == 46)) then
          (baCharLen d i).map (mk .lit)
        else if sp.rawStr && (b == 114 || b == 98) then
          match (if !isIdent prev then baRawLen d i else none) with
          | some l => some (mk .lit l)
          | none => if !rare && sp.istrs.isEmpty then some (mk .code 1) else none
        else none
    match r0 with | some t => t | none => baTokMid sp rare d i b prev start st

def isSimple (sp : Spec) : Bool :=
  !sp.php && !sp.tabsRecipe && !sp.yaml && !sp.regex && sp.istrs.isEmpty && !sp.lineStartOnly

def emptySt : ScanSt := {}

def scanSimpleLoop (sp : Spec) (hot : ByteArray) (rare : Bool) (d : ByteArray) : Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, _, spans => spans
  | f + 1, i, spans =>
    if i ≥ d.size then spans
    else
      let i := if i > 0 then baFastSkip hot d (d.size - i) i else 0
      if i ≥ d.size then spans
      else
        let tk := baTok sp rare d i emptySt
        let stop := min (i + (if tk.len == 0 then 1 else tk.len)) d.size
        scanSimpleLoop sp hot rare d f stop (if tk.kind == .com then spans.push (i, stop) else spans)

def advByte (st : ScanSt) (j : Nat) (c : UInt8) (isCom isCode needBol needWord : Bool) : ScanSt :=
  let bol' := if needBol then (if c == 10 then true else st.bol && (c == 32 || c == 9 || c == 13)) else st.bol
  let col' := if needBol then (if c == 10 then 0 else st.col + 1) else st.col
  let kc' := if needBol then (if c == 10 then none else if st.kc.isNone && c != 32 && c != 45 then some st.col else st.kc) else st.kc
  if !needWord then { st with bol := bol', col := col', kc := kc' }
  else if isCom || isWs c then { st with bol := bol', col := col', kc := kc', inW := false }
  else if isCode && isIdent c then
    { st with bol := bol', col := col', kc := kc', sig := c, we := j + 1, wl := if st.inW then min (st.wl + 1) 12 else 1, inW := true }
  else { st with bol := bol', col := col', kc := kc', sig := c, wl := 0, inW := false }

def advRange (d : ByteArray) (stop : Nat) (isCom isCode wantMask needBol needWord : Bool) :
    Nat → Nat → ScanSt → Array UInt8 → ScanSt × Array UInt8
  | 0, _, st, cls => (st, cls)
  | f + 1, j, st, cls =>
    if j ≥ stop then (st, cls)
    else
      let cls' := if wantMask && isCode then Arr.aset cls j 1 else cls
      let st' := if needBol || needWord then advByte st j (d.get! j) isCom isCode needBol needWord else st
      advRange d stop isCom isCode wantMask needBol needWord f (j + 1) st' cls'

def scanGenLoop (sp : Spec) (hot : ByteArray) (rare wantMask needBol needWord : Bool) (d : ByteArray) :
    Nat → Nat → ScanSt → Array (Nat × Nat) → Array UInt8 → Array (Nat × Nat) × ByteArray
  | 0, _, _, spans, cls => (spans, ByteArray.mk cls)
  | f + 1, i, st, spans, cls =>
    if i ≥ d.size then (spans, ByteArray.mk cls)
    else
      let b := d.get! i
      if i > 0 && !st.recipe && !(sp.php && !st.php) && hot.get! b.toNat == 0 &&
          (st.ip.isEmpty || (b != 123 && b != 125 && b != 40 && b != 41)) then
        let cls' := if wantMask then Arr.aset cls i 1 else cls
        let st' := if needBol || needWord then advByte st i b false true needBol needWord else st
        scanGenLoop sp hot rare wantMask needBol needWord d f (i + 1) st' spans cls'
      else
        let tk := baTok sp rare d i st
        let st0 := { st with recipe := tk.recipe, php := tk.php.getD st.php, yblk := tk.yblk.getD st.yblk, ip := tk.ip.getD st.ip }
        let stop := min (i + (if tk.len == 0 then 1 else tk.len)) d.size
        let spans' := if !wantMask && tk.kind == .com then spans.push (i, stop) else spans
        let (st', cls') := if wantMask || needBol || needWord then
          advRange d stop (tk.kind == .com) (tk.kind == .code) wantMask needBol needWord (stop - i) i st0 cls
          else (st0, cls)
        scanGenLoop sp hot rare wantMask needBol needWord d f stop st' spans' cls'

def scanCore (sp : Spec) (hot : ByteArray) (rare : Bool) (d : ByteArray) (wantMask : Bool) : Array (Nat × Nat) × ByteArray :=
  if d.size == 0 then (#[], ByteArray.empty)
  else if isSimple sp && !wantMask then (scanSimpleLoop sp hot rare d d.size 0 #[], ByteArray.empty)
  else
    let cls := if wantMask then Arr.arep d.size 0 else #[]
    scanGenLoop sp hot rare wantMask (sp.lineStartOnly || sp.yaml) (sp.regex || sp.istrs.any (·.word != 0)) d d.size 0 {} #[] cls

def scanSpans (sp : Spec) (d : ByteArray) : Array (Nat × Nat) := (scanCore sp (hotTable sp) (hasRare sp) d false).1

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
      match findFrom ld op i with
      | none => out
      | some k =>
        let after := k + op.length
        let nx := baAt ld after
        if !(nx == 62 || nx == 32 || nx == 9 || nx == 10 || nx == 13 || nx == 47) then go f after out
        else
          let j := skipTagEnd d (d.size - after) after 0
          if j ≥ d.size then out
          else match findFrom ld cl (j + 1) with
            | none => out.push (j + 1, d.size)
            | some e => go f (e + cl.length) (out.push (j + 1, e))
  go (d.size + 1) 0 #[]

def nodeOrd (x y : SNode) : Bool :=
  x.s < y.s || (x.s == y.s && (x.e > y.e || (x.e == y.e && (x.doc || !y.doc))))

def dedup (ns : Array SNode) : Array SNode :=
  if ns.size ≤ 1 then ns
  else
    let rec go : List SNode → Nat → Nat → Bool → Array SNode → Array SNode
      | [], _, _, _, out => out
      | n :: rest, ls, le, hl, out =>
        if hl && n.s == ls && n.e == le then go rest ls le true out
        else go rest n.s n.e true (out.push n)
    go (ns.toList.mergeSort nodeOrd) 0 0 false #[]

def mkNodes (d : ByteArray) (base : Nat) (sp : Array (Nat × Nat)) : Array SNode :=
  Arr.amap (fun (s, e) => { s := base + s, e := base + e, text := utf8 (d.extract (base + s) (base + e)) }) sp

def scanDataWith (lang : String) (sp : Spec) (hot : ByteArray) (rare : Bool) (d : ByteArray) : Array SNode := Id.run do
  let mut nodes := mkNodes d 0 (scanCore sp hot rare d false).1
  if lang == "Html" then
    for (a, z) in embedRegions d "script" do nodes := nodes ++ mkNodes d a (scanSpans jsSpec (d.extract a z))
    for (a, z) in embedRegions d "style" do nodes := nodes ++ mkNodes d a (scanSpans cssSpec (d.extract a z))
  if lang == "Python" then
    for n in Python.docNodes d do
      nodes := nodes.push { s := n.s, e := n.e, text := utf8 (d.extract n.s n.e), doc := true, rep := n.rep }
  return dedup nodes

def scanData (lang : String) (d : ByteArray) : Array SNode :=
  let sp := specOf lang
  scanDataWith lang sp (hotTable sp) (hasRare sp) d

def isIdentB (b : UInt8) : Bool := Core.isIdent b || b == 36

def jsxOpenAt (d : ByteArray) (k : Nat) : Bool :=
  let nx := baAt d (k + 1)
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
        if Rewrite.isSp x then jsxLookBack d mask ends f k' first
        else if first && x == 61 then
          let j := k' > 0 && isIdentB (d.get! (k' - 1)) && (tagStart d mask (k' - 1)).isSome
          (j, j)
        else if x == 62 then (!(k' > 0 && d.get! (k' - 1) == 61) && (tagStart d mask k').isSome, false)
        else if x == 125 then (ends.contains (k' + 1), false)
        else if x == 123 || x == 60 || x == 59 || x == 40 || x == 41 || x == 44 || x == 63 || x == 58 || x == 61 then (false, false)
        else jsxLookBack d mask ends f k' false

def jsxContainers (d : ByteArray) (spec : Core.Spec) : Array (Nat × Nat) × Array (Nat × Nat) :=
  let mask := (scanCore spec (hotTable spec) (hasRare spec) d true).2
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

def codeBrackets (spec : Core.Spec) (d : ByteArray) (braces : Bool) : ByteArray :=
  let mask := (scanCore spec (hotTable spec) (hasRare spec) d true).2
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

def toRw (n : SNode) : Rewrite.Node := { s := n.s, e := n.e, rep := n.rep, keep := isKeep n.text, doc := n.doc }

end Cleanker.Scan

import Cleanker.Arr

namespace Cleanker.Core

abbrev Bytes := List UInt8

def pre : Bytes → Bytes → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && pre as bs

def untilNl : Bytes → Nat
  | [] => 0
  | b :: t => if b == 10 then 0 else untilNl t + 1

def findSub (p : Bytes) : Bytes → Option Nat
  | [] => if p.isEmpty then some 0 else none
  | b :: t => if pre p (b :: t) then some 0 else (findSub p t).map (· + 1)

def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13

def isAlpha (b : UInt8) : Bool := (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122)

def isDigit (b : UInt8) : Bool := b ≥ 48 && b ≤ 57

def isIdent (b : UInt8) : Bool := isAlpha b || isDigit b || b == 95 || b ≥ 128

def at? (xs : Bytes) (i : Nat) : UInt8 := (xs.drop i).head?.getD 0

structure StrSpec where
  op : Bytes
  cl : Bytes
  esc : Bytes := []
  dbl : Bool := false
  multi : Bool := false

structure BlockSpec where
  op : Bytes
  cl : Bytes
  nested : Bool := false

structure IM where
  cl : Bytes
  esc : Bool := true
  lits : List (Bytes × Nat) := []
  opens : List (Bytes × Nat) := []
  ob : UInt8 := 123
  cb : UInt8 := 125
  multi : Bool := true

structure ISpec where
  op : Bytes
  m : IM
  word : Nat := 0

structure Spec where
  line : List Bytes := []
  blocks : List BlockSpec := []
  strs : List StrSpec := []
  chars : List Bytes := []
  lineStrs : List Bytes := []
  escape : Bytes := []
  here : List (Bytes × Bytes) := []
  heredoc : Bool := false
  longBracket : Bool := false
  cdata : List (Bytes × Bytes) := []
  dollar : Bool := false
  url : Bool := false
  tabsRecipe : Bool := false
  lineStartOnly : Bool := false
  hashWord : Bool := false
  shebang : Bool := true
  charLit : Bool := false
  charIdent : Bool := false
  rawStr : Bool := false
  cppRaw : Bool := false
  lineCont : Bool := false
  regex : Bool := false
  hsDash : Bool := false
  yaml : Bool := false
  php : Bool := false
  qmark : Bool := false
  sigils : Bool := false
  rubyDoc : Bool := false
  hashNoBracket : Bool := false
  istrs : List ISpec := []

inductive Kind where
  | code
  | lit
  | com
  deriving DecidableEq, Inhabited

inductive Cls where
  | code
  | lit
  | cs
  | cb
  deriving DecidableEq, Inhabited

structure Ctx where
  start : Bool := true
  prev : UInt8 := 0
  bol : Bool := true
  recipe : Bool := false
  sig : UInt8 := 0
  word : Bytes := []
  inWord : Bool := false
  php : Bool := false
  yblk : Option Nat := none
  col : Nat := 0
  kc : Option Nat := none
  ip : List (Nat × IM) := []

structure Tok where
  kind : Kind
  len : Nat
  recipe : Bool := false
  php : Option Bool := none
  yblk : Option (Option Nat) := none
  ip : Option (List (Nat × IM)) := none

def strBody (sp : StrSpec) : Nat → Bytes → Nat
  | _, [] => 0
  | k + 1, _ :: t => strBody sp k t + 1
  | 0, b :: t =>
    if !sp.multi && (b == 10 || b == 13) then 0
    else if !sp.esc.isEmpty && pre sp.esc (b :: t) then strBody sp sp.esc.length t + 1
    else if pre sp.cl (b :: t) then
      if sp.dbl && pre sp.cl ((b :: t).drop sp.cl.length) then
        strBody sp (2 * sp.cl.length - 1) t + 1
      else match sp.cl with
        | [x, y, z] => if x == y && y == z then (b :: t).takeWhile (· == x) |>.length else 3
        | _ => sp.cl.length
    else strBody sp 0 t + 1

def blockBody (bs : BlockSpec) : Nat → Nat → Bytes → Nat
  | _, _, [] => 0
  | k + 1, d, _ :: t => blockBody bs k d t + 1
  | 0, d, b :: t =>
    if bs.nested && pre bs.op (b :: t) then blockBody bs (bs.op.length - 1) (d + 1) t + 1
    else if pre bs.cl (b :: t) then
      if d ≤ 1 then bs.cl.length else blockBody bs (bs.cl.length - 1) (d - 1) t + 1
    else blockBody bs 0 d t + 1

def lineEnd (p : Nat) (xs : Bytes) : Nat :=
  let rest := xs.drop p
  let k := untilNl rest
  if k < rest.length && k > 0 && at? rest (k - 1) == 13 then p + k - 1 else p + k

def contBody : Nat → Bytes → Nat
  | _, [] => 0
  | k + 1, _ :: t => contBody k t + 1
  | 0, b :: t =>
    if b == 10 then 0
    else if b == 92 then
      (match t with
        | 13 :: 10 :: _ => contBody 2 t + 1
        | _ => contBody 1 t + 1)
    else contBody 0 t + 1

def splitLine : Bytes → Bytes × Option Bytes
  | [] => ([], none)
  | b :: t => if b == 10 then ([], some t) else
    let r := splitLine t
    (b :: r.1, r.2)

def dropCr (l : Bytes) : Bytes := if l.getLast? == some 13 then l.dropLast else l

def lstripTabs : Bytes → Bytes
  | 9 :: t => lstripTabs t
  | l => l

def hdFind (marker : Bytes) (tabs : Bool) : Nat → Nat → Bytes → Nat
  | 0, pos, rest => pos + rest.length
  | f + 1, pos, rest =>
    let sl := splitLine rest
    let content := dropCr sl.1
    let cand := if tabs then lstripTabs content else content
    if cand == marker then pos + content.length
    else match sl.2 with
      | none => pos + rest.length
      | some r => hdFind marker tabs f (pos + sl.1.length + 1) r

def heredocLen (xs : Bytes) : Option Nat :=
  let tabs := at? xs 2 == 45
  let j := if tabs then 3 else 2
  let m := (xs.drop j).takeWhile (fun c => !(c == 10 || c == 13 || c == 32 || c == 9))
  let k := j + m.length
  if m.isEmpty || m.any (fun c => c == 39 || c == 34) then none
  else match findSub [10] (xs.drop k) with
    | none => none
    | some q =>
      let line := k + q + 1
      let rest := xs.drop line
      some (hdFind m tabs (rest.length + 1) line rest)

def hereFind (cl : Bytes) : Nat → Nat → Bytes → Nat
  | 0, pos, rest => pos + rest.length
  | f + 1, pos, rest =>
    if pre cl rest then pos + cl.length
    else match findSub [10] rest with
      | none => pos + rest.length
      | some q => hereFind cl f (pos + q + 1) (rest.drop (q + 1))

def hereLen (op cl : Bytes) (xs : Bytes) : Option Nat :=
  let j0 := op.length
  let j := if at? xs j0 == 13 then j0 + 1 else j0
  if (xs.drop j).head? != some 10 then none
  else
    let rest := xs.drop (j + 1)
    some (hereFind cl (rest.length + 1) (j + 1) rest)

def eqRun : Bytes → Nat
  | 61 :: t => eqRun t + 1
  | _ => 0

def longOpen : Bytes → Option (Nat × Nat)
  | 91 :: t =>
    let lv := eqRun t
    if (t.drop lv).head? == some 91 then some (lv, lv + 2) else none
  | _ => none

def longClose (lv : Nat) (xs : Bytes) (start : Nat) : Nat :=
  let close := [93] ++ List.replicate lv 61 ++ [93]
  match findSub close (xs.drop start) with
  | some k => start + k + close.length
  | none => xs.length

def dollarTag : Bytes → Option Nat
  | 36 :: 36 :: _ => some 2
  | 36 :: c :: t =>
    if c == 95 || isAlpha c then
      let w := t.takeWhile (fun x => x == 95 || isAlpha x || isDigit x)
      if (t.drop w.length).head? == some 36 then some (w.length + 3) else none
    else none
  | _ => none

def parens : UInt8 → Nat → Nat → Bytes → Nat
  | _, _, _, [] => 0
  | q, k + 1, d, _ :: t => parens q k d t + 1
  | q, 0, d, b :: t =>
    if q != 0 then
      if b == q then parens 0 0 d t + 1
      else if b == 92 then parens q 1 d t + 1
      else parens q 0 d t + 1
    else if b == 34 || b == 39 then parens b 0 d t + 1
    else if b == 40 then parens 0 0 (d + 1) t + 1
    else if b == 41 then (if d ≤ 1 then 1 else parens 0 0 (d - 1) t + 1)
    else parens 0 0 d t + 1

def lower (b : UInt8) : UInt8 := if b ≥ 65 && b ≤ 90 then b + 32 else b

def utf8Len (b : UInt8) : Nat :=
  if b < 128 then 1 else if b < 224 then 2 else if b < 240 then 3 else 4

def charLen (xs : Bytes) : Option Nat :=
  if at? xs 1 == 92 then
    let win := (xs.drop 2).take 14
    match findSub [39] win with
    | some k => if (xs.take (k + 2)).contains 10 then none else some (k + 3)
    | none => none
  else
    let c := at? xs 1
    let l := utf8Len c
    if (xs.drop 1).length > l && at? xs (1 + l) == 39 && c != 10 && c != 39 then some (l + 2) else none

def rawLen (xs : Bytes) : Option Nat :=
  let p := if at? xs 0 == 98 then 1 else 0
  if at? xs p != 114 then none
  else
    let hs := (xs.drop (p + 1)).takeWhile (· == 35)
    let q := p + 1 + hs.length
    if at? xs q != 34 then none
    else
      let close := [34] ++ hs
      match findSub close (xs.drop (q + 1)) with
      | some k => some (q + 1 + k + close.length)
      | none => some xs.length

def cppRawLen (xs : Bytes) : Option Nat :=
  if at? xs 0 != 82 || at? xs 1 != 34 then none
  else
    let d := (xs.drop 2).takeWhile (fun c => c != 40 && c != 41 && c != 92 && !isWs c && c != 34)
    if d.length > 16 || at? xs (2 + d.length) != 40 then none
    else
      let close := [41] ++ d ++ [34]
      let st := 3 + d.length
      match findSub close (xs.drop st) with
      | some k => some (st + k + close.length)
      | none => some xs.length

def flagsLen : Bytes → Nat
  | b :: t => if isAlpha b then flagsLen t + 1 else 0
  | [] => 0

def reBody : Bool → Nat → Bytes → Option Nat
  | _, _, [] => none
  | c, k + 1, _ :: t => (reBody c k t).map (· + 1)
  | c, 0, b :: t =>
    if b == 10 || b == 13 then none
    else if b == 92 then (reBody c 1 t).map (· + 1)
    else if c then (if b == 93 then (reBody false 0 t).map (· + 1) else (reBody true 0 t).map (· + 1))
    else if b == 91 then (reBody true 0 t).map (· + 1)
    else if b == 47 then some (1 + flagsLen t)
    else (reBody false 0 t).map (· + 1)

def bump (r : Nat × Bool) : Nat × Bool := (r.1 + 1, r.2)

def ipLit (m : IM) : Nat → Bytes → Nat × Bool
  | _, [] => (0, false)
  | k + 1, _ :: t => bump (ipLit m k t)
  | 0, b :: t =>
    match m.lits.find? (fun l => pre l.1 (b :: t)) with
    | some l => bump (ipLit m (l.1.length - 1 + l.2) t)
    | none =>
      match m.opens.find? (fun o => pre o.1 (b :: t)) with
      | some o => (o.2, true)
      | none =>
        if m.esc && b == 92 then bump (ipLit m 1 t)
        else if pre m.cl (b :: t) then (m.cl.length, false)
        else if !m.multi && b == 10 then (0, false)
        else bump (ipLit m 0 t)

def hsSym (b : UInt8) : Bool := [33, 35, 36, 37, 38, 42, 43, 46, 47, 60, 61, 62, 63, 64, 92, 94, 124, 126, 58].contains b

def sigilClose (o : UInt8) : UInt8 :=
  if o == 40 then 41 else if o == 91 then 93 else if o == 123 then 125 else if o == 60 then 62 else o

def sigilBody (cl : UInt8) : Nat → Bytes → Nat
  | _, [] => 0
  | k + 1, _ :: t => sigilBody cl k t + 1
  | 0, b :: t => if b == 92 then sigilBody cl 1 t + 1 else if b == cl then 1 else sigilBody cl 0 t + 1

def sigilLen (xs : Bytes) : Option Nat :=
  let l := at? xs 1
  if !isAlpha l then none
  else
    let letters := (xs.drop 1).takeWhile isAlpha
    let o := at? xs (1 + letters.length)
    let st := 2 + letters.length
    if (o == 34 || o == 39) && at? xs st == o && at? xs (st + 1) == o then
      match findSub [o, o, o] (xs.drop (st + 2)) with
      | some k => some (st + 2 + k + 3 + flagsLen (xs.drop (st + 5 + k)))
      | none => some xs.length
    else if [47, 124, 34, 39, 40, 91, 123, 60].contains o then
      let n := sigilBody (sigilClose o) 0 (xs.drop st)
      some (st + n + flagsLen (xs.drop (st + n)))
    else none

def regexKw : List Bytes :=
  ["return", "typeof", "instanceof", "in", "of", "new", "delete", "void", "throw", "case", "do", "else",
    "yield", "await"].map (fun s => s.toUTF8.toList.reverse)

def regexOk (c : Ctx) : Bool :=
  c.prev != 60 && (c.sig == 0 || [40, 44, 61, 58, 91, 33, 38, 124, 63, 123, 125, 59, 43, 45, 42, 37, 60, 62, 126, 94].contains c.sig
    || (isIdent c.sig && regexKw.contains c.word))

def yamlInd : Bytes → Nat
  | 32 :: t => yamlInd t + 1
  | _ => 0

def yamlBlockEnd (base : Nat) : Nat → Nat → Bytes → Nat
  | 0, pos, rest => pos + rest.length
  | f + 1, pos, rest =>
    let sl := splitLine rest
    let blank := sl.1.all (fun c => c == 32 || c == 9 || c == 13)
    if blank || yamlInd sl.1 > base then
      match sl.2 with
      | none => pos + rest.length
      | some r => yamlBlockEnd base f (pos + sl.1.length + 1) r
    else pos

def yamlHeader (xs : Bytes) : Bool :=
  let r := (xs.drop 1).takeWhile (fun c => c == 43 || c == 45 || isDigit c)
  let s := (xs.drop (1 + r.length)).dropWhile (fun c => c == 32 || c == 9)
  match s with
  | [] | 10 :: _ | 13 :: _ | 35 :: _ => true
  | _ => false

def hotOf (sp : Spec) : Bytes :=
  let heads (l : List Bytes) := l.filterMap List.head?
  heads sp.line ++ heads (sp.blocks.map (·.op)) ++ heads (sp.strs.map (·.op)) ++ heads sp.chars ++ heads sp.lineStrs
    ++ heads [sp.escape] ++ heads (sp.here.map (·.1)) ++ heads (sp.cdata.map (·.1))
    ++ (if sp.heredoc then [60] else []) ++ (if sp.longBracket then [91, 45] else [])
    ++ (if sp.dollar then [36] else []) ++ (if sp.url then [85, 117] else [])
    ++ (if sp.tabsRecipe then [9] else []) ++ (if sp.charLit then [39] else [])
    ++ (if sp.rawStr then [114, 98] else []) ++ (if sp.cppRaw then [82] else [])
    ++ heads (sp.istrs.map (·.op)) ++ (if sp.regex then [47] else [])
    ++ (if sp.yaml then [124, 62, 10] else []) ++ (if sp.php then [63] else [])
    ++ (if sp.qmark then [63] else []) ++ (if sp.sigils then [126] else [])
    ++ (if sp.rubyDoc then [61] else [])

def mk (k : Kind) (n : Nat) : Tok := { kind := k, len := n }

def ipTok (c : Ctx) (m : IM) (n : Nat) (r : Nat × Bool) : Tok :=
  { kind := .lit, len := n + r.1, ip := if r.2 then some ((0, m) :: c.ip) else none }

def pyPrefix (w : Bytes) : Bool :=
  w.length ≤ 2 && w.all (fun x => x == 102 || x == 70 || x == 114 || x == 82) && w.any (fun x => x == 102 || x == 70)

def wordOk (c : Ctx) : Nat → Bool
  | 1 => c.inWord && pyPrefix c.word
  | 2 => c.inWord
  | 3 => !(c.inWord && c.word == [114])
  | _ => true

def firstIStr (sp : Spec) (c : Ctx) (xs : Bytes) : Option Tok :=
  (sp.istrs.find? (fun i => pre i.op xs && wordOk c i.word)).map (fun i =>
    ipTok c i.m i.op.length (ipLit i.m 0 (xs.drop i.op.length)))

def ipBrace (c : Ctx) (b : UInt8) (t : Bytes) : Option Tok :=
  match c.ip with
  | [] => none
  | (d, m) :: rest =>
    if b == m.ob then some { kind := .code, len := 1, ip := some ((d + 1, m) :: rest) }
    else if b == m.cb then
      match d with
      | 0 =>
        let r := ipLit m 0 t
        some { kind := .lit, len := 1 + r.1, ip := some (if r.2 then (0, m) :: rest else rest) }
      | d + 1 => some { kind := .code, len := 1, ip := some ((d, m) :: rest) }
    else none

def firstStr (sp : Spec) (c : Ctx) (xs : Bytes) : Option Tok :=
  let quoteOk := !sp.yaml || c.bol || [32, 9, 58, 91, 123, 44, 45, 63].contains c.prev
  if !quoteOk && (at? xs 0 == 39 || at? xs 0 == 34) then none
  else (sp.strs.find? (fun s => pre s.op xs)).map (fun s => mk .lit (s.op.length + strBody s 0 (xs.drop s.op.length)))

def firstBlock (sp : Spec) (xs : Bytes) : Option Tok :=
  (sp.blocks.find? (fun b => pre b.op xs)).map (fun b => mk .com (b.op.length + blockBody b 0 1 (xs.drop b.op.length)))

def boundary : Bytes := [32, 9, 13, 10, 59, 124, 38, 40, 41, 60, 62, 96]

def lineOk (sp : Spec) (c : Ctx) (xs p : Bytes) : Bool :=
  pre p xs
    && (!sp.lineStartOnly || c.bol)
    && (!(sp.hashWord && p == [35]) || c.start || boundary.contains c.prev)
    && (!sp.yaml || c.bol || c.prev == 32 || c.prev == 9)
    && (!sp.hashNoBracket || p != [35] || at? xs 1 != 91)
    && (!sp.hsDash || p != [45, 45] || !hsSym (at? xs ((xs.takeWhile (· == 45)).length)))

def firstLine (sp : Spec) (c : Ctx) (xs : Bytes) : Option Tok :=
  (sp.line.find? (lineOk sp c xs)).map fun p =>
    if sp.lineCont then mk .com (p.length + contBody 0 (xs.drop p.length)) else mk .com (lineEnd p.length xs)

def lineRest (xs : Bytes) : Nat := untilNl xs

def recipeTok (xs : Bytes) : Tok :=
  let k := untilNl xs
  let l' := dropCr (xs.take k)
  let cont := !l'.isEmpty && l'.getLast? == some 92
  { kind := .code, len := if k < xs.length then k + 1 else xs.length, recipe := cont }

def phpOpen (xs : Bytes) : Tok :=
  match findSub [60, 63] xs with
  | none => mk .lit xs.length
  | some k =>
    let after := xs.drop (k + 2)
    let extra := if pre "php".toUTF8.toList after then 3 else if pre [61] after then 1 else 0
    { kind := .lit, len := k + 2 + extra, php := some true }

def opt (b : Bool) (t : Unit → Option Tok) : Option Tok := if b then t () else none

def tokenAt (sp : Spec) (c : Ctx) (xs : Bytes) : Tok :=
  let b := at? xs 0
  let r : Option Tok :=
    opt (sp.php && !c.php) (fun _ => some (phpOpen xs))
    <|> opt (sp.shebang && c.start && b == 35 && at? xs 1 == 33 && at? xs 2 != 91) (fun _ => some (mk .lit (lineRest xs)))
    <|> opt (sp.tabsRecipe && (c.recipe || (b == 9 && (c.start || c.prev == 10)))) (fun _ => some (recipeTok xs))
    <|> opt (sp.yaml && b == 10 && c.yblk.isSome) (fun _ =>
          let rest := xs.drop 1
          some { kind := .lit, len := yamlBlockEnd (c.yblk.getD 0) (rest.length + 1) 1 rest, yblk := some none })
    <|> opt (sp.php && b == 63 && at? xs 1 == 62) (fun _ => some { kind := .code, len := 2, php := some false })
    <|> opt (sp.heredoc && b == 60 && at? xs 1 == 60 && at? xs 2 != 60) (fun _ => (heredocLen xs).map (mk .lit))
    <|> (sp.here.find? (fun h => pre h.1 xs && (hereLen h.1 h.2 xs).isSome)).bind (fun h => (hereLen h.1 h.2 xs).map (mk .lit))
    <|> (sp.chars.find? (fun p => pre p xs)).map (fun p => mk .lit (p.length + (if xs.length > p.length then 1 else 0)))
    <|> (sp.lineStrs.find? (fun p => pre p xs)).map (fun _ => mk .lit (lineRest xs))
    <|> opt (sp.longBracket && b == 45 && at? xs 1 == 45) (fun _ =>
          (longOpen (xs.drop 2)).map (fun lb => mk .com (longClose lb.1 xs (2 + lb.2))))
    <|> opt (sp.longBracket && b == 91) (fun _ => (longOpen xs).map (fun lb => mk .lit (longClose lb.1 xs lb.2)))
    <|> (sp.cdata.find? (fun cd => pre cd.1 xs)).map (fun cd =>
          match findSub cd.2 (xs.drop cd.1.length) with
          | some k => mk .lit (cd.1.length + k + cd.2.length)
          | none => mk .lit xs.length)
    <|> opt (sp.dollar && b == 36) (fun _ => (dollarTag xs).map (fun te =>
          match findSub (xs.take te) (xs.drop te) with
          | some k => mk .lit (te + k + te)
          | none => mk .lit xs.length))
    <|> opt (sp.url && (b == 85 || b == 117) && (xs.take 4).map lower == [117, 114, 108, 40]) (fun _ =>
          some (mk .lit (3 + parens 0 0 0 (xs.drop 3))))
    <|> opt (!sp.escape.isEmpty && pre sp.escape xs) (fun _ => some (mk .lit (sp.escape.length + 1)))
    <|> opt (sp.rubyDoc && b == 61 && (c.start || c.prev == 10) && pre "=begin".toUTF8.toList xs) (fun _ =>
          match findSub "\n=end".toUTF8.toList xs with
          | some k => some (mk .com (k + 1 + lineRest (xs.drop (k + 1))))
          | none => some (mk .com xs.length))
    <|> opt (sp.charLit && b == 39 && (!sp.charIdent || !(isIdent c.prev || c.prev == 39 || c.prev == 46)))
          (fun _ => (charLen xs).map (mk .lit))
    <|> opt (sp.rawStr && (b == 114 || b == 98) && !isIdent c.prev) (fun _ => (rawLen xs).map (mk .lit))
    <|> opt (sp.cppRaw && b == 82 && !isIdent c.prev) (fun _ => (cppRawLen xs).map (mk .lit))
    <|> opt (sp.qmark && b == 63 && !isIdent c.prev && xs.length > 1) (fun _ =>
          some (mk .lit (if at? xs 1 == 92 then min 3 xs.length else 1 + utf8Len (at? xs 1))))
    <|> opt (sp.sigils && b == 126) (fun _ => (sigilLen xs).map (mk .lit))
    <|> opt (!sp.istrs.isEmpty) (fun _ => ipBrace c b (xs.drop 1) <|> firstIStr sp c xs)
    <|> firstStr sp c xs
    <|> firstBlock sp xs
    <|> firstLine sp c xs
    <|> opt (sp.regex && b == 47 && regexOk c) (fun _ => (reBody false 0 (xs.drop 1)).map (fun n => mk .lit (1 + n)))
    <|> opt (sp.yaml && (b == 124 || b == 62) && (c.prev == 32 || c.prev == 58 || c.prev == 45) && yamlHeader xs)
          (fun _ => some { kind := .code, len := 1, yblk := some (some (c.kc.getD 0)) })
  r.getD (mk .code 1)

def Ctx.adv (c : Ctx) (b : UInt8) (k : Kind) : Ctx :=
  let nl := b == 10
  let ws := b == 32 || b == 9 || b == 13 || nl
  let isCom := k == .com
  { c with
    start := false
    prev := b
    bol := if nl then true else c.bol && (b == 32 || b == 9 || b == 13)
    sig := if isCom || ws then c.sig else b
    word := if isCom || ws then c.word else if k == .code && isIdent b then (if c.inWord then (b :: c.word).take 12 else [b]) else []
    inWord := !isCom && !ws && k == .code && isIdent b
    col := if nl then 0 else c.col + 1
    kc := if nl then none else if c.kc.isNone && b != 32 && b != 45 then some c.col else c.kc }

def Ctx.setTok (c : Ctx) (t : Tok) : Ctx :=
  { c with recipe := t.recipe, php := t.php.getD c.php, yblk := t.yblk.getD c.yblk, ip := t.ip.getD c.ip }

def headCls : Kind → Cls
  | .code => .code
  | .lit => .lit
  | .com => .cs

def bodyCls : Kind → Cls
  | .code => .code
  | .lit => .lit
  | .com => .cb

def fast (sp : Spec) (hot : Bytes) (c : Ctx) (b : UInt8) : Bool :=
  !c.start && !c.recipe && !(sp.php && !c.php) && !hot.contains b && (c.ip.isEmpty || (b != 123 && b != 125 && b != 40 && b != 41))

def run (sp : Spec) (hot : Bytes) : Ctx → Nat → Kind → Bytes → List Cls
  | _, _, _, [] => []
  | c, n + 1, k, b :: t => bodyCls k :: run sp hot (c.adv b k) n k t
  | c, 0, _, b :: t =>
    if fast sp hot c b then .code :: run sp hot (c.adv b .code) 0 .code t
    else
      let tk := tokenAt sp c (b :: t)
      headCls tk.kind :: run sp hot ((c.setTok tk).adv b tk.kind) (tk.len - 1) tk.kind t

def classify (sp : Spec) (s : Bytes) : List Cls := run sp (hotOf sp) {} 0 .code s

def isCom : Cls → Bool
  | .cs | .cb => true
  | _ => false

def hasCom (cs : List Cls) : Bool := cs.any isCom

def strip1 : Bytes → List Cls → Bytes
  | b :: t, c :: cs =>
    match c with
    | .cs => match cs with
      | .cb :: _ => 32 :: strip1 t cs
      | _ => strip1 t cs
    | .cb => strip1 t cs
    | _ => b :: strip1 t cs
  | _, _ => []

def countCs : List Cls → Nat
  | [] => 0
  | .cs :: t => countCs t + 1
  | _ :: t => countCs t

theorem run_length (sp : Spec) (hot : Bytes) (c : Ctx) (n : Nat) (k : Kind) (s : Bytes) :
    (run sp hot c n k s).length = s.length := by
  induction s generalizing c n k with
  | nil => simp [run]
  | cons b t ih =>
    cases n with
    | succ n => simp [run, ih]
    | zero => simp only [run]; split <;> simp [ih]

theorem classify_length (sp : Spec) (s : Bytes) : (classify sp s).length = s.length :=
  run_length sp _ _ _ _ s

def countCb : List Cls → Nat
  | [] => 0
  | .cb :: t => countCb t + 1
  | _ :: t => countCb t

theorem strip1_le : ∀ (s : Bytes) (cs : List Cls), cs.length = s.length →
    (strip1 s cs).length + countCs cs ≤ s.length ∧ (strip1 s cs).length + countCb cs ≤ s.length
  | [], [], _ => by simp [strip1, countCs, countCb]
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | _ :: t, .cs :: cs, h =>
    match cs, t, h with
    | [], [], _ => by simp [strip1, countCs, countCb]
    | [], _ :: _, h | _ :: _, [], h => by simp at h
    | .cb :: rest, _ :: t2, h => by
      have := strip1_le t2 rest (by simpa using h)
      simp only [strip1, countCs, countCb, List.length_cons] at this ⊢; omega
    | .cs :: rest, b :: t2, h => by
      have := strip1_le (b :: t2) (.cs :: rest) (by simpa using h)
      simp only [strip1, countCs, countCb, List.length_cons] at this ⊢; omega
    | .code :: rest, b :: t2, h => by
      have := strip1_le (b :: t2) (.code :: rest) (by simpa using h)
      simp only [strip1, countCs, countCb, List.length_cons] at this ⊢; omega
    | .lit :: rest, b :: t2, h => by
      have := strip1_le (b :: t2) (.lit :: rest) (by simpa using h)
      simp only [strip1, countCs, countCb, List.length_cons] at this ⊢; omega
  | _ :: t, .cb :: rest, h | _ :: t, .code :: rest, h | _ :: t, .lit :: rest, h => by
    have := strip1_le t rest (by simpa using h)
    simp only [strip1, countCs, countCb, List.length_cons] at this ⊢; omega

theorem count_pos : ∀ cs : List Cls, hasCom cs = true → 0 < countCs cs + countCb cs
  | [], h => by simp [hasCom] at h
  | .cs :: _, _ => by simp only [countCs]; omega
  | .cb :: _, _ => by simp only [countCb]; omega
  | .code :: t, h | .lit :: t, h => by
    have := count_pos t (by simpa [hasCom, isCom] using h)
    simpa [countCs, countCb] using this

theorem strip1_lt (sp : Spec) (s : Bytes) (h : hasCom (classify sp s) = true) :
    (strip1 s (classify sp s)).length < s.length := by
  have hl := strip1_le s (classify sp s) (classify_length sp s)
  have := count_pos _ h
  omega

def stripComments (sp : Spec) (s : Bytes) : Bytes :=
  if hasCom (classify sp s) = true then stripComments sp (strip1 s (classify sp s)) else s
termination_by s.length
decreasing_by exact strip1_lt sp s ‹_›

def baAt (d : ByteArray) (i : Nat) : UInt8 :=
  if h : i < d.size then d[i] else 0

def baPre : Bytes → ByteArray → Nat → Bool
  | [], _, _ => true
  | c :: cs, d, i => if h : i < d.size then if d[i] == c then baPre cs d (i + 1) else false else false

def baTakeEqA (x : UInt8) (d : ByteArray) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, i => if h : i < d.size then if d[i] == x then baTakeEqA x d f (a + 1) (i + 1) else a else a

def baTakeEq (x : UInt8) (d : ByteArray) (i : Nat) : Nat := baTakeEqA x d (d.size - i) 0 i

def baUntilNlA (d : ByteArray) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, i => if h : i < d.size then if d[i] == 10 then a else baUntilNlA d f (a + 1) (i + 1) else a

def baUntilNl (d : ByteArray) (i : Nat) : Nat := baUntilNlA d (d.size - i) 0 i

def baFindSubA (p : Bytes) (d : ByteArray) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, a, i =>
    if i ≥ d.size then if p.isEmpty then some a else none
    else if baPre p d i then some a
    else baFindSubA p d f (a + 1) (i + 1)

def baFindSub (p : Bytes) (d : ByteArray) (i : Nat) : Option Nat := baFindSubA p d (d.size - i + 1) 0 i

def baStrBodyA (sp : StrSpec) (d : ByteArray) : Nat → Nat → Nat → Nat → Nat
  | 0, a, _, _ => a
  | f + 1, a, k + 1, i => if i < d.size then baStrBodyA sp d f (a + 1) k (i + 1) else a
  | f + 1, a, 0, i =>
    if h : i < d.size then
      let b := d[i]
      if !sp.multi && (b == 10 || b == 13) then a
      else if !sp.esc.isEmpty && baPre sp.esc d i then baStrBodyA sp d f (a + 1) sp.esc.length (i + 1)
      else if baPre sp.cl d i then
        if sp.dbl && baPre sp.cl d (i + sp.cl.length) then
          baStrBodyA sp d f (a + 1) (2 * sp.cl.length - 1) (i + 1)
        else a + match sp.cl with
          | [x, y, z] => if x == y && y == z then baTakeEq x d i else 3
          | _ => sp.cl.length
      else baStrBodyA sp d f (a + 1) 0 (i + 1)
    else a

def baStrBody (sp : StrSpec) (d : ByteArray) (i : Nat) : Nat := baStrBodyA sp d (d.size - i) 0 0 i

def baBlockBodyA (bs : BlockSpec) (d : ByteArray) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, a, _, _, _ => a
  | f + 1, a, k + 1, dep, i => if i < d.size then baBlockBodyA bs d f (a + 1) k dep (i + 1) else a
  | f + 1, a, 0, dep, i =>
    if i < d.size then
      if bs.nested && baPre bs.op d i then baBlockBodyA bs d f (a + 1) (bs.op.length - 1) (dep + 1) (i + 1)
      else if baPre bs.cl d i then
        if dep ≤ 1 then a + bs.cl.length else baBlockBodyA bs d f (a + 1) (bs.cl.length - 1) (dep - 1) (i + 1)
      else baBlockBodyA bs d f (a + 1) 0 dep (i + 1)
    else a

def baBlockBody (bs : BlockSpec) (d : ByteArray) (i : Nat) : Nat := baBlockBodyA bs d (d.size - i) 0 0 1 i

def baContBodyA (d : ByteArray) : Nat → Nat → Nat → Nat → Nat
  | 0, a, _, _ => a
  | f + 1, a, k + 1, i => if i < d.size then baContBodyA d f (a + 1) k (i + 1) else a
  | f + 1, a, 0, i =>
    if h : i < d.size then
      let b := d[i]
      if b == 10 then a
      else if b == 92 then
        let sk := if baAt d (i + 1) == 13 && baAt d (i + 2) == 10 then 2 else 1
        baContBodyA d f (a + 1) sk (i + 1)
      else baContBodyA d f (a + 1) 0 (i + 1)
    else a

def baContBody (d : ByteArray) (i : Nat) : Nat := baContBodyA d (d.size - i) 0 0 i

def hotTable (sp : Spec) : ByteArray :=
  ByteArray.mk ((hotOf sp).foldl (fun t b => Arr.aset t b.toNat 1) (Arr.arep 256 0))

def baFastSkip (hot d : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if h : i < d.size then if hot.get! d[i].toNat == 0 then baFastSkip hot d f (i + 1) else i else i

end Cleanker.Core

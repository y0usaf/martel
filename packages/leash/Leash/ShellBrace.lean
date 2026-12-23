import Leash.ShellParse

namespace Leash.ShellBrace

open Leash.ShellAst

def maxSeqLen : Nat := 2147483647

def seqLen (a b step : Int) : Nat := (b - a).natAbs / step.natAbs + 1

def openBraces : List SPart → Nat
  | [] => 0
  | .lit s :: rest => s.toList.count '{' + openBraces rest
  | .param _ _ arg :: rest | .through (.param _ _ arg) :: rest => openBraces arg + openBraces rest
  | .arrElem _ idx _ arg :: rest | .through (.arrElem _ idx _ arg) :: rest => openBraces idx + openBraces arg + openBraces rest
  | .arrLen _ idx :: rest => openBraces idx + openBraces rest
  | .each (.arrElem _ idx _ _) _ arg rep :: rest => openBraces idx + openBraces arg + openBraces rep + openBraces rest
  | .each _ _ arg rep :: rest => openBraces arg + openBraces rep + openBraces rest
  | .substr _ spec :: rest => openBraces spec + openBraces rest
  | _ :: rest => openBraces rest

def isHeldOpen : SPart × Bool → Bool
  | (.lit _, false) => true
  | _ => false

def wordToRawParts : SWord → List (SPart × Bool)
  | [] => []
  | .lit s :: rest =>
    (s.toList.map (fun c => (.lit (String.singleton c), true))) ++ wordToRawParts rest
  | p :: rest => (p, false) :: (List.replicate (openBraces [p]) (.lit "", false) ++ wordToRawParts rest)

def coalesceLits : SWord → SWord
  | [] => []
  | .lit a :: rest =>
    match coalesceLits rest with
    | .lit b :: tl => .lit (a ++ b) :: tl
    | tl => .lit a :: tl
  | p :: rest => p :: coalesceLits rest

def padNum (width : Nat) (n : Int) : String :=
  let neg := n < 0
  let absStr := toString (if neg then -n else n).toNat
  let target := if neg && width > 0 then width - 1 else width
  let pad := if absStr.length < target then String.ofList (List.replicate (target - absStr.length) '0') else ""
  (if neg then "-" else "") ++ pad ++ absStr

def hasLeadingZeroPad (s : String) : Bool :=
  let cs := if s.startsWith "-" then s.toList.drop 1 else s.toList
  cs.length > 1 && cs.head? == some '0'

def parseSignedInt (s : String) : Option Int :=
  if s.isEmpty then none
  else
    let (neg, body) :=
      if s.startsWith "-" then (true, String.ofList (s.toList.drop 1))
      else if s.startsWith "+" then (false, String.ofList (s.toList.drop 1))
      else (false, s)
    if body.isEmpty || !body.toList.all Char.isDigit then none
    else
      match body.toNat? with
      | some n => some (if neg then -(Int.ofNat n) else Int.ofNat n)
      | none => none

def goIntSeq (fuel : Nat) (step b : Int) (padded : Bool) (width : Nat) (cur : Int) (acc : List String) : List String :=
  match fuel with
  | 0 => acc.reverse
  | f + 1 =>
    let done := if step > 0 then cur > b else cur < b
    if done then acc.reverse
    else
      let s := if padded then padNum width cur else toString cur
      goIntSeq f step b padded width (cur + step) (s :: acc)

def goCharSeq (fuel : Nat) (step b : Int) (cur : Int) (acc : List String) : List String :=
  match fuel with
  | 0 => acc.reverse
  | f + 1 =>
    let done := if step > 0 then cur > b else cur < b
    if done then acc.reverse
    else goCharSeq f step b (cur + step) (String.singleton (Char.ofNat cur.toNat) :: acc)

def expandIntSeq (aStr bStr : String) (stepOpt : Option String) : Option (List String) := do
  let a ← parseSignedInt aStr
  let b ← parseSignedInt bStr
  let rawStep ←
    match stepOpt with
    | none => some (if a <= b then (1 : Int) else -1)
    | some ss =>
      match parseSignedInt ss with
      | some 0 => some 1
      | some st => some st
      | none => none
  let step :=
    if a <= b then (if rawStep < 0 then -rawStep else rawStep)
    else (if rawStep > 0 then -rawStep else rawStep)
  if step == 0 || seqLen a b step > maxSeqLen then none
  let padded := hasLeadingZeroPad aStr || hasLeadingZeroPad bStr
  let width := if padded then max aStr.length bStr.length else 0
  some (goIntSeq (seqLen a b step) step b padded width a [])

def expandCharSeq (aStr bStr : String) (stepOpt : Option String) : Option (List String) :=
  match aStr.toList, bStr.toList with
  | [ca], [cb] =>
    if !ca.isAlpha || !cb.isAlpha then none
    else if ca.isUpper != cb.isUpper then none
    else
      let a : Int := Int.ofNat ca.toNat
      let b : Int := Int.ofNat cb.toNat
      let rawStep : Option Int :=
        match stepOpt with
        | none => some (if a <= b then 1 else -1)
        | some ss =>
          match parseSignedInt ss with
          | some 0 => some 1
          | some st => some st
          | none => none
      match rawStep with
      | none => none
      | some rs =>
        let step :=
          if a <= b then (if rs < 0 then -rs else rs)
          else (if rs > 0 then -rs else rs)
        some (goCharSeq (seqLen a b step) step b a [])
  | _, _ => none

def splitDotDotAux (curRev : List Char) (accRev : List (List Char)) : List Char → List (List Char)
  | [] => (curRev.reverse :: accRev).reverse
  | '.' :: '.' :: rest => splitDotDotAux [] (curRev.reverse :: accRev) rest
  | c :: rest => splitDotDotAux (c :: curRev) accRev rest

def splitDotDot (s : String) : List String :=
  (splitDotDotAux [] [] s.toList).map String.ofList

def tryExpandSeq (body : SWord) : Option (List SWord) :=
  match body with
  | [.lit s] =>
    let parts := splitDotDot s
    match parts with
    | [a, b] =>
      match expandIntSeq a b none with
      | some xs => some (xs.map (fun x => [.lit x]))
      | none => (expandCharSeq a b none).map (fun xs => xs.map (fun x => [.lit x]))
    | [a, b, st] =>
      match expandIntSeq a b (some st) with
      | some xs => some (xs.map (fun x => [.lit x]))
      | none => (expandCharSeq a b (some st)).map (fun xs => xs.map (fun x => [.lit x]))
    | _ => none
  | _ => none

def isRawChar (item : SPart × Bool) (c : Char) : Bool :=
  match item with
  | (.lit s, true) => s == String.singleton c
  | _ => false

def scanBraceClose (depth : Nat) (dots : Bool) (curRev : List (SPart × Bool))
    (altsRev : List (List (SPart × Bool))) (hasComma : Bool) :
    List (SPart × Bool) →
    Option (List (List (SPart × Bool)) × Bool × List (SPart × Bool))
  | [] => none
  | y :: ys =>
    if isRawChar y '{' || isHeldOpen y then
      scanBraceClose (depth + 1) dots (y :: curRev) altsRev hasComma ys
    else if isRawChar y '}' then
      if depth == 0 && (hasComma || dots) then
        some ((curRev.reverse :: altsRev).reverse, hasComma, ys)
      else
        scanBraceClose (depth - 1) dots (y :: curRev) altsRev hasComma ys
    else if depth == 0 && isRawChar y ',' then
      scanBraceClose 0 dots [] (curRev.reverse :: altsRev) true ys
    else
      let dots := dots || (depth == 0 && isRawChar y '.' && match ys with
        | a :: b :: _ => isRawChar a '.' && !isRawChar b '}'
        | _ => false)
      scanBraceClose depth dots (y :: curRev) altsRev hasComma ys

def scanBraceOpen (held : Nat) (prefixRev : List (SPart × Bool)) : List (SPart × Bool) →
    Option (List (SPart × Bool) × List (List (SPart × Bool)) × Bool × List (SPart × Bool))
  | [] => none
  | x :: rest =>
    if isHeldOpen x then
      scanBraceOpen (held + 1) (x :: prefixRev) rest
    else if held > 0 then
      scanBraceOpen (if isRawChar x '{' then held + 1 else if isRawChar x '}' then held - 1 else held) (x :: prefixRev) rest
    else if isRawChar x '{' && !(prefixRev.isEmpty && rest.head?.any (isRawChar · '}')) then
      match scanBraceClose 0 false [] [] false rest with
      | some (alts, hasComma, after) =>
        if hasComma then
          some (prefixRev.reverse, alts, true, after)
        else
          match alts with
          | [single] =>
            let sw := coalesceLits (single.map (·.1))
            match tryExpandSeq sw with
            | some _ => some (prefixRev.reverse, [single], false, after)
            | none =>
              if looksSeq (single.flatMap fun | (.lit s, true) => s.toList | (.sq t, _) | (.dq [.lit t], _) => ' ' :: t.toList ++ [' '] | _ => [' ']) then
                some (prefixRev.reverse, [x :: single ++ [(.lit "}", true)]], false, after)
              else scanBraceOpen 0 (x :: prefixRev) rest
          | _ => scanBraceOpen 0 (x :: prefixRev) rest
      | none => scanBraceOpen 0 (x :: prefixRev) rest
    else
      scanBraceOpen 0 (x :: prefixRev) rest
where
  looksSeq (body : List Char) : Bool := kind body != 0 && kind body == kind (last body)
  kind : List Char → Nat
    | [] => 0
    | c :: rest =>
      if c.isDigit || ((c == '+' || c == '-') && rest.head?.any Char.isDigit) then 1
      else if c.isAlpha && rest.headD '.' == '.' then 2 else 0
  last : List Char → List Char
    | '.' :: '.' :: rest => rest
    | _ :: rest => last rest
    | [] => []

def findTopBrace (items : List (SPart × Bool)) :
    Option (List (SPart × Bool) × List (List (SPart × Bool)) × Bool × List (SPart × Bool)) :=
  scanBraceOpen 0 [] items

def hasUnquotedBrace : SWord → Bool
  | [] => false
  | .lit s :: rest => s.toList.contains '{' || hasUnquotedBrace rest
  | .dq ps :: rest => ps.any (fun p => match p with
      | .param _ _ arg | .arrElem _ _ _ arg | .each _ _ arg _ => arg.any fun q => match q with
        | .dq qs => qs.any fun r => match r with | .lit s => s.toList.contains '{' | _ => false
        | _ => false
      | _ => false) || hasUnquotedBrace rest
  | _ :: rest => hasUnquotedBrace rest

def eachWay (alts : SPart → List SPart) (w : SWord) : List SWord :=
  w.foldr (fun p more => (alts p).flatMap fun q => more.map (q :: ·)) [[]]

def requoted (expand : SWord → List SWord) : SWord → List SWord :=
  let quoted := fun (inner : SWord → List SWord) (p : SPart) => match p with
    | .dq ps => (inner ps).map .dq
    | p => [p]
  let arg := eachWay (quoted fun w => if w.any (fun p => match p with | .lit t => t.contains '\\' | _ => false) then [w] else expand w)
  eachWay <| quoted <| eachWay fun p => match p with
    | .param name op w => (arg w).map (.param name op)
    | .arrElem name idx op w => (arg w).map (.arrElem name idx op)
    | .each target op w rep => (arg w).map (.each target op · rep)
    | p => [p]

def expandBraceFuel (fuel : Nat) (w : SWord) : List SWord :=
  if !hasUnquotedBrace w then [w]
  else
    match fuel with
    | 0 => [w]
    | f + 1 =>
      let items := wordToRawParts w
      match findTopBrace items with
      | none => requoted (expandBraceFuel f) w
      | some (pre, alts, isComma, after) =>
        let preW := coalesceLits (pre.map (·.1))
        let afterWords := expandBraceFuel f (coalesceLits (after.map (·.1)))
        let bodyWords : List SWord :=
          if isComma then
            alts.flatMap (fun alt => expandBraceFuel f (coalesceLits (alt.map (·.1))))
          else
            match alts with
            | [single] => (tryExpandSeq (coalesceLits (single.map (·.1)))).getD [coalesceLits (single.map (·.1))]
            | _ => []
        (requoted (expandBraceFuel f) preW).flatMap (fun pw => bodyWords.flatMap (fun bw => afterWords.map (fun aw => coalesceLits (pw ++ bw ++ aw))))

def rejoined : SWord → SWord
  | [] => []
  | .param name "" [.lit ""] :: .lit t :: rest =>
    let more := t.toList.takeWhile fun c => c.isAlphanum || c == '_'
    .param (name ++ String.ofList more) "" [] :: .lit (String.ofList (t.toList.drop more.length)) :: rejoined rest
  | .tilde user :: rest => .lit ("~" ++ user) :: rejoined rest
  | p :: rest => p :: rejoined rest

def expandBraceWord (w : SWord) : List SWord :=
  if !hasUnquotedBrace w then [w] else
  let words := expandBraceFuel (w.foldl (fun n p => n + match p with | .lit s => s.length | _ => 1) 0 * 4 + 16) w
  let plain := fun (p : SPart) => match p with
    | .tilde _ | .param _ "" [.lit ""] => false
    | .lit t => !t.contains '~' && !t.contains '='
    | _ => true
  if words.length == 1 || w.all plain then words else words.map fun w => match w with
    | .tilde user :: rest => .tilde user :: rejoined rest
    | w =>
      let w := coalesceLits (rejoined w)
      let w := match w with
        | .lit t :: rest =>
          if t.startsWith "~:" && !t.contains '/' &&
            (rest.takeWhile (fun (p : SPart) => match p with | .lit t => !t.contains '/' | _ => true)).any (fun (p : SPart) => match p with
              | .sq _ | .dq _ => true
              | .param _ _ arg | .arrElem _ _ _ arg | .each _ _ arg _ => arg.any (· matches .sq _ | .dq _)
              | _ => false) then w else Leash.ShellParse.expandAssignTilde false w
        | _ => Leash.ShellParse.expandAssignTilde false w
      match w with
      | .lit t :: _ => if t.contains '=' then .lit "" :: w else w
      | _ => w

def expandBraceWords (ws : List SWord) : List SWord :=
  ws.flatMap expandBraceWord

theorem expandBraceWord_quoted_noop (s : String) :
    expandBraceWord [.dq [.lit s]] = [[.dq [.lit s]]] := by
  simp [expandBraceWord, hasUnquotedBrace]

def flattenLitWords (ws : List SWord) : List String :=
  ws.map (fun w => w.foldl (fun acc p => acc ++ match p with | .lit t => t | _ => "") "")

theorem expandBraceFuel_zero (w : SWord) :
    expandBraceFuel 0 w = [w] := by
  unfold expandBraceFuel
  split <;> rfl

theorem expandBraceLit_list :
    flattenLitWords (expandBraceFuel 4 [.lit "{a,b,c}"]) = ["a", "b", "c"] := by
  decide

theorem goIntSeq_1_5 :
    goIntSeq 10 1 5 false 0 1 [] = ["1", "2", "3", "4", "5"] := by decide

theorem goIntSeq_5_1 :
    goIntSeq 10 (-1) 1 false 0 5 [] = ["5", "4", "3", "2", "1"] := by decide

theorem goIntSeq_pad_1_3 :
    goIntSeq 10 1 3 true 2 1 [] = ["01", "02", "03"] := by decide

theorem goCharSeq_a_e :
    goCharSeq 10 1 ('e'.toNat : Int) ('a'.toNat : Int) [] = ["a", "b", "c", "d", "e"] := by decide

end Leash.ShellBrace

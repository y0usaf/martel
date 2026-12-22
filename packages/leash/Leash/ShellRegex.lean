import Leash.ShellGlob

namespace Leash.ShellRegex

inductive Re where
  | empty
  | lit (c : Char)
  | any
  | bol
  | eol
  | cls (neg : Bool) (body : List Char)
  | seq (a b : Re)
  | alt (a b : Re)
  | rep (r : Re) (minC : Nat) (maxC : Option Nat)
  | cap (idx : Nat) (r : Re)

def parseNatPrefix : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
    if !c.isDigit then none
    else
      let (ds, tl) := (c :: rest).span Char.isDigit
      match (String.ofList ds).toNat? with
      | some n => some (n, tl)
      | none => none

def parseBraceQuant : List Char → Option (Nat × Option Nat × List Char)
  | cs =>
    match parseNatPrefix cs with
    | none => none
    | some (m, rest) =>
      match rest with
      | '}' :: tl => some (m, some m, tl)
      | ',' :: '}' :: tl => some (m, none, tl)
      | ',' :: tl =>
        match parseNatPrefix tl with
        | some (n, '}' :: tl2) => some (m, some n, tl2)
        | _ => none
      | _ => none

mutual
def parseAltF : Nat → Nat → List Char → Option (Re × Nat × List Char)
  | 0, _, _ => none
  | f + 1, nc, cs =>
    match parseSeqF f nc cs with
    | none => none
    | some (r1, nc1, rest) =>
      match rest with
      | '|' :: tl =>
        match parseAltF f nc1 tl with
        | none => none
        | some (r2, nc2, rest2) => some (.alt r1 r2, nc2, rest2)
      | _ => some (r1, nc1, rest)

def parseSeqF : Nat → Nat → List Char → Option (Re × Nat × List Char)
  | 0, _, _ => none
  | f + 1, nc, cs =>
    match cs with
    | [] | ')' :: _ | '|' :: _ => some (.empty, nc, cs)
    | _ =>
      match parseQuantF f nc cs with
      | none => none
      | some (r1, nc1, rest) =>
        match rest with
        | [] | ')' :: _ | '|' :: _ => some (r1, nc1, rest)
        | _ =>
          match parseSeqF f nc1 rest with
          | none => none
          | some (r2, nc2, rest2) =>
            match r1, r2 with
            | .empty, r => some (r, nc2, rest2)
            | r, .empty => some (r, nc2, rest2)
            | a, b => some (.seq a b, nc2, rest2)

def parseQuantF : Nat → Nat → List Char → Option (Re × Nat × List Char)
  | 0, _, _ => none
  | f + 1, nc, cs =>
    match parseAtomF f nc cs with
    | none => none
    | some (r, nc1, rest) =>
      match rest with
      | '*' :: tl => some (.rep r 0 none, nc1, tl)
      | '+' :: tl => some (.rep r 1 none, nc1, tl)
      | '?' :: tl => some (.rep r 0 (some 1), nc1, tl)
      | '{' :: tl =>
        match parseBraceQuant tl with
        | some (mn, mx, tl2) => some (.rep r mn mx, nc1, tl2)
        | none => some (r, nc1, rest)
      | _ => some (r, nc1, rest)

def parseAtomF : Nat → Nat → List Char → Option (Re × Nat × List Char)
  | 0, _, _ => none
  | f + 1, nc, cs =>
    match cs with
    | [] => none
    | '^' :: tl => some (.bol, nc, tl)
    | '$' :: tl => some (.eol, nc, tl)
    | '.' :: tl => some (.any, nc, tl)
    | '\\' :: c :: tl => some (.lit c, nc, tl)
    | '\\' :: [] => some (.lit '\\', nc, [])
    | '(' :: tl =>
      let idx := nc
      match parseAltF f (nc + 1) tl with
      | some (inner, nc1, ')' :: tl2) => some (.cap idx inner, nc1, tl2)
      | _ => none
    | '[' :: tl =>
      match Leash.ShellGlob.splitBracket tl with
      | some (neg, body, tl2) => some (.cls neg body, nc, tl2)
      | none => some (.lit '[', nc, tl)
    | c :: tl => some (.lit c, nc, tl)
end

def parseRegex (pat : String) : Option (Re × Nat) :=
  let cs := pat.toList
  let fuel := cs.length * 8 + 64
  match parseAltF fuel 1 cs with
  | some (r, nc, []) => some (r, nc)
  | _ => none

abbrev Caps := List (Nat × Nat × Nat)

def setCapStart (idx pos : Nat) : Caps → Caps
  | [] => [(idx, pos, pos)]
  | (i, s, e) :: rest =>
    if i == idx then (i, pos, e) :: rest
    else (i, s, e) :: setCapStart idx pos rest

def setCapEnd (idx pos : Nat) : Caps → Caps
  | [] => [(idx, pos, pos)]
  | (i, s, e) :: rest =>
    if i == idx then (i, s, pos) :: rest
    else (i, s, e) :: setCapEnd idx pos rest

def lookupCap (idx : Nat) : Caps → Option (Nat × Nat)
  | [] => none
  | (i, s, e) :: rest =>
    if i == idx then some (s, e)
    else lookupCap idx rest

inductive K where
  | re (r : Re)
  | capStart (idx : Nat)
  | capEnd (idx : Nat)
  | repStep (r : Re) (minC : Nat) (maxC : Option Nat) (count : Nat) (prevPos : Nat)

def matchK (fuel : Nat) (cs : List Char) (pos : Nat) (caps : Caps) (ks : List K) :
    Option (Nat × Caps) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match ks with
    | [] => some (pos, caps)
    | .capStart idx :: rest =>
      matchK f cs pos (setCapStart idx pos caps) rest
    | .capEnd idx :: rest =>
      matchK f cs pos (setCapEnd idx pos caps) rest
    | .repStep r minC maxC count prevPos :: rest =>
      if count > minC && pos == prevPos then
        matchK f cs pos caps rest
      else
        let needMore := count < minC
        let canMore :=
          match maxC with
          | none => true
          | some mx => count < mx
        if needMore then
          matchK f cs pos caps (.re r :: .repStep r minC maxC (count + 1) pos :: rest)
        else if !canMore then
          matchK f cs pos caps rest
        else
          match matchK f cs pos caps (.re r :: .repStep r minC maxC (count + 1) pos :: rest) with
          | some res => some res
          | none => matchK f cs pos caps rest
    | .re r :: rest =>
      match r with
      | .empty => matchK f cs pos caps rest
      | .bol =>
        if pos == 0 then matchK f cs pos caps rest else none
      | .eol =>
        if pos == cs.length then matchK f cs pos caps rest else none
      | .any =>
        if pos < cs.length then matchK f cs (pos + 1) caps rest else none
      | .lit c =>
        match (cs.drop pos).head? with
        | some ch => if ch == c then matchK f cs (pos + 1) caps rest else none
        | none => none
      | .cls neg body =>
        match (cs.drop pos).head? with
        | some ch =>
          if Leash.ShellGlob.bracketItems ch body != neg then
            matchK f cs (pos + 1) caps rest
          else none
        | none => none
      | .seq a b =>
        matchK f cs pos caps (.re a :: .re b :: rest)
      | .alt a b =>
        match matchK f cs pos caps (.re a :: rest) with
        | some res => some res
        | none => matchK f cs pos caps (.re b :: rest)
      | .cap idx inner =>
        matchK f cs pos caps (.capStart idx :: .re inner :: .capEnd idx :: rest)
      | .rep inner minC maxC =>
        matchK f cs pos caps (.repStep inner minC maxC 0 (cs.length + 1) :: rest)

def sliceCs (cs : List Char) (s e : Nat) : String :=
  String.ofList ((cs.drop s).take (e - s))

def buildGroups (cs : List Char) (fullS fullE numCaps : Nat) (caps : Caps) : List String :=
  let g0 := sliceCs cs fullS fullE
  let rest := (List.range (numCaps - 1)).map (fun i =>
    match lookupCap (i + 1) caps with
    | some (s, e) => if e >= s then sliceCs cs s e else ""
    | none => "")
  g0 :: rest

def searchFrom (fuel : Nat) (cs : List Char) (r : Re) (numCaps : Nat) (startPos : Nat)
    (shown : Option (List Char) := none) : Option (List String) :=
  match matchK fuel cs startPos [] [.re r] with
  | some (endPos, caps) => some (buildGroups (shown.getD cs) startPos endPos numCaps caps)
  | none => none

def searchFromList (fuel : Nat) (cs : List Char) (r : Re) (numCaps : Nat) (starts : List Nat)
    (shown : Option (List Char) := none) : Option (List String) :=
  match starts with
  | [] => none
  | p :: ps =>
    match searchFrom fuel cs r numCaps p shown with
    | some gs => some gs
    | none => searchFromList fuel cs r numCaps ps shown

def regexMatch (pat text : String) (anyCase : Bool := false) : Option (List String) :=
  match parseRegex (if anyCase then ((pat.toLower.replace "[:upper:]" "[:alpha:]").replace "[:lower:]" "[:alpha:]") else pat) with
  | none => none
  | some (r, numCaps) =>
    let cs := text.toList
    if anyCase then searchFromList (1 <<< 60) (cs.map Char.toLower) r numCaps (List.range (cs.length + 1)) (some cs)
    else searchFromList (1 <<< 60) cs r numCaps (List.range (cs.length + 1))

theorem regexMatch_zero_fuel (cs : List Char) (pos : Nat) (caps : Caps) (ks : List K) :
    matchK 0 cs pos caps ks = none := rfl

theorem regexMatch_empty_stack (f : Nat) (cs : List Char) (pos : Nat) (caps : Caps) :
    matchK (f + 1) cs pos caps [] = some (pos, caps) := rfl

theorem parseRegex_zero_fuel (nc : Nat) (cs : List Char) :
    parseAltF 0 nc cs = none := by
  simp [parseAltF]

theorem regexTest_digits_match :
    (searchFrom 64 "12345".toList (.seq .bol (.seq (.rep (.cls false "0-9".toList) 1 none) .eol)) 1 0).isSome = true := by decide

theorem regexTest_digits_nomatch :
    (searchFrom 64 "12a45".toList (.seq .bol (.seq (.rep (.cls false "0-9".toList) 1 none) .eol)) 1 0).isSome = false := by decide

theorem regexMatch_captures :
    searchFrom 64 "foo=42".toList
      (.seq (.cap 1 (.rep (.cls false "a-z".toList) 1 none))
        (.seq (.lit '=') (.cap 2 (.rep (.cls false "0-9".toList) 1 none)))) 3 0
      = some ["foo=42", "foo", "42"] := by decide

theorem regexTest_alt_match :
    (searchFromList 64 "my dog".toList
      (.alt (.seq (.lit 'c') (.seq (.lit 'a') (.lit 't')))
            (.seq (.lit 'd') (.seq (.lit 'o') (.lit 'g')))) 1 [0, 1, 2, 3, 4]).isSome = true := by decide

end Leash.ShellRegex

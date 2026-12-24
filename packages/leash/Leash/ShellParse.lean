import Leash.ShellAst
import Leash.State
import Leash.Bytes

namespace Leash.ShellParse

open Leash.ShellAst
open Leash.State

def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

def isSepChar (c : Char) : Bool :=
  isWs c || c == '|' || c == '&' || c == ';' || c == '>' || c == '<'

def isValidVarName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isIdentStart c && rest.all isIdentChar

def expandPart (env : List (String × String)) (lastExit : Int) : WordPart → String
  | .lit s => s
  | .sgl s => s
  | .var name => (lookupAssoc name env).getD ""
  | .lastExit => toString lastExit

def expandWord (env : List (String × String)) (lastExit : Int) : Word → String
  | [] => ""
  | p :: ps => expandPart env lastExit p ++ expandWord env lastExit ps

inductive TokKind where
  | word (w : Word) (assign : Option (String × Word))
  | pipe
  | andOp
  | orOp
  | semi
  | nl
  | redirOutTrunc
  | redirOutAppend
  | redirIn
  | redirErrToOut

structure Tok where
  col : Nat
  kind : TokKind

structure WordAcc where
  parts : List WordPart
  curLit : List Char
  hasWord : Bool
  wordCol : Nat
  seenAssign : Option String

def emptyWordAcc : WordAcc :=
  { parts := [], curLit := [], hasWord := false, wordCol := 1, seenAssign := none }

def pushLit (w : WordAcc) : WordAcc :=
  if w.curLit.isEmpty then w
  else { w with parts := .lit (String.ofList w.curLit.reverse) :: w.parts, curLit := [] }

def pushSgl (w : WordAcc) : WordAcc :=
  { w with parts := .sgl (String.ofList w.curLit.reverse) :: w.parts, curLit := [] }

def pushDblClose (w : WordAcc) : WordAcc :=
  if w.curLit.isEmpty then
    if w.parts.isEmpty then
      { w with parts := [.lit ""] }
    else
      w
  else
    { w with parts := .lit (String.ofList w.curLit.reverse) :: w.parts, curLit := [] }

def addChar (w : WordAcc) (c : Char) (col : Nat) : WordAcc :=
  { w with
    curLit := c :: w.curLit
    hasWord := true
    wordCol := if w.hasWord then w.wordCol else col }

def markStart (w : WordAcc) (col : Nat) : WordAcc :=
  { w with
    hasWord := true
    wordCol := if w.hasWord then w.wordCol else col }

def finishWordTok (w : WordAcc) : Option Tok :=
  if !w.hasWord then none
  else
    let w' := pushLit w
    let rhs := w'.parts.reverse
    match w'.seenAssign with
    | some k =>
      let fullWord := .lit (k ++ "=") :: rhs
      some { col := w'.wordCol, kind := .word fullWord (some (k, rhs)) }
    | none =>
      some { col := w'.wordCol, kind := .word rhs none }

def pushWord (w : WordAcc) (acc : List Tok) : List Tok :=
  match finishWordTok w with
  | none => acc
  | some t => t :: acc

def takeVarChars : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if isIdentChar c then
      let (vs, tl) := takeVarChars rest
      (c :: vs, tl)
    else
      ([], c :: rest)

def takeBraceVar : List Char → Option (List Char × List Char)
  | [] => none
  | '}' :: rest => some ([], rest)
  | c :: rest =>
    if isIdentChar c then
      match takeBraceVar rest with
      | none => none
      | some (vs, tl) => some (c :: vs, tl)
    else
      none

inductive LexMode where
  | normal
  | inSgl (quoteCol : Nat)
  | inDbl (quoteCol : Nat)
  | inComment

def isErrToOutTail : List Char → Bool
  | [] => true
  | c :: _ => isSepChar c

def lexFuel (fuel : Nat) (cs : List Char) (col : Nat) (mode : LexMode) (cur : WordAcc) (acc : List Tok) :
    Except ParseErr (List Tok) :=
  match fuel with
  | 0 => .error { col := col, msg := "lex limit exceeded" }
  | f + 1 =>
    match mode, cs with
    | .normal, [] =>
      .ok (pushWord cur acc).reverse
    | .inSgl qCol, [] =>
      .error { col := qCol, msg := "unterminated single quote" }
    | .inDbl qCol, [] =>
      .error { col := qCol, msg := "unterminated double quote" }
    | .inComment, [] =>
      .ok acc.reverse
    | .inComment, '\n' :: rest =>
      lexFuel f rest 1 .normal emptyWordAcc ({ col := col, kind := .nl } :: acc)
    | .inComment, _ :: rest =>
      lexFuel f rest (col + 1) .inComment emptyWordAcc acc
    | .inSgl _, '\'' :: rest =>
      lexFuel f rest (col + 1) .normal (pushSgl cur) acc
    | .inSgl qCol, '\n' :: rest =>
      lexFuel f rest 1 (.inSgl qCol) { cur with curLit := '\n' :: cur.curLit } acc
    | .inSgl qCol, c :: rest =>
      lexFuel f rest (col + 1) (.inSgl qCol) { cur with curLit := c :: cur.curLit } acc
    | .inDbl _, '"' :: rest =>
      lexFuel f rest (col + 1) .normal (pushDblClose cur) acc
    | .inDbl qCol, '\\' :: [] =>
      .error { col := qCol, msg := "unterminated double quote" }
    | .inDbl qCol, '\\' :: '\n' :: rest =>
      lexFuel f rest 1 (.inDbl qCol) cur acc
    | .inDbl qCol, '\\' :: next :: rest =>
      let cur' :=
        match next with
        | '"' => { cur with curLit := '"' :: cur.curLit }
        | '\\' => { cur with curLit := '\\' :: cur.curLit }
        | '$' => { cur with curLit := '$' :: cur.curLit }
        | 'n' => { cur with curLit := '\n' :: cur.curLit }
        | 't' => { cur with curLit := '\t' :: cur.curLit }
        | 'r' => { cur with curLit := '\r' :: cur.curLit }
        | _ => { cur with curLit := next :: '\\' :: cur.curLit }
      lexFuel f rest (col + 2) (.inDbl qCol) cur' acc
    | .inDbl qCol, '$' :: '?' :: rest =>
      let w1 := pushLit cur
      lexFuel f rest (col + 2) (.inDbl qCol) { w1 with parts := .lastExit :: w1.parts } acc
    | .inDbl qCol, '$' :: '{' :: rest =>
      match takeBraceVar rest with
      | none => .error { col := col, msg := "unterminated variable expansion" }
      | some (vs, tl) =>
        if vs.isEmpty then
          .error { col := col, msg := "empty variable name" }
        else
          let w1 := pushLit cur
          let name := String.ofList vs
          lexFuel f tl (col + 3 + vs.length) (.inDbl qCol) { w1 with parts := .var name :: w1.parts } acc
    | .inDbl qCol, '$' :: c :: rest =>
      if isIdentStart c then
        let p := takeVarChars rest
        let w1 := pushLit cur
        let name := String.ofList (c :: p.1)
        lexFuel f p.2 (col + 2 + p.1.length) (.inDbl qCol) { w1 with parts := .var name :: w1.parts } acc
      else
        lexFuel f (c :: rest) (col + 1) (.inDbl qCol) { cur with curLit := '$' :: cur.curLit } acc
    | .inDbl qCol, '$' :: [] =>
      lexFuel f [] (col + 1) (.inDbl qCol) { cur with curLit := '$' :: cur.curLit } acc
    | .inDbl qCol, '\n' :: rest =>
      lexFuel f rest 1 (.inDbl qCol) { cur with curLit := '\n' :: cur.curLit } acc
    | .inDbl qCol, c :: rest =>
      lexFuel f rest (col + 1) (.inDbl qCol) { cur with curLit := c :: cur.curLit } acc
    | .normal, ' ' :: rest =>
      lexFuel f rest (col + 1) .normal emptyWordAcc (pushWord cur acc)
    | .normal, '\t' :: rest =>
      lexFuel f rest (col + 1) .normal emptyWordAcc (pushWord cur acc)
    | .normal, '\r' :: rest =>
      lexFuel f rest (col + 1) .normal emptyWordAcc (pushWord cur acc)
    | .normal, '\n' :: rest =>
      lexFuel f rest 1 .normal emptyWordAcc ({ col := col, kind := .nl } :: pushWord cur acc)
    | .normal, '#' :: rest =>
      if !cur.hasWord then
        lexFuel f rest (col + 1) .inComment emptyWordAcc acc
      else
        lexFuel f rest (col + 1) .normal (addChar cur '#' col) acc
    | .normal, '\'' :: rest =>
      let w1 := markStart (pushLit cur) col
      lexFuel f rest (col + 1) (.inSgl col) w1 acc
    | .normal, '"' :: rest =>
      let w1 := markStart (pushLit cur) col
      lexFuel f rest (col + 1) (.inDbl col) w1 acc
    | .normal, '\\' :: [] =>
      .error { col := col, msg := "trailing backslash" }
    | .normal, '\\' :: '\n' :: rest =>
      lexFuel f rest 1 .normal cur acc
    | .normal, '\\' :: next :: rest =>
      lexFuel f rest (col + 2) .normal (addChar cur next col) acc
    | .normal, '$' :: '?' :: rest =>
      let w1 := markStart (pushLit cur) col
      lexFuel f rest (col + 2) .normal { w1 with parts := .lastExit :: w1.parts } acc
    | .normal, '$' :: '{' :: rest =>
      match takeBraceVar rest with
      | none => .error { col := col, msg := "unterminated variable expansion" }
      | some (vs, tl) =>
        if vs.isEmpty then
          .error { col := col, msg := "empty variable name" }
        else
          let w1 := markStart (pushLit cur) col
          let name := String.ofList vs
          lexFuel f tl (col + 3 + vs.length) .normal { w1 with parts := .var name :: w1.parts } acc
    | .normal, '$' :: c :: rest =>
      if isIdentStart c then
        let p := takeVarChars rest
        let w1 := markStart (pushLit cur) col
        let name := String.ofList (c :: p.1)
        lexFuel f p.2 (col + 2 + p.1.length) .normal { w1 with parts := .var name :: w1.parts } acc
      else
        lexFuel f (c :: rest) (col + 1) .normal (addChar cur '$' col) acc
    | .normal, '$' :: [] =>
      lexFuel f [] (col + 1) .normal (addChar cur '$' col) acc
    | .normal, '|' :: '|' :: rest =>
      lexFuel f rest (col + 2) .normal emptyWordAcc ({ col := col, kind := .orOp } :: pushWord cur acc)
    | .normal, '|' :: rest =>
      lexFuel f rest (col + 1) .normal emptyWordAcc ({ col := col, kind := .pipe } :: pushWord cur acc)
    | .normal, '&' :: '&' :: rest =>
      lexFuel f rest (col + 2) .normal emptyWordAcc ({ col := col, kind := .andOp } :: pushWord cur acc)
    | .normal, '&' :: _ =>
      .error { col := col, msg := "unexpected '&'" }
    | .normal, ';' :: rest =>
      lexFuel f rest (col + 1) .normal emptyWordAcc ({ col := col, kind := .semi } :: pushWord cur acc)
    | .normal, '>' :: '>' :: rest =>
      lexFuel f rest (col + 2) .normal emptyWordAcc ({ col := col, kind := .redirOutAppend } :: pushWord cur acc)
    | .normal, '>' :: rest =>
      lexFuel f rest (col + 1) .normal emptyWordAcc ({ col := col, kind := .redirOutTrunc } :: pushWord cur acc)
    | .normal, '<' :: rest =>
      lexFuel f rest (col + 1) .normal emptyWordAcc ({ col := col, kind := .redirIn } :: pushWord cur acc)
    | .normal, '2' :: '>' :: '&' :: '1' :: rest =>
      if !cur.hasWord && isErrToOutTail rest then
        lexFuel f rest (col + 4) .normal emptyWordAcc ({ col := col, kind := .redirErrToOut } :: acc)
      else
        lexFuel f ('>' :: '&' :: '1' :: rest) (col + 1) .normal (addChar cur '2' col) acc
    | .normal, '=' :: rest =>
      if cur.seenAssign.isNone && cur.parts.isEmpty && isValidVarName (String.ofList cur.curLit.reverse) then
        let k := String.ofList cur.curLit.reverse
        lexFuel f rest (col + 1) .normal { cur with curLit := [], seenAssign := some k } acc
      else
        lexFuel f rest (col + 1) .normal (addChar cur '=' col) acc
    | .normal, c :: rest =>
      lexFuel f rest (col + 1) .normal (addChar cur c col) acc

def lex (s : String) : Except ParseErr (List Tok) :=
  let cs := s.toList
  lexFuel (cs.length + 1) cs 1 .normal emptyWordAcc []

def isCmdEmpty (c : SimpleCmd) : Bool :=
  c.assigns.isEmpty && c.argv.isEmpty && c.redirs.isEmpty

def emptyCmd : SimpleCmd :=
  { assigns := [], argv := [], redirs := [] }

def skipNl : List Tok → List Tok
  | { kind := .nl, .. } :: rest => skipNl rest
  | ts => ts

def parseSimpleCmd (ts : List Tok) (cur : SimpleCmd) :
    Except ParseErr (SimpleCmd × List Tok) :=
  match ts with
  | [] => .ok (cur, [])
  | { kind := .word w assign, .. } :: rest =>
    if cur.argv.isEmpty then
      match assign with
      | some kv => parseSimpleCmd rest { cur with assigns := cur.assigns ++ [kv] }
      | none => parseSimpleCmd rest { cur with argv := cur.argv ++ [w] }
    else
      parseSimpleCmd rest { cur with argv := cur.argv ++ [w] }
  | { col := c, kind := .redirOutTrunc } :: rest =>
    match rest with
    | { kind := .word w _, .. } :: rest2 =>
      parseSimpleCmd rest2 { cur with redirs := cur.redirs ++ [{ kind := .outTrunc, target := w }] }
    | _ => .error { col := c, msg := "missing redirection target" }
  | { col := c, kind := .redirOutAppend } :: rest =>
    match rest with
    | { kind := .word w _, .. } :: rest2 =>
      parseSimpleCmd rest2 { cur with redirs := cur.redirs ++ [{ kind := .outAppend, target := w }] }
    | _ => .error { col := c, msg := "missing redirection target" }
  | { col := c, kind := .redirIn } :: rest =>
    match rest with
    | { kind := .word w _, .. } :: rest2 =>
      parseSimpleCmd rest2 { cur with redirs := cur.redirs ++ [{ kind := .inp, target := w }] }
    | _ => .error { col := c, msg := "missing redirection target" }
  | { kind := .redirErrToOut, .. } :: rest =>
    parseSimpleCmd rest { cur with redirs := cur.redirs ++ [{ kind := .errToOut, target := [.lit "1"] }] }
  | rest => .ok (cur, rest)

def parsePipelineFuel (fuel : Nat) (ts : List Tok) (acc : Pipeline) :
    Except ParseErr (Pipeline × List Tok) :=
  match fuel with
  | 0 => .error { col := 1, msg := "parse limit exceeded" }
  | f + 1 =>
    match ts with
    | [] => .error { col := 1, msg := "unexpected end of input" }
    | { col := c, kind := .pipe } :: _ => .error { col := c, msg := "unexpected '|'" }
    | { col := c, kind := .andOp } :: _ => .error { col := c, msg := "unexpected '&&'" }
    | { col := c, kind := .orOp } :: _ => .error { col := c, msg := "unexpected '||'" }
    | { col := c, kind := .semi } :: _ => .error { col := c, msg := "unexpected ';'" }
    | { kind := .nl, .. } :: rest => parsePipelineFuel f rest acc
    | _ =>
      match parseSimpleCmd ts emptyCmd with
      | .error e => .error e
      | .ok (cmd, rest) =>
        if isCmdEmpty cmd then
          .error { col := 1, msg := "expected command" }
        else
          match rest with
          | { col := c, kind := .pipe } :: rest2 =>
            match rest2 with
            | [] => .error { col := c, msg := "expected command after '|'" }
            | _ => parsePipelineFuel f rest2 (acc ++ [cmd])
          | _ => .ok (acc ++ [cmd], rest)

def parsePipeline (ts : List Tok) : Except ParseErr (Pipeline × List Tok) :=
  parsePipelineFuel (ts.length + 1) ts []

def parseTokensFuel (fuel : Nat) (ts : List Tok) (pendingOp : ListOp) (acc : ShellList) :
    Except ParseErr ShellList :=
  match fuel with
  | 0 => .error { col := 1, msg := "parse limit exceeded" }
  | f + 1 =>
    match skipNl ts with
    | [] => .ok acc.reverse
    | ts' =>
      match parsePipeline ts' with
      | .error e => .error e
      | .ok (pipe, rest) =>
        let acc' := (pendingOp, pipe) :: acc
        match rest with
        | [] => .ok acc'.reverse
        | { col := c, kind := .andOp } :: rest2 =>
          match skipNl rest2 with
          | [] => .error { col := c, msg := "expected command after '&&'" }
          | rest3 => parseTokensFuel f rest3 .andOp acc'
        | { col := c, kind := .orOp } :: rest2 =>
          match skipNl rest2 with
          | [] => .error { col := c, msg := "expected command after '||'" }
          | rest3 => parseTokensFuel f rest3 .orOp acc'
        | { kind := .semi, .. } :: rest2 =>
          match skipNl rest2 with
          | [] => .ok acc'.reverse
          | { col := c, kind := .semi } :: _ => .error { col := c, msg := "unexpected ';'" }
          | rest3 => parseTokensFuel f rest3 .seq acc'
        | { kind := .nl, .. } :: rest2 =>
          parseTokensFuel f rest2 .seq acc'
        | { col := c, .. } :: _ =>
          .error { col := c, msg := "unexpected token" }

def parseTokens (ts : List Tok) : Except ParseErr ShellList :=
  parseTokensFuel (ts.length + 1) ts .seq []

def parseShell (s : String) : Except ParseErr ShellList :=
  match lex s with
  | .error e => .error e
  | .ok ts => parseTokens ts

theorem expandWord_singleQuote_literal (env : List (String × String)) (lastExit : Int) (s : String) :
    expandWord env lastExit [.sgl s] = s := by
  simp [expandWord, expandPart]

theorem expandWord_lit_id (env : List (String × String)) (lastExit : Int) (s : String) :
    expandWord env lastExit [.lit s] = s := by
  simp [expandWord, expandPart]

theorem expandWord_var_lookup (env : List (String × String)) (lastExit : Int) (name : String) :
    expandWord env lastExit [.var name] = (lookupAssoc name env).getD "" := by
  simp [expandWord, expandPart]

theorem expandWord_lastExit (env : List (String × String)) (lastExit : Int) :
    expandWord env lastExit [.lastExit] = toString lastExit := by
  simp [expandWord, expandPart]

theorem expandWord_nil (env : List (String × String)) (lastExit : Int) :
    expandWord env lastExit [] = "" := by
  rfl

theorem expandWord_append (env : List (String × String)) (lastExit : Int) (w1 w2 : Word) :
    expandWord env lastExit (w1 ++ w2) = expandWord env lastExit w1 ++ expandWord env lastExit w2 := by
  induction w1 with
  | nil => simp [expandWord]
  | cons p ps ih => simp [expandWord, ih, String.append_assoc]

def isNlTok (t : Tok) : Bool :=
  match t.kind with
  | .nl => true
  | _ => false

theorem skipNl_of_all_nl (ts : List Tok) (h : ts.all isNlTok = true) : skipNl ts = [] := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases t with
    | mk col kind =>
      cases kind <;> simp only [isNlTok, Bool.false_eq_true, false_and] at h
      simp only [skipNl]
      exact ih h.2

theorem lexFuel_ws_only_nl (cs : List Char) (fuel col : Nat) (acc : List Tok)
    (hf : cs.length < fuel) (hws : cs.all isWs = true) (hacc : acc.all isNlTok = true) :
    ∃ ts : List Tok, lexFuel fuel cs col .normal emptyWordAcc acc = .ok ts ∧ ts.all isNlTok = true := by
  induction cs generalizing fuel col acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      refine ⟨acc.reverse, ?_, ?_⟩
      · rfl
      · simp [List.all_reverse, hacc]
  | cons c rest ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hrf : rest.length < f := by
        simp only [List.length_cons] at hf
        omega
      simp only [List.all_cons, Bool.and_eq_true] at hws
      have hc := hws.1
      have hrest := hws.2
      simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl
      · exact ih f (col + 1) acc hrf hrest hacc
      · exact ih f (col + 1) acc hrf hrest hacc
      · exact ih f (col + 1) acc hrf hrest hacc
      · have hacc' : ({ col := col, kind := .nl } :: acc).all isNlTok = true := by
          simp [isNlTok, hacc]
        exact ih f 1 ({ col := col, kind := .nl } :: acc) hrf hrest hacc'

theorem parseShell_empty (s : String) (h : s.toList.all isWs = true) :
    parseShell s = .ok [] := by
  unfold parseShell lex
  obtain ⟨ts, hlex, hnl⟩ := lexFuel_ws_only_nl s.toList (s.toList.length + 1) 1 [] (Nat.lt_succ_self _) h rfl
  rw [hlex]
  unfold parseTokens parseTokensFuel
  simp only [skipNl_of_all_nl ts hnl, List.reverse_nil]

theorem parseShell_single_quote_preserves_spaces :
    parseShell "echo 'a b  c'" =
      .ok [(.seq, [{ assigns := [], argv := [[.lit "echo"], [.sgl "a b  c"]], redirs := [] }])] := by
  rfl

theorem parseShell_unterminated_sgl :
    ∃ e : ParseErr, parseShell "echo 'unterminated" = .error e ∧ e.col = 6 := by
  exact ⟨{ col := 6, msg := "unterminated single quote" }, rfl, rfl⟩

def expandTilde (home user : String) : String :=
  if user.isEmpty then
    if home.isEmpty then "~" else home
  else
    "~" ++ user

def expandTildeWord (home : String) (quoted : Bool) (w : String) : String :=
  if quoted then w
  else match w.toList with
    | ['~'] => if home.isEmpty then "~" else home
    | '~' :: '/' :: rest => if home.isEmpty then w else home ++ "/" ++ String.ofList rest
    | _ => w

def paramDefault (val : Option String) (defVal : String) (colon : Bool) : String :=
  match val with
  | none => defVal
  | some "" => if colon then defVal else ""
  | some v => v

def paramLen (val : Option String) : Nat :=
  (val.getD "").length

theorem expandTilde_home (home : String) (h : home ≠ "") :
    expandTilde home "" = home := by
  simp [expandTilde, h]

theorem expandTilde_subpath (home rest : String) (h : home ≠ "") :
    expandTildeWord home false ("~/" ++ rest) = home ++ "/" ++ rest := by
  unfold expandTildeWord
  have h3 : home.isEmpty = false := by
    cases heq : home.isEmpty with
    | false => rfl
    | true =>
      have : home = "" := by
        simp [String.isEmpty] at heq
        exact heq
      exact absurd this h
  have htl : ("~/" ++ rest).toList = '~' :: '/' :: rest.toList := by
    rw [String.toList_append]
    have hpre : "~/".toList = ['~', '/'] := by decide
    rw [hpre]
    rfl
  simp [htl, h3]

theorem expandTilde_quoted_literal (home w : String) :
    expandTildeWord home true w = w := by
  simp [expandTildeWord]

theorem paramDefault_unset (d : String) (colon : Bool) :
    paramDefault none d colon = d := by
  rfl

theorem paramDefault_set (v d : String) :
    paramDefault (some v) d false = v := by
  by_cases h : v = ""
  · subst h; simp [paramDefault]
  · unfold paramDefault
    split <;> simp_all

theorem paramLen_exact (s : String) :
    paramLen (some s) = s.length := by
  rfl

structure PendingHD where
  id : Nat
  delim : String
  stripTabs : Bool
  expand : Bool

structure PSt where
  cs : Array Char
  pos : Nat
  pending : List PendingHD := []
  nextId : Nat := 0
  bodies : List (Nat × String) := []
  marks : Option (Nat × Nat) := none
  recheck : Bool := false
  subs : List String := []

def pEof (st : PSt) : Bool := st.pos ≥ st.cs.size

def pPeek (st : PSt) : Option Char :=
  if st.pos < st.cs.size then some (st.cs[st.pos]!) else none

def pPeekAt (st : PSt) (off : Nat) : Option Char :=
  let i := st.pos + off
  if i < st.cs.size then some (st.cs[i]!) else none

def pAdv (st : PSt) (n : Nat := 1) : PSt := { st with pos := st.pos + n }

def loopFuel (st : PSt) : Nat := st.cs.size + 1

def nestFuel (st : PSt) : Nat := st.cs.size * 8 + 256

def fuelErr (st : PSt) : SynErr := { pos := st.pos, msg := "nesting too deep", incomplete := false }

def pushChars (cs : Array Char) : Nat → Nat → String → String
  | 0, _, acc => acc
  | n + 1, i, acc =>
    match cs[i]? with
    | none => acc
    | some c => pushChars cs n (i + 1) (acc.push c)

def pSlice (st : PSt) (start stop : Nat) : String :=
  pushChars st.cs (min stop st.cs.size - start) start ""

theorem pushChars_exact (cs : Array Char) (n i : Nat) (acc : String) :
    (pushChars cs n i acc).toList = acc.toList ++ (cs.toList.drop i).take n := by
  induction n generalizing i acc with
  | zero => simp [pushChars]
  | succ n ih =>
    unfold pushChars
    by_cases h : i < cs.size
    · have at_i : cs.toList.drop i = cs[i] :: cs.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using h)]
        simp
      simp [h, ih, at_i]
    · have past : cs.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using h)
      simp [h, past]

theorem pSlice_exact (st : PSt) (start stop : Nat) :
    (pSlice st start stop).toList = (st.cs.toList.drop start).take (min stop st.cs.size - start) := by
  simp [pSlice, pushChars_exact]

def isWordBreak (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' ||
  c == '|' || c == '&' || c == ';' || c == '(' || c == ')' ||
  c == '<' || c == '>'

def pSkipHwsF : Nat → PSt → PSt
  | 0, st => st
  | f + 1, st =>
    match pPeek st with
    | some ' ' | some '\t' | some '\r' => pSkipHwsF f (pAdv st)
    | some '\\' =>
      if pPeekAt st 1 == some '\n' then pSkipHwsF f (pAdv st 2)
      else st
    | _ => st

def pSkipHws (st : PSt) : PSt := pSkipHwsF (loopFuel st) st

def pSkipCommentF : Nat → PSt → PSt
  | 0, st => st
  | f + 1, st =>
    match pPeek st with
    | some '\n' | none => st
    | some _ => pSkipCommentF f (pAdv st)

def pSkipComment (st : PSt) : PSt := pSkipCommentF (loopFuel st) st

def pSkipHwsComment (st : PSt) : PSt :=
  let st := pSkipHws st
  match pPeek st with
  | some '#' => pSkipComment st
  | _ => st

def stripLeadingTabs (s : String) : String :=
  String.ofList (s.toList.dropWhile (· == '\t'))

def readOneLine (st : PSt) : (String × Bool × PSt) :=
  let start := st.pos
  let rec go : Nat → Nat → (String × Bool × PSt)
    | 0, p => (pSlice st start p, true, { st with pos := p })
    | f + 1, p =>
      if p ≥ st.cs.size then
        (pSlice st start p, true, { st with pos := p })
      else if st.cs[p]! == '\n' then
        (pSlice st start p, false, { st with pos := p + 1 })
      else
        go f (p + 1)
  go (loopFuel st) start

def readSingleHD (delim : String) (stripTabs : Bool) (st : PSt) : Except SynErr (String × PSt) :=
  let rec go : Nat → PSt → List String → Except SynErr (String × PSt)
    | 0, cur, _ => .error { pos := cur.pos, msg := s!"unterminated heredoc '{delim}'", incomplete := true }
    | f + 1, cur, acc =>
      if pEof cur then
        .error { pos := cur.pos, msg := s!"unterminated heredoc '{delim}'", incomplete := true }
      else
        let (rawLine, _atEof, cur') := readOneLine cur
        let lineNoCr :=
          if rawLine.endsWith "\r" then String.ofList (rawLine.toList.dropLast)
          else rawLine
        let cmp := if stripTabs then stripLeadingTabs lineNoCr else lineNoCr
        if cmp == delim then
          let body := unlines acc.reverse
          .ok (body, cur')
        else
          let stored := if stripTabs then stripLeadingTabs lineNoCr else lineNoCr
          go f cur' (stored :: acc)
  go (loopFuel st) st []

def drainPendingHDs (st : PSt) : Except SynErr PSt := do
  let hds := st.pending
  if hds.isEmpty then return st
  let mut cur : PSt := { st with pending := [] }
  for hd in hds do
    let (body, cur') ← readSingleHD hd.delim hd.stripTabs cur
    cur := { cur' with bodies := (hd.id, body) :: cur'.bodies }
  return cur

def readHeredocDelim (st : PSt) : Except SynErr (String × Bool × PSt) := do
  let st := pSkipHws st
  let mut cur := st
  let mut acc : List Char := []
  let mut quoted := false
  let mut sawAny := false
  for _ in [0:loopFuel st] do
    match pPeek cur with
    | none => break
    | some c =>
      if isWordBreak c then break
      else if c == '\'' then
        quoted := true
        sawAny := true
        cur := pAdv cur
        let rec sq : Nat → PSt → List Char → Except SynErr (List Char × PSt)
          | 0, s, _ => .error { pos := s.pos, msg := "unterminated single quote in heredoc delimiter", incomplete := true }
          | f + 1, s, a =>
            match pPeek s with
            | none => .error { pos := s.pos, msg := "unterminated single quote in heredoc delimiter", incomplete := true }
            | some '\'' => .ok (a, pAdv s)
            | some ch => sq f (pAdv s) (ch :: a)
        let (a', cur') ← sq (loopFuel cur) cur acc
        acc := a'
        cur := cur'
      else if c == '"' then
        quoted := true
        sawAny := true
        cur := pAdv cur
        let rec dq : Nat → PSt → List Char → Except SynErr (List Char × PSt)
          | 0, s, _ => .error { pos := s.pos, msg := "unterminated double quote in heredoc delimiter", incomplete := true }
          | f + 1, s, a =>
            match pPeek s with
            | none => .error { pos := s.pos, msg := "unterminated double quote in heredoc delimiter", incomplete := true }
            | some '"' => .ok (a, pAdv s)
            | some '\\' =>
              match pPeekAt s 1 with
              | some ch => dq f (pAdv s 2) (ch :: a)
              | none => .error { pos := s.pos, msg := "trailing backslash in heredoc delimiter", incomplete := true }
            | some ch => dq f (pAdv s) (ch :: a)
        let (a', cur') ← dq (loopFuel cur) cur acc
        acc := a'
        cur := cur'
      else if c == '\\' then
        quoted := true
        sawAny := true
        match pPeekAt cur 1 with
        | some ch =>
          acc := ch :: acc
          cur := pAdv cur 2
        | none =>
          throw { pos := cur.pos, msg := "trailing backslash in heredoc delimiter", incomplete := true }
      else
        sawAny := true
        acc := c :: acc
        cur := pAdv cur
  if !sawAny then
    throw { pos := st.pos, msg := "expected heredoc delimiter", incomplete := false }
  return (String.ofList acc.reverse, !quoted, cur)

def scanSqRaw (st : PSt) : Except SynErr (String × PSt) :=
  let start := st.pos
  let rec go : Nat → PSt → Except SynErr (String × PSt)
    | 0, _ => .error { pos := start, msg := "unterminated single quote", incomplete := true }
    | f + 1, s =>
      match pPeek s with
      | none => .error { pos := start, msg := "unterminated single quote", incomplete := true }
      | some '\'' => .ok (pSlice s start s.pos, pAdv s)
      | some _ => go f (pAdv s)
  go (loopFuel st) st

def isOctalDigit (c : Char) : Bool := c >= '0' && c <= '7'

def byteChar (n : Nat) : Char :=
  if n < 128 then Char.ofNat n else Leash.Bytes.rawChar (UInt8.ofNat n)

def hexDigitVal (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat - '0'.toNat)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def takeOctalChars (maxN : Nat) (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: rest =>
    if maxN == 0 then (acc, c :: rest)
    else if isOctalDigit c then
      takeOctalChars (maxN - 1) (acc * 8 + (c.toNat - '0'.toNat)) rest
    else (acc, c :: rest)

def decodeAnsiCFuel : Nat → List Char → List Char → String
  | 0, _, acc => String.ofList acc.reverse
  | _ + 1, _, '\x00' :: acc => String.ofList acc.reverse
  | _ + 1, [], acc => String.ofList acc.reverse
  | f + 1, '\\' :: rest, acc =>
    match rest with
    | [] => String.ofList ('\\' :: acc).reverse
    | 'n' :: tl => decodeAnsiCFuel f tl ('\n' :: acc)
    | 'r' :: tl => decodeAnsiCFuel f tl ('\r' :: acc)
    | 't' :: tl => decodeAnsiCFuel f tl ('\t' :: acc)
    | 'a' :: tl => decodeAnsiCFuel f tl (Char.ofNat 7 :: acc)
    | 'b' :: tl => decodeAnsiCFuel f tl (Char.ofNat 8 :: acc)
    | 'f' :: tl => decodeAnsiCFuel f tl (Char.ofNat 12 :: acc)
    | 'v' :: tl => decodeAnsiCFuel f tl (Char.ofNat 11 :: acc)
    | 'e' :: tl => decodeAnsiCFuel f tl (Char.ofNat 27 :: acc)
    | 'E' :: tl => decodeAnsiCFuel f tl (Char.ofNat 27 :: acc)
    | '\\' :: tl => decodeAnsiCFuel f tl ('\\' :: acc)
    | '\'' :: tl => decodeAnsiCFuel f tl ('\'' :: acc)
    | '"' :: tl => decodeAnsiCFuel f tl ('"' :: acc)
    | '?' :: tl => decodeAnsiCFuel f tl ('?' :: acc)
    | 'x' :: tl =>
      match tl with
      | h1 :: h2 :: tl2 =>
        match hexDigitVal h1, hexDigitVal h2 with
        | some v1, some v2 => decodeAnsiCFuel f tl2 (byteChar (v1 * 16 + v2) :: acc)
        | some v1, none => decodeAnsiCFuel f (h2 :: tl2) (Char.ofNat v1 :: acc)
        | _, _ => decodeAnsiCFuel f tl ('x' :: '\\' :: acc)
      | h1 :: tl2 =>
        match hexDigitVal h1 with
        | some v1 => decodeAnsiCFuel f tl2 (Char.ofNat v1 :: acc)
        | none => decodeAnsiCFuel f tl ('x' :: '\\' :: acc)
      | [] => decodeAnsiCFuel f [] ('x' :: '\\' :: acc)
    | 'c' :: '\\' :: '\\' :: tl => decodeAnsiCFuel f tl (Char.ofNat 28 :: acc)
    | 'c' :: c :: tl => decodeAnsiCFuel f tl (Char.ofNat (if c == '?' then 127 else c.toUpper.toNat % 32) :: acc)
    | c :: tl =>
      if isOctalDigit c then
        let (v, tl') := takeOctalChars 2 (c.toNat - '0'.toNat) tl
        decodeAnsiCFuel f tl' (byteChar (v % 256) :: acc)
      else
        let digits := if c == 'u' || c == 'U' then (tl.take (if c == 'u' then 4 else 8)).takeWhile (hexDigitVal · |>.isSome) else []
        if digits.isEmpty then decodeAnsiCFuel f tl (c :: '\\' :: acc)
        else decodeAnsiCFuel f (tl.drop digits.length) (Char.ofNat (digits.foldl (fun v d => v * 16 + (hexDigitVal d).getD 0) 0) :: acc)
  | f + 1, c :: rest, acc => decodeAnsiCFuel f rest (c :: acc)

def decodeAnsiC (raw : String) : String :=
  let cs := raw.toList
  decodeAnsiCFuel (cs.length + 1) cs []

def scanAnsiCRaw (st : PSt) : Except SynErr (String × PSt) := do
  let mut cur := st
  let mut acc : List Char := []
  for _ in [0:loopFuel st] do
    match pPeek cur with
    | none => throw { pos := st.pos, msg := "unterminated $'...'", incomplete := true }
    | some '\'' => return (decodeAnsiC (String.ofList acc.reverse), pAdv cur)
    | some '\\' =>
      match pPeekAt cur 1 with
      | none => throw { pos := st.pos, msg := "unterminated $'...'", incomplete := true }
      | some ch =>
        acc := ch :: '\\' :: acc
        cur := pAdv cur 2
    | some c =>
      acc := c :: acc
      cur := pAdv cur
  throw { pos := st.pos, msg := "unterminated $'...'", incomplete := true }

def scanSkipHdQueue (queue : List (String × Bool)) (st : PSt) : Except SynErr PSt := do
  let mut cur := st
  for (delim, stripTabs) in queue do
    let (_, cur') ← readSingleHD delim stripTabs cur
    cur := cur'
  return cur

inductive Place where
  | start | args | name | loopVar | loopDo | subject | caseIn | arm | pattern | test | plain | brace
  deriving DecidableEq

structure Level where
  place : Place := .start
  quoted : Bool := false
  literal : Bool := false
  word : Bool := false
  cases : Nat := 0

def keywordFrom (cs : Array Char) : Nat → Nat → String → String
  | 0, _, _ => ""
  | f + 1, i, acc =>
    match cs[i]? with
    | none => acc
    | some c =>
      if isWordBreak c then acc
      else if c == '\'' || c == '"' || c == '\\' || c == '$' || c == '`' then ""
      else keywordFrom cs f (i + 1) (acc.push c)

def keywordAt (s : PSt) : String := keywordFrom s.cs 9 s.pos ""

theorem keywordAt_quote (s : PSt) (h : pPeekAt s 0 = some '"') : keywordAt s = "" := by
  have first : s.cs[s.pos]? = some '"' := by
    simp only [pPeekAt, Nat.add_zero] at h
    split at h
    · rename_i inside
      simpa [inside] using h
    · simp at h
  simp [keywordAt, keywordFrom, first, isWordBreak]

def wordIs (cs : Array Char) : List Char → Nat → Bool
  | [], i => cs[i]?.all isWordBreak
  | c :: rest, i => cs[i]? == some c && wordIs cs rest (i + 1)

def mayBeKeyword (s : PSt) : Bool :=
  let next := s.cs[s.pos + 1]?.getD ' '
  match s.cs[s.pos]?.getD ' ' with
  | '{' | '}' | '!' => true
  | 'c' => next == 'a' || next == 'o'
  | 'e' => next == 's' || next == 'l'
  | 'f' => next == 'u' || next == 'o' || next == 'i'
  | 's' => next == 'e'
  | '[' => next == '['
  | 'i' => next == 'f'
  | 't' => next == 'h' || next == 'i'
  | 'w' => next == 'h'
  | 'u' => next == 'n'
  | 'd' => next == 'o'
  | '-' => next == 'p' || next == '-'
  | _ => false

def Level.enter (l : Level) (s : PSt) : Level :=
  let l := { l with word := true }
  match l.place with
  | .start =>
    if !mayBeKeyword s then { l with place := .args }
    else if wordIs s.cs ['c', 'a', 's', 'e'] s.pos then { l with place := .subject, cases := l.cases + 1 }
    else
    let w := keywordAt s
    if w == "" then { l with place := .args }
    else if w == "esac" && l.cases > 0 then { l with cases := l.cases - 1 }
    else if w == "function" then { l with place := .name }
    else if w == "for" || w == "select" then { l with place := .loopVar }
    else if w == "[[" then { l with place := .test }
    else if ["if", "then", "elif", "else", "fi", "while", "until", "do", "done", "{", "}", "!", "time", "-p", "--", "coproc"].contains w then l
    else { l with place := .args }
  | .name => { l with place := .start }
  | .loopVar => { l with place := .loopDo }
  | .loopDo => { l with place := if wordIs s.cs ['d', 'o'] s.pos then .start else .args }
  | .subject => { l with place := .caseIn }
  | .caseIn => { l with place := if wordIs s.cs ['i', 'n'] s.pos then .arm else .args }
  | .arm => if wordIs s.cs ['e', 's', 'a', 'c'] s.pos then { l with place := .start, cases := l.cases - 1 } else { l with place := .pattern }
  | .test => if wordIs s.cs [']', ']'] s.pos then { l with place := .start } else l
  | _ => l

theorem Level.enter_args (l : Level) (s : PSt) (h : l.place = .args) :
    l.enter s = { l with word := true } := by
  simp [Level.enter, h]

def Level.next (l : Level) : Level :=
  { l with word := false, place := if l.place == .args || l.place == .loopDo then .start else l.place }

theorem Level.next_ready (l : Level) : l.next.place ≠ .args ∧ l.next.cases = l.cases := by
  constructor
  · cases h : l.place <;> simp [Level.next, h]
  · simp [Level.next]

def Level.redirect (l : Level) : Level :=
  { l with word := false, place := if l.place == .start then .args else l.place }

theorem Level.redirect_not_start (l : Level) : l.redirect.place ≠ .start := by
  cases h : l.place <;> simp [Level.redirect, h]

def Level.inText (l : Level) : Bool :=
  l.quoted || match l.place with
    | .brace => true
    | _ => false

theorem Level.inText_exact (l : Level) : l.inText = true ↔ l.quoted = true ∨ l.place = .brace := by
  unfold Level.inText
  cases l.place <;> simp

def Level.fresh : Level := {}

def Level.plain : Level := { place := .plain }

theorem Level.new_outside_text : Level.fresh.inText = false ∧ Level.plain.inText = false := by
  decide

@[inline] def Level.begin (l : Level) (s : PSt) : Level :=
  if l.inText || l.word then l else l.enter s

theorem Level.begin_once (l : Level) (s : PSt) (h : l.word = true) : l.begin s = l := by
  simp [Level.begin, h]

def charBefore (start : Nat) (s : PSt) : Char :=
  if s.pos ≤ start then ' ' else s.cs[s.pos - 1]?.getD ' '

theorem charBefore_start (s : PSt) : charBefore s.pos s = ' ' := by
  simp [charBefore]

@[inline] def isPlainChar (c : Char) : Bool :=
  (c >= 'a' && c <= 'z') || (c >= '-' && c <= '9') || (c >= 'A' && c <= 'Z') || c == '_'

theorem isPlainChar_special (c : Char) (h : c ∈ "\n\\'\"#<>$()};&| \t\r`".toList) : isPlainChar c = false := by
  simp at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

def plainEnd (cs : Array Char) (blanks : Bool) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i =>
    match cs[i]? with
    | none => i
    | some c =>
      if isPlainChar c || (blanks && c == ' ' && cs[i + 1]?.any isPlainChar) then plainEnd cs blanks f (i + 1)
      else i

theorem plainEnd_forward (cs : Array Char) (blanks : Bool) (f i : Nat) : i ≤ plainEnd cs blanks f i := by
  induction f generalizing i with
  | zero => simp [plainEnd]
  | succ f ih =>
    unfold plainEnd
    split
    · exact Nat.le_refl i
    · split
      · exact Nat.le_trans (Nat.le_succ i) (ih (i + 1))
      · exact Nat.le_refl i

theorem plainEnd_only_plain (cs : Array Char) (blanks : Bool) (f i j : Nat) (from_i : i ≤ j)
    (before : j < plainEnd cs blanks f i) :
    ∃ c, cs[j]? = some c ∧ (isPlainChar c = true ∨ (blanks = true ∧ c = ' ')) := by
  induction f generalizing i with
  | zero => simp [plainEnd] at before; omega
  | succ f ih =>
    unfold plainEnd at before
    split at before
    · omega
    · rename_i c here
      split at before
      · rename_i plain
        by_cases same : j = i
        · subst same
          refine ⟨c, here, ?_⟩
          simp at plain
          rcases plain with plain | plain
          · exact .inl plain
          · exact .inr plain.1
        · exact ih (i + 1) (by omega) before
      · omega

def skipPlain (f : Nat) (blanks : Bool) (st : PSt) : PSt :=
  { st with pos := plainEnd st.cs blanks f (st.pos + 1) }

theorem skipPlain_moves (f : Nat) (blanks : Bool) (st : PSt) :
    st.pos < (skipPlain f blanks st).pos ∧ (skipPlain f blanks st).cs = st.cs :=
  ⟨plainEnd_forward st.cs blanks f (st.pos + 1), rfl⟩

def easyEnd (cs : Array Char) : Nat → Bool → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, inDq, i =>
    match cs[i]? with
    | none => none
    | some c =>
      if c == 'c' && cs[i + 1]?.getD ' ' == 'a' then none
      else if c >= '*' then
        if c == '\\' || c == '`' || c == '<' then none else easyEnd cs f inDq (i + 1)
      else if c == ')' then if inDq then none else some i
      else if c == '"' then easyEnd cs f (!inDq) (i + 1)
      else if c == '(' || c == '\'' || c == '#' then none
      else if c == '$' then
        let next := cs[i + 1]?.getD ' '
        if next == '(' || next == '{' || next == '\'' then none else easyEnd cs f inDq (i + 1)
      else easyEnd cs f inDq (i + 1)

theorem easyEnd_closes (cs : Array Char) (f : Nat) (inDq : Bool) (i j : Nat) (h : easyEnd cs f inDq i = some j) :
    i ≤ j ∧ cs[j]? = some ')' := by
  induction f generalizing i inDq with
  | zero => simp [easyEnd] at h
  | succ f ih =>
    unfold easyEnd at h
    have : ∀ q, easyEnd cs f q (i + 1) = some j → i ≤ j ∧ cs[j]? = some ')' :=
      fun q step => ⟨Nat.le_of_succ_le (ih q (i + 1) step).1, (ih q (i + 1) step).2⟩
    grind

def easyCase (cs : Array Char) : Nat → Place → Bool → Bool → Bool → Nat → Option (Nat × Bool)
  | 0, _, _, _, _, _ => none
  | f + 1, place, word, inDq, again, i =>
    match cs[i]? with
    | none => none
    | some c =>
      let next := cs[i + 1]?.getD ' '
      let inWord := fun (_ : Unit) =>
        if word then easyCase cs f place true (c == '"') again (i + 1)
        else match place with
          | .subject => easyCase cs f .caseIn true (c == '"') again (i + 1)
          | .caseIn => if wordIs cs ['i', 'n'] i then easyCase cs f .arm true false again (i + 2) else none
          | .arm =>
            if wordIs cs ['e', 's', 'a', 'c'] i then easyCase cs f .start true false again (i + 4)
            else easyCase cs f .pattern true (c == '"') again (i + 1)
          | _ => easyCase cs f place true (c == '"') again (i + 1)
      if isPlainChar c then
        if inDq then easyCase cs f place true true again (i + 1)
        else if (c == 'c' && next == 'a' && (place == .start || place == .args)) || (c == 'e' && next == 's' && place == .args) then none
        else inWord ()
      else if c == '\\' || c == '`' || (c == '$' && (next == '(' || next == '{' || next == '\'')) then none
      else if inDq then if c == '(' || c == ')' then none else easyCase cs f place true (c != '"') again (i + 1)
      else match c with
        | ' ' | '\n' | '\t' | '\r' => easyCase cs f place false false again (i + 1)
        | '<' | '\'' | '#' => none
        | '(' => if place == .arm && !word then easyCase cs f .pattern false false again (i + 1) else none
        | ')' =>
          if place == .start then some (i, again)
          else if place == .pattern then easyCase cs f .args false false true (i + 1)
          else none
        | ';' =>
          if place == .args && (next == ';' || next == '&') then easyCase cs f .arm false false again (i + 2)
          else if place == .start || place == .args then easyCase cs f place false false again (i + 1)
          else none
        | '|' | '&' | '>' =>
          if place == .start || place == .args || (c == '|' && place == .pattern) then easyCase cs f place false false again (i + 1)
          else none
        | _ => inWord ()

theorem easyCase_closes (cs : Array Char) (f : Nat) (place : Place) (word inDq again : Bool) (i j : Nat) (seen : Bool)
    (h : easyCase cs f place word inDq again i = some (j, seen)) : i ≤ j ∧ cs[j]? = some ')' := by
  induction f generalizing place word inDq again i with
  | zero => simp [easyCase] at h
  | succ f ih =>
    have : ∀ p w q a n, easyCase cs f p w q a (i + n) = some (j, seen) → i ≤ j ∧ cs[j]? = some ')' :=
      fun p w q a n step => ⟨Nat.le_trans (Nat.le_add_right i n) (ih p w q a (i + n) step).1, (ih p w q a (i + n) step).2⟩
    unfold easyCase at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | contradiction
      | exact this _ _ _ _ _ h
      | grind

def scanCmdSubBody (st : PSt) : Except SynErr (String × PSt) :=
  let start := st.pos
  let rec go : Nat → PSt → Level → List Level → List (String × Bool) → Except SynErr (String × PSt)
    | 0, _, _, _, _ => .error { pos := start, msg := "unterminated $(...)", incomplete := true }
    | f + 1, s, top, rest, hdQ =>
    let inDq := top.quoted
    let text := top.inText
    match s.cs[s.pos]? with
    | none => .error { pos := start, msg := "unterminated $(...)", incomplete := true }
    | some '\n' =>
      let top := if text then top else top.next
      if !inDq && !hdQ.isEmpty then do
        let s' ← scanSkipHdQueue hdQ (pAdv s)
        go f s' top rest []
      else
        go f (pAdv s) top rest hdQ
    | some '\\' =>
      match pPeekAt s 1 with
      | none => .error { pos := s.pos, msg := "trailing backslash in $(...)", incomplete := true }
      | some c =>
        let top := if c == '\n' then top else top.begin s
        go f (pAdv s 2) top rest hdQ
    | some '\'' =>
      if inDq || top.literal then
        go f (pAdv s) top rest hdQ
      else
        let rec sq : Nat → PSt → Except SynErr PSt
          | 0, _ => .error { pos := s.pos, msg := "unterminated single quote in $(...)", incomplete := true }
          | g + 1, t =>
            match pPeek t with
            | none => .error { pos := s.pos, msg := "unterminated single quote in $(...)", incomplete := true }
            | some '\'' => .ok (pAdv t)
            | some _ => sq g (pAdv t)
        let top := top.begin s
        do
          let s' ← sq (loopFuel s) (pAdv s)
          go f s' top rest hdQ
    | some '"' =>
      let top := top.begin s
      go f (skipPlain f (!inDq) s) { top with quoted := !inDq } rest hdQ
    | some '#' =>
      if !text && !top.word then
        go f (pSkipComment (pAdv s)) top rest hdQ
      else
        go f (pAdv s) top rest hdQ
    | some '<' =>
      if text then go f (pAdv s) top rest hdQ
      else if pPeekAt s 1 != some '<' || top.place == .plain || top.place == .test then go f (pAdv s) top.redirect rest hdQ
      else if pPeekAt s 2 == some '<' then go f { pAdv s 3 with recheck := true } top.redirect rest hdQ
      else
        let (stripTabs, afterOp) :=
          if pPeekAt s 2 == some '-' then (true, pAdv s 3)
          else (false, pAdv s 2)
        do
          let (delim, _exp, s') ← readHeredocDelim afterOp
          go f s' top.redirect rest (hdQ ++ [(delim, stripTabs)])
    | some '>' => go f (pAdv s) (if text then top else top.redirect) rest hdQ
    | some '$' =>
      match pPeekAt s 1 with
      | some '(' =>
        let top := top.begin s
        if pPeekAt s 2 == some '(' then go f (pAdv s 3) .plain (.plain :: top :: rest) hdQ
        else go f (pAdv s 2) .fresh (top :: rest) hdQ
      | some '{' =>
        let top := top.begin s
        go f (pAdv s 2) { place := .brace, literal := inDq || top.literal } (top :: rest) hdQ
      | some '\'' =>
        if inDq || top.literal then go f (pAdv s) top rest hdQ
        else
          let top := top.begin s
          do
            let (_, s') ← scanAnsiCRaw (pAdv s 2)
            go f { s' with recheck := true } top rest hdQ
      | _ =>
        let top := top.begin s
        go f (skipPlain f false s) top rest hdQ
    | some '(' =>
      let prev := charBefore start s
      if text then go f { pAdv s with recheck := true } top rest hdQ
      else if top.place == .arm && !top.word then go f (pAdv s) { top with place := .pattern } rest hdQ
      else if !top.word && (prev == '<' || prev == '>') then
        let top := top.begin s
        go f (pAdv s) .fresh (top :: rest) hdQ
      else if (top.place == .start || top.place == .args || top.place == .loopVar) &&
          !(top.word && (prev == '=' || prev == '@' || prev == '!' || prev == '+' || prev == '*' || prev == '?')) then
        let arith := pPeekAt s 1 == some '(' && !top.word && top.place != .args
        go f (pAdv s) (if arith then .plain else .fresh) ({ top with place := .start, word := false } :: rest) hdQ
      else go f (pAdv s) .plain ({ top with word := true } :: rest) hdQ
    | some ')' =>
      if text then go f { pAdv s with recheck := true } top rest hdQ
      else if top.place == .pattern then go f { pAdv s with recheck := true } { top with place := .start, word := false } rest hdQ
      else if top.cases > 0 then .error { pos := s.pos, msg := "syntax error near ')': expected 'esac'", incomplete := false }
      else
        match rest with
        | [] =>
          let body := pSlice s start s.pos
          .ok (body, { pAdv s with recheck := false, subs := if s.recheck then body :: s.subs else s.subs })
        | top :: rest => go f (pAdv s) top rest hdQ
    | some '}' =>
      match top.place == .brace && !inDq, rest with
      | true, top :: rest => go f (pAdv s) top rest hdQ
      | _, _ =>
        let top := top.begin s
        go f (pAdv s) top rest hdQ
    | some ';' =>
      if text then go f (pAdv s) top rest hdQ
      else if top.cases > 0 && (pPeekAt s 1 == some ';' || pPeekAt s 1 == some '&') then
        go f (pAdv s 2) { top with place := .arm, word := false } rest hdQ
      else go f (pAdv s) top.next rest hdQ
    | some '&' | some '|' =>
      let prev := charBefore start s
      go f (pAdv s) (if text || (!top.word && (prev == '<' || prev == '>')) then top else top.next) rest hdQ
    | some ' ' | some '\t' | some '\r' => go f (pAdv s) (if text || !top.word then top else { top with word := false }) rest hdQ
    | some '`' => do
      let rec bt : Nat → PSt → Except SynErr PSt
        | 0, _ => .error { pos := s.pos, msg := "unterminated backtick in $(...)", incomplete := true }
        | g + 1, t =>
          match pPeek t with
          | none => .error { pos := s.pos, msg := "unterminated backtick in $(...)", incomplete := true }
          | some '\\' =>
            if pPeekAt t 1 == none then .error { pos := t.pos, msg := "trailing backslash", incomplete := true }
            else bt g (pAdv t 2)
          | some '`' => .ok (pAdv t)
          | some _ => bt g (pAdv t)
      let top := top.begin s
      let s' ← bt (loopFuel s) (pAdv s)
      go f s' top rest hdQ
    | some _ =>
      let top := top.begin s
      go f (skipPlain f (text || top.place == .args) s) top rest hdQ
  match if wordIs st.cs ['c', 'a', 's', 'e'] start then easyCase st.cs (loopFuel st) .subject true false st.recheck (start + 4)
    else (easyEnd st.cs (loopFuel st) false start).map (·, st.recheck) with
  | some (i, again) =>
    let body := pSlice st start i
    .ok (body, { st with pos := i + 1, recheck := false, subs := if again then body :: st.subs else st.subs })
  | none => go (loopFuel st) st .fresh [] []

def scanBacktickBody (st : PSt) (inDq : Bool := false) : Except SynErr (String × PSt) :=
  let start := st.pos
  let rec go : Nat → PSt → List Char → Except SynErr (String × PSt)
    | 0, _, _ => .error { pos := start, msg := "unterminated backtick", incomplete := true }
    | f + 1, s, acc =>
    match pPeek s with
    | none => .error { pos := start, msg := "unterminated backtick", incomplete := true }
    | some '`' => .ok (String.ofList acc.reverse, pAdv s)
    | some '\\' =>
      match pPeekAt s 1 with
      | some '$' => go f (pAdv s 2) ('$' :: acc)
      | some '`' => go f (pAdv s 2) ('`' :: acc)
      | some '\\' => go f (pAdv s 2) ('\\' :: acc)
      | some '\n' => go f (pAdv s 2) acc
      | some c => go f (pAdv s 2) (if inDq && c == '"' then c :: acc else c :: '\\' :: acc)
      | none => .error { pos := s.pos, msg := "trailing backslash in backtick", incomplete := true }
    | some c => go f (pAdv s) (c :: acc)
  go (loopFuel st) st []

def scanIdentEnd (st : PSt) : PSt :=
  let rec go : Nat → PSt → PSt
    | 0, s => s
    | f + 1, s =>
      match pPeek s with
      | some ch => if isIdentChar ch then go f (pAdv s) else s
      | none => s
  go (loopFuel st) st
where
  sized (name : String) : SPart := if name == "@" || name == "*" then .param "#" "" [] else .param name "#len" []
  sliced (inDq : Bool) (whole : String → List SPart → SPart) (spec : List SPart) : SPart :=
    let spec := spec.map fun p => match p with | .sq t => .lit (if inDq then t else "'" ++ t ++ "'") | p => p
    match whole ":sub" spec with
    | .param name _ (_ :: _) => .substr name spec
    | p => if spec.isEmpty then .each (whole "" []) ":" [] [] else p

def scanDigitsEnd (st : PSt) : PSt :=
  let rec go : Nat → PSt → PSt
    | 0, s => s
    | f + 1, s =>
      match pPeek s with
      | some ch => if ch.isDigit then go f (pAdv s) else s
      | none => s
  go (loopFuel st) st

def scanDollarShort (st : PSt) : Except SynErr (SPart × PSt) :=
  match pPeek st with
  | none => .ok (.lit "$", st)
  | some c =>
    if isSpecialParamChar c then
      .ok (.param (String.singleton c) "" [], pAdv st)
    else if isIdentStart c then
      let start := st.pos
      let s' := scanIdentEnd (pAdv st)
      .ok (.param (pSlice s' start s'.pos) "" [], s')
    else
      .ok (.lit "$", st)

def expandAssignTilde (colons : Bool) (ps : List SPart) (start : Bool := true) (inner : Bool := true) : List SPart :=
  let lit := fun (acc : List Char) => if acc.isEmpty then [] else [SPart.lit (String.ofList acc.reverse)]
  let rec go (last : Bool) : List Char → Bool → Option (List Char) → List Char → List SPart
    | [], _, none, acc => lit acc
    | [], _, some user, acc => if last then lit acc ++ [.tilde (String.ofList user.reverse)] else lit (user ++ '~' :: acc)
    | c :: cs, free, none, acc =>
      if free && c == '~' then go last cs false (some []) acc
      else go last cs (colons && c == ':') none (c :: acc)
    | c :: cs, _, some user, acc =>
      if c == '/' || c == ':' then
        lit acc ++ .tilde (String.ofList user.reverse) :: go last cs (colons && c == ':') none [c]
      else if c.isAlphanum || c == '_' || c == '-' || c == '.' || c == '+' then go last cs false (some (c :: user)) acc
      else go last cs false none (c :: user ++ '~' :: acc)
  let isElse := fun (op : String) => inner && (op.endsWith "-" || op.endsWith "+")
  match ps with
  | [] => []
  | .lit s :: rest =>
    if start || colons then go rest.isEmpty s.toList start none [] ++ expandAssignTilde colons rest false inner else ps
  | .param name op arg :: rest =>
    if !colons then ps
    else .param name op (if isElse op then expandAssignTilde true arg else arg) :: expandAssignTilde colons rest false inner
  | .arrElem name idx op arg :: rest =>
    if !colons then ps
    else .arrElem name idx op (if isElse op then expandAssignTilde true arg else arg) :: expandAssignTilde colons rest false inner
  | p :: rest => if colons then p :: expandAssignTilde colons rest false inner else ps
where
  given (op : String) (arg : List SPart) : List SPart :=
    let arg := expandAssignTilde false arg
    if !op.endsWith "=" then arg else arg.map fun p => match p with
      | .param _ _ _ | .arrElem _ _ _ _ => (expandAssignTilde true [p] false).headD p
      | p => p

def splitAssignEq (s : String) : Option (String × String) :=
  let rec go (acc : List Char) : List Char → Option (String × String)
    | [] => none
    | '=' :: rest => some (String.ofList acc.reverse, String.ofList rest)
    | c :: rest => go (c :: acc) rest
  go [] s.toList

def appendName (k : String) : Option String :=
  if k.back == '+' then some (k.dropEnd 1).toString else none

mutual
def scanArithPartsF : Nat → PSt → Except SynErr (List SPart × PSt)
  | 0, st => .error (fuelErr st)
  | fuel + 1, st =>
  let start := st.pos
  let rec go : Nat → PSt → Nat → Nat → List SPart → Except SynErr (List SPart × PSt)
    | 0, s, _, _, _ => .error (fuelErr s)
    | f + 1, s, depth, litStart, acc =>
    let flush (cur : PSt) (a : List SPart) :=
      if cur.pos > litStart then .lit (pSlice cur litStart cur.pos) :: a else a
    match pPeek s with
    | none => .error { pos := start, msg := "unterminated $((...))", incomplete := true }
    | some ')' =>
      if depth == 0 && pPeekAt s 1 == some ')' then
        .ok ((flush s acc).reverse, pAdv s 2)
      else if depth > 0 then
        go f (pAdv s) (depth - 1) litStart acc
      else
        go f (pAdv s) 0 litStart acc
    | some '(' =>
      go f (pAdv s) (depth + 1) litStart acc
    | some '$' =>
      let a' := flush s acc
      match pPeekAt s 1 with
      | some '(' =>
        if pPeekAt s 2 == some '(' then do
          let (ps, s') ← scanArithPartsF f (pAdv s 3)
          go f s' depth s'.pos (.arith ps :: a')
        else do
          let (src, s') ← scanCmdSubBody (pAdv s 2)
          go f s' depth s'.pos (.cmdSub src :: a')
      | some '[' => do
        let (ps, s') ← scanBracketExprF f (pAdv s 2)
        go f s' depth s'.pos (.arith ps :: a')
      | some '{' => do
        let (p, s') ← scanParamBraceF f true (pAdv s 2)
        go f s' depth s'.pos (p :: a')
      | some c =>
        if isIdentStart c || isSpecialParamChar c then do
          let (p, s') ← scanDollarShort (pAdv s)
          go f s' depth s'.pos (p :: a')
        else
          go f (pAdv s) depth litStart acc
      | none =>
        go f (pAdv s) depth litStart acc
    | some '`' =>
      let a' := flush s acc
      do
        let (src, s') ← scanBacktickBody (pAdv s)
        go f s' depth s'.pos (.cmdSub src :: a')
    | some '\\' =>
      if pPeekAt s 1 == none then
        .error { pos := s.pos, msg := "trailing backslash in $((...))", incomplete := true }
      else
        go f (pAdv s 2) depth litStart acc
    | some _ =>
      go f (pAdv s) depth litStart acc
  go fuel st 0 start []

def joinName : Nat → Bool → List Char → PSt → String × Bool × PSt
  | 0, quoted, acc, st => (String.ofList acc.reverse, quoted, st)
  | f + 1, quoted, acc, st =>
    match pPeek st with
    | some '"' => joinName f (!quoted) acc (pAdv st)
    | some c => if isIdentChar c then joinName f quoted (c :: acc) (pAdv st) else (String.ofList acc.reverse, quoted, st)
    | none => (String.ofList acc.reverse, quoted, st)

def reopen (quoted : Bool) (st : PSt) : PSt :=
  if quoted then { st with cs := st.cs.set! (st.pos - 1) '"', pos := st.pos - 1 } else st

def keepDollarQuote : List Char → List Char
  | '\\' :: c :: cs => '\\' :: c :: keepDollarQuote cs
  | '$' :: '\'' :: cs => '\\' :: '$' :: '\'' :: keepDollarQuote cs
  | '$' :: '"' :: cs =>
    if (cs.dropWhile (· == '"')).head?.any fun c => isIdentStart c || c == '{' then '"' :: keepDollarQuote ('$' :: cs)
    else '$' :: keepDollarQuote ('"' :: cs)
  | c :: cs => c :: keepDollarQuote cs
  | [] => []
termination_by l => l.length

def spliceAnsiC (t : String) (after : PSt) : PSt :=
  let new := keepDollarQuote t.toList
  let start := after.pos - new.length
  { after with cs := new.zipIdx.foldl (fun cs (c, i) => cs.set! (start + i) c) after.cs, pos := start }

def scanBraceExprF : Nat → Bool → (Char → Bool) → PSt → Except SynErr (List SPart × PSt)
  | 0, _, _, st => .error (fuelErr st)
  | fuel + 1, inDq, stopOn, st =>
  let rec go : Nat → PSt → List SPart → List Char → (held : Int := 0) → Except SynErr (List SPart × PSt)
    | 0, s, _, _, _ => .error (fuelErr s)
    | f + 1, s, acc, litAcc, held =>
    let flush (la : List Char) (a : List SPart) :=
      if la.isEmpty then a else .lit (String.ofList la.reverse) :: a
    match pPeek s with
    | none => .error { pos := st.pos, msg := "unterminated ${...}", incomplete := true }
    | some '}' =>
      if s.pos < held then go f (pAdv s) acc ('}' :: litAcc) held
      else .ok ((flush litAcc acc).reverse, s)
    | some '\'' => do
      if s.pos < held then go f (pAdv s) acc ('\'' :: litAcc) held
      else
        let (t, s') ← scanSqRaw (pAdv s)
        if inDq then go f (pAdv s) acc ('\'' :: litAcc) s'.pos
        else go f s' (.sq t :: flush litAcc acc) []
    | some '"' => do
      let (ps, s') ← scanDoubleQuotePartsF f (pAdv s)
      let joined := match inDq && (s'.cs[s'.pos - 2]?).any isIdentChar, ps.getLast? with
        | true, some (.param name "" []) =>
          if name.toList.head?.any isIdentStart then
            let (more, quoted, s'') := joinName f false [] s'
            if more.isEmpty then none else some (ps.dropLast ++ [.param (name ++ more) "" []], reopen quoted s'')
          else none
        | _, _ => none
      match joined with
      | none => go f s' (.dq ps :: flush litAcc acc) [] held
      | some (ps, s') => go f s' (.dq ps :: flush litAcc acc) [] held
    | some '\\' =>
      match pPeekAt s 1 with
      | some '\n' => go f (pAdv s 2) acc litAcc held
      | some ch =>
        if !inDq then go f (pAdv s 2) (.sq (String.singleton ch) :: flush litAcc acc) []
        else if ch == '\\' then go f (pAdv s 2) (.sq "\\" :: flush litAcc acc) [] held
        else if "$`\"}".contains ch then go f (pAdv s 2) acc (ch :: litAcc) held
        else go f (pAdv s 2) acc (ch :: '\\' :: litAcc) held
      | none => .error { pos := s.pos, msg := "trailing backslash in ${...}", incomplete := true }
    | some '$' =>
      let a' := flush litAcc acc
      match pPeekAt s 1 with
      | some '\'' =>
        if s.pos < held then go f (pAdv s) acc ('$' :: litAcc) held
        else do
          let (t, s') ← scanAnsiCRaw (pAdv s 2)
          if inDq && t.toList.any (fun c => "$`\"'}\\".toList.contains c) then go f (spliceAnsiC t s') a' [] held
          else go f s' (.sq t :: a') []
      | some '"' => go f (pAdv s) acc litAcc held
      | some '(' =>
        if pPeekAt s 2 == some '(' then do
          let (ps, s') ← scanArithPartsF f (pAdv s 3)
          go f s' (.arith ps :: a') [] held
        else do
          let (src, s') ← scanCmdSubBody (pAdv s 2)
          go f s' (.cmdSub src :: a') [] held
      | some '[' => do
        let (ps, s') ← scanBracketExprF f (pAdv s 2)
        go f s' (.arith ps :: a') [] held
      | some '{' => do
        let (p, s') ← scanParamBraceF f inDq (pAdv s 2)
        go f s' (p :: a') [] held
      | some c =>
        if isIdentStart c || isSpecialParamChar c then do
          let (p, s') ← scanDollarShort (pAdv s)
          match inDq && isIdentStart c && pPeek s' == some '"', p with
          | true, .param name "" [] =>
            let (more, quoted, s'') := joinName f false [] s'
            if more.isEmpty then go f s' (p :: a') [] held
            else go f (reopen quoted s'') (.param (name ++ more) "" [] :: a') [] held
          | _, _ => go f s' (p :: a') [] held
        else
          go f (pAdv s) acc ('$' :: litAcc) held
      | none => go f (pAdv s) acc ('$' :: litAcc) held
    | some '`' => do
      let (src, s') ← scanBacktickBody (pAdv s)
      go f s' (.cmdSub src :: flush litAcc acc) [] held
    | some c =>
      if stopOn c then
        .ok ((flush litAcc acc).reverse, s)
      else
        go f (pAdv s) acc (c :: litAcc) held
  go fuel st [] []

def scanBracketExprF (fuel : Nat) (st : PSt) (inDq : Bool := false) : Except SynErr (List SPart × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let mut cur := st
  let mut depth : Nat := 0
  let mut acc : List SPart := []
  let mut litAcc : List Char := []
  let flush := fun (la : List Char) (a : List SPart) =>
    if la.isEmpty then a else .lit (String.ofList la.reverse) :: a
  for _ in [0:loopFuel st] do
    match pPeek cur with
    | none => throw { pos := st.pos, msg := "unterminated '['", incomplete := true }
    | some ']' =>
      if depth == 0 then return ((flush litAcc acc).reverse, pAdv cur)
      else
        depth := depth - 1
        litAcc := ']' :: litAcc
        cur := pAdv cur
    | some '[' =>
      depth := depth + 1
      litAcc := '[' :: litAcc
      cur := pAdv cur
    | some '$' =>
      let a' := flush litAcc acc
      acc := a'
      litAcc := []
      match pPeekAt cur 1 with
      | some '(' =>
        if pPeekAt cur 2 == some '(' then
          let (ps, cur') ← scanArithPartsF f (pAdv cur 3)
          acc := .arith ps :: acc
          cur := cur'
        else
          let (src, cur') ← scanCmdSubBody (pAdv cur 2)
          acc := .cmdSub src :: acc
          cur := cur'
      | some '[' =>
        let (ps, cur') ← scanBracketExprF f (pAdv cur 2)
        acc := .arith ps :: acc
        cur := cur'
      | some '{' =>
        let (p, cur') ← scanParamBraceF f false (pAdv cur 2)
        acc := p :: acc
        cur := cur'
      | some '\'' =>
        let (t, cur') ← scanAnsiCRaw (pAdv cur 2)
        acc := (if inDq then .dq [.sq t] else .sq t) :: acc
        cur := cur'
      | some c =>
        if isIdentStart c || isSpecialParamChar c then
          let (p, cur') ← scanDollarShort (pAdv cur)
          acc := p :: acc
          cur := cur'
        else
          litAcc := '$' :: litAcc
          cur := pAdv cur
      | none =>
        litAcc := '$' :: litAcc
        cur := pAdv cur
    | some '\\' =>
      acc := (pPeekAt cur 1).elim [] (fun c => if c == '\n' then [] else [.sq (String.singleton c)]) ++ flush litAcc acc
      litAcc := []
      cur := pAdv cur 2
    | some '\'' =>
      let (t, cur') ← scanSqRaw (pAdv cur)
      acc := .sq t :: flush litAcc acc
      litAcc := []
      cur := cur'
    | some '"' =>
      let (ps, cur') ← scanDoubleQuotePartsF f (pAdv cur)
      acc := .dq ps :: flush litAcc acc
      litAcc := []
      cur := cur'
    | some '`' =>
      let (src, cur') ← scanBacktickBody (pAdv cur)
      acc := .cmdSub src :: flush litAcc acc
      litAcc := []
      cur := cur'
    | some c =>
      litAcc := c :: litAcc
      cur := pAdv cur
  throw { pos := st.pos, msg := "unterminated '['", incomplete := true }

def scanParamBraceF : Nat → Bool → PSt → Except SynErr (SPart × PSt)
  | 0, _, st => .error (fuelErr st)
  | f + 1, inDq, st => do
  let isLen := pPeek st == some '#' &&
    (match pPeekAt st 1 with
     | some '}' | none => false
     | some c => isIdentStart c || isSpecialParamChar c)
  let isIndirect := !isLen && pPeek st == some '!' &&
    (match pPeekAt st 1 with
     | some '}' | none => false
     | some '-' => pPeekAt st 2 == some '}'
     | some c => isIdentStart c || isSpecialParamChar c)
  let s1 := if isLen || isIndirect then pAdv st else st
  let (name, s2) :=
    match pPeek s1 with
    | some c =>
      if c.isDigit then
        let start := s1.pos
        let s' := scanDigitsEnd (pAdv s1)
        (pSlice s' start s'.pos, s')
      else if isSpecialParamChar c then
        (String.singleton c, pAdv s1)
      else if isIdentStart c then
        let start := s1.pos
        let s' := scanIdentEnd (pAdv s1)
        (pSlice s' start s'.pos, s')
      else
        ("", s1)
    | none => ("", s1)
  if name.isEmpty then
    throw { pos := st.pos, msg := "bad substitution", incomplete := pEof s1 }
  let (idxOpt, s2b) ←
    if pPeek s2 == some '[' then do
      let (idxPs, sIdx) ← scanBracketExprF f (pAdv s2) inDq
      pure (some idxPs, sIdx)
    else
      pure (none, s2)
  if isLen then
    match idxOpt, pPeek s2b with
    | some idxPs, some '}' => return (.arrLen name idxPs, pAdv s2b)
    | none, some '}' => return (scanIdentEnd.sized name, pAdv s2b)
    | _, none => throw { pos := st.pos, msg := "unterminated ${#...}", incomplete := true }
    | _, _ => throw { pos := s2b.pos, msg := "bad substitution", incomplete := false }
  if isIndirect then
    match idxOpt, pPeek s2b with
    | some [.lit "@"], some '}' => return (.arrKeys name "@", pAdv s2b)
    | some [.lit "*"], some '}' => return (.arrKeys name "*", pAdv s2b)
    | none, some c@'@' | none, some c@'*' =>
      if pPeekAt s2b 1 == some '}' then return (.arrKeys (name ++ "*") (String.singleton c), pAdv s2b 2)
    | _, none => throw { pos := st.pos, msg := "unterminated ${!...}", incomplete := true }
    | _, _ => pure ()
  let through := fun (p : SPart) => if isIndirect then SPart.through p else p
  let whole := fun (op : String) (arg : List SPart) =>
    match idxOpt with
    | some idxPs => SPart.arrElem name idxPs op arg
    | none => .param name op arg
  let close := fun (p : SPart) (s3 : PSt) =>
    if pPeek s3 == some '}' then Except.ok (through p, pAdv s3)
    else .error { pos := st.pos, msg := "unterminated ${...}", incomplete := true }
  let orElse := fun (op : String) (s3 : PSt) => do
    let inDq := inDq && !op.endsWith "?"
    let (arg, s4) ← scanBraceExprF f inDq (fun _ => false) s3
    close (whole op (if inDq then arg else expandAssignTilde.given op arg)) s4
  match pPeek s2b with
  | none => throw { pos := st.pos, msg := "unterminated ${...}", incomplete := true }
  | some '}' => return (through (whole "" []), pAdv s2b)
  | some ':' =>
    match pPeekAt s2b 1 with
    | some c@'-' | some c@'=' | some c@'+' | some c@'?' => orElse (":" ++ String.singleton c) (pAdv s2b 2)
    | _ =>
      let (spec, s3) ← scanBraceExprF f true (fun _ => false) (pAdv s2b 1)
      close (scanIdentEnd.sliced inDq whole spec) s3
  | some c@'-' | some c@'=' | some c@'+' | some c@'?' => orElse (String.singleton c) (pAdv s2b 1)
  | some c@'%' | some c@'#' | some c@'^' | some c@',' =>
    let op := if pPeekAt s2b 1 == some c then String.ofList [c, c] else String.singleton c
    let (arg, s3) ← scanBraceExprF f false (fun _ => false) (pAdv s2b op.length)
    close (.each (whole "" []) op (expandAssignTilde false arg) []) s3
  | some '/' =>
    let mode := match pPeekAt s2b 1 with | some c => if "/#%".contains c then String.singleton c else "" | none => ""
    let s3 := pAdv s2b (1 + mode.length)
    let slash := mode == "/" && pPeek s3 == some '/'
    let (pat, s4) ← scanBraceExprF f false (· == '/') (if slash then pAdv s3 else s3)
    let pat := if slash then .lit "/" :: pat else if mode.isEmpty || mode == "/" then expandAssignTilde false pat else pat
    let (rep, s5) ← if pPeek s4 == some '/' then scanBraceExprF f false (fun _ => false) (pAdv s4) else pure ([], s4)
    close (.each (whole "" []) ("/" ++ mode) pat (expandAssignTilde false rep)) s5
  | some '@' =>
    match pPeekAt s2b 1 with
    | some '}' | none => close (.each (whole "" []) "@" [] []) (pAdv s2b)
    | some c => close (.each (whole "" []) ("@" ++ String.singleton c) [] []) (pAdv s2b 2)
  | some _ => throw { pos := s2b.pos, msg := "bad substitution", incomplete := false }

def scanDoubleQuotePartsF : Nat → PSt → Except SynErr (List SPart × PSt)
  | 0, st => .error (fuelErr st)
  | fuel + 1, st =>
  let rec go : Nat → PSt → List SPart → List Char → Except SynErr (List SPart × PSt)
    | 0, s, _, _ => .error (fuelErr s)
    | f + 1, s, acc, litAcc =>
    let flush (la : List Char) (a : List SPart) :=
      if la.isEmpty then a else .lit (String.ofList la.reverse) :: a
    match pPeek s with
    | none => .error { pos := st.pos, msg := "unterminated double quote", incomplete := true }
    | some '"' => .ok ((flush litAcc acc).reverse, pAdv s)
    | some '\\' =>
      match pPeekAt s 1 with
      | some '\n' => go f (pAdv s 2) acc litAcc
      | some '"' => go f (pAdv s 2) acc ('"' :: litAcc)
      | some '\\' => go f (pAdv s 2) acc ('\\' :: litAcc)
      | some '$' => go f (pAdv s 2) acc ('$' :: litAcc)
      | some '`' => go f (pAdv s 2) acc ('`' :: litAcc)
      | some ch => go f (pAdv s 2) acc (ch :: '\\' :: litAcc)
      | none => .error { pos := s.pos, msg := "trailing backslash in double quote", incomplete := true }
    | some '$' =>
      let a' := flush litAcc acc
      match pPeekAt s 1 with

      | some '(' =>
        if pPeekAt s 2 == some '(' then do
          let (ps, s') ← scanArithPartsF f (pAdv s 3)
          go f s' (.arith ps :: a') []
        else do
          let (src, s') ← scanCmdSubBody (pAdv s 2)
          go f s' (.cmdSub src :: a') []
      | some '[' => do
        let (ps, s') ← scanBracketExprF f (pAdv s 2)
        go f s' (.arith ps :: a') []
      | some '{' => do
        let (p, s') ← scanParamBraceF f true (pAdv s 2)
        go f s' (p :: a') []
      | some c =>
        if isIdentStart c || isSpecialParamChar c then do
          let (p, s') ← scanDollarShort (pAdv s)
          go f s' (p :: a') []
        else
          go f (pAdv s) acc ('$' :: litAcc)
      | none =>
        go f (pAdv s) acc ('$' :: litAcc)
    | some '`' => do
      let (src, s') ← scanBacktickBody (pAdv s) true
      go f s' (.cmdSub src :: flush litAcc acc) []
    | some c =>
      go f (pAdv s) acc (c :: litAcc)
  go fuel st [] []
end

def scanArithParts (st : PSt) : Except SynErr (List SPart × PSt) :=
  scanArithPartsF (nestFuel st) st

def scanParamBrace (st : PSt) (inDq : Bool := false) : Except SynErr (SPart × PSt) :=
  scanParamBraceF (nestFuel st) inDq st

def scanDoubleQuoteParts (st : PSt) : Except SynErr (List SPart × PSt) :=
  scanDoubleQuotePartsF (nestFuel st) st

def readSWord (st : PSt) (value : Bool := false) (named : Bool := true) (inner : Bool := false) : Except SynErr (SWord × PSt) := do
  let start := st.pos
  let mut cur := st
  let mut acc : List SPart := []
  let mut litAcc : List Char := []
  let mut sawAny := false
  let flush := fun (la : List Char) (a : List SPart) =>
    if la.isEmpty then a else .lit (String.ofList la.reverse) :: a
  for _ in [0:loopFuel st] do
    match pPeek cur with
    | none => break
    | some c =>
      if c == '<' && pPeekAt cur 1 == some '(' then
        sawAny := true
        acc := flush litAcc acc
        litAcc := []
        let (src, cur') ← scanCmdSubBody (pAdv cur 2)
        acc := .procSubIn src :: acc
        cur := cur'
      else if c == '>' && pPeekAt cur 1 == some '(' then
        sawAny := true
        acc := flush litAcc acc
        litAcc := []
        let (src, cur') ← scanCmdSubBody (pAdv cur 2)
        acc := .procSubOut src :: acc
        cur := cur'
      else if (c == '@' || c == '!' || c == '+' || c == '*' || c == '?') && pPeekAt cur 1 == some '(' && pPeekAt cur 2 != some ')' then
        sawAny := true
        let mut t := pAdv cur 2
        let mut depth : Nat := 1
        litAcc := '(' :: c :: litAcc
        for _ in [0:loopFuel st] do
          match pPeek t with
          | none => break
          | some d =>
            t := pAdv t
            litAcc := d :: litAcc
            if d == '(' then depth := depth + 1
            else if d == ')' then
              depth := depth - 1
              if depth == 0 then break
        cur := t
      else if isWordBreak c then break
      else if c == '\'' then
        sawAny := true
        acc := flush litAcc acc
        litAcc := []
        let (s, cur') ← scanSqRaw (pAdv cur)
        acc := .sq s :: acc
        cur := cur'
      else if c == '"' then
        sawAny := true
        acc := flush litAcc acc
        litAcc := []
        let (ps, cur') ← scanDoubleQuoteParts (pAdv cur)
        acc := .dq ps :: acc
        cur := cur'
      else if c == '\\' then
        match pPeekAt cur 1 with
        | some '\n' =>
          cur := pAdv cur 2
        | some ch =>
          sawAny := true
          acc := flush litAcc acc
          litAcc := []
          acc := .sq (String.singleton ch) :: acc
          cur := pAdv cur 2
        | none =>
          throw { pos := cur.pos, msg := "trailing backslash", incomplete := true }
      else if c == '$' then
        sawAny := true
        match pPeekAt cur 1 with
        | some '\'' =>
          acc := flush litAcc acc
          litAcc := []
          let (decoded, cur') ← scanAnsiCRaw (pAdv cur 2)
          acc := .sq decoded :: acc
          cur := cur'
        | some '"' => cur := pAdv cur
        | some '(' =>
          acc := flush litAcc acc
          litAcc := []
          if pPeekAt cur 2 == some '(' then
            let (ps, cur') ← scanArithParts (pAdv cur 3)
            acc := .arith ps :: acc
            cur := cur'
          else
            let (src, cur') ← scanCmdSubBody (pAdv cur 2)
            acc := .cmdSub src :: acc
            cur := cur'
        | some '[' =>
          acc := flush litAcc acc
          litAcc := []
          let (ps, cur') ← scanBracketExprF (nestFuel cur) (pAdv cur 2)
          acc := .arith ps :: acc
          cur := cur'
        | some '{' =>
          acc := flush litAcc acc
          litAcc := []
          let (p, cur') ← scanParamBrace (pAdv cur 2)
          acc := p :: acc
          cur := cur'
        | some nxt =>
          if isIdentStart nxt || isSpecialParamChar nxt then
            acc := flush litAcc acc
            litAcc := []
            let (p, cur') ← scanDollarShort (pAdv cur)
            acc := grown (pPeek cur') (fun _ => st.cs.any (· == '{') start cur.pos) p :: acc
            cur := cur'
          else
            litAcc := '$' :: litAcc
            cur := pAdv cur
        | none =>
          litAcc := '$' :: litAcc
          cur := pAdv cur
      else if c == '`' then
        sawAny := true
        acc := flush litAcc acc
        litAcc := []
        let (src, cur') ← scanBacktickBody (pAdv cur)
        acc := .cmdSub src :: acc
        cur := cur'
      else
        sawAny := true
        litAcc := c :: litAcc
        cur := pAdv cur
  let parts := (flush litAcc acc).reverse
  if !sawAny then
    throw { pos := start, msg := "expected word", incomplete := false }
  if !st.cs.any (· == '~') start cur.pos then return (parts, cur)
  if value then return (expandAssignTilde true parts, cur)
  if let some kept := homeAndColon (pPeek st) (pPeekAt st 1) (fun _ => pSlice st start cur.pos) parts then return (kept, cur)
  match parts with
  | .lit s :: rest =>
    match if named then splitAssignEq s else none with
    | some (k, v) =>
      let k' := (appendName k).getD k
      if isValidVarName (if k'.endsWith "]" then String.ofList (k'.toList.takeWhile (· != '[')) else k') then
        return (match expandAssignTilde true (.lit v :: rest) (inner := inner) with
          | .lit t :: more => .lit (k ++ "=" ++ t) :: more
          | tail => .lit (k ++ "=") :: tail, cur)
    | none => pure ()
  | _ => pure ()
  return (expandAssignTilde false parts, cur)
where
  grown (next : Option Char) (braced : Unit → Bool) (p : SPart) : SPart :=
    match p with
    | .param name "" [] =>
      if name.toList.head?.any isIdentStart && (next == some '{' || ((next == some ',' || next == some '}') && braced ())) then .param name "" [.lit ""] else p
    | p => p
  homeAndColon (first second : Option Char) (text : Unit → String) (parts : List SPart) : Option (List SPart) :=
    if first != some '~' || second != some ':' then none else
    let head := (text ()).toList.takeWhile (· != '/')
    if head.any "'\"\\".toList.contains then some parts
    else if !head.any "$`".toList.contains || head.count '{' != head.count '}' || head.count '(' != head.count ')' || parts.any (fun p => match p with | .lit t => t.contains '{' | _ => false) then none
    else
      let after := match parts.dropWhile fun p => match p with | .lit t => !t.contains '/' | _ => true with
        | .lit t :: rest => .lit (String.ofList (t.toList.dropWhile (· != '/'))) :: rest
        | rest => rest
      some (.tilde "" :: .sq (String.ofList (head.drop 1)) :: after)

def wordAsLit (w : SWord) : Option String :=
  match w with
  | [.lit s] => some s
  | _ => none

def splitAssignWord (w : SWord) : Option (String × SWord) :=
  match w with
  | .lit s :: rest =>
    match splitAssignEq s with
    | some (k, v) =>
      if isValidVarName ((appendName k).getD k) then
        let tail := if v.isEmpty then rest else .lit v :: rest
        some (k, tail)
      else none
    | none => none
  | _ => none

def isKeyword (s : String) : Bool :=
  s == "if" || s == "then" || s == "elif" || s == "else" || s == "fi" ||
  s == "for" || s == "in" || s == "do" || s == "done" ||
  s == "while" || s == "until" || s == "case" || s == "esac" ||
  s == "{" || s == "}" || s == "!" || s == "function"

def peekLeadingFd (st : PSt) : Option (Nat × PSt) :=
  let rec go : Nat → PSt → List Char → Option (Nat × PSt)
    | 0, _, _ => none
    | f + 1, s, acc =>
      match pPeek s with
      | some c =>
        if c.isDigit then go f (pAdv s) (c :: acc)
        else if (c == '<' || c == '>') && !acc.isEmpty then
          (String.ofList acc.reverse).toNat?.map (fun n => (n, s))
        else none
      | none => none
  go (loopFuel st) st []

def parseRedirAt (st : PSt) : Except SynErr (Option (SRedir × PSt)) := do
  let st := pSkipHwsComment st
  match if pPeek st == some '{' then named st else none with
  | none => plain st
  | some (p, s) => return (← plain s).map fun (r, s') => ({ r with into := some p }, s')
where
  named (st : PSt) : Option (SPart × PSt) :=
    if !(pPeekAt st 1).any isIdentStart then none
    else
      let s1 := scanIdentEnd (pAdv st 2)
      let name := pSlice s1 (st.pos + 1) s1.pos
      let ends := fun (p : SPart) (s : PSt) =>
        if pPeek s == some '}' && (pPeekAt s 1 == some '<' || pPeekAt s 1 == some '>') && pPeekAt s 2 != some '(' then some (p, pAdv s) else none
      if pPeek s1 != some '[' then ends (.param name "" []) s1
      else match scanBracketExprF (nestFuel s1) (pAdv s1) with
        | .ok (idx, s2) =>
          if idx.isEmpty || idx.any (fun | .lit t => t.any (fun c => c == ' ' || c == '\t') | _ => false) then none
          else ends (.arrElem name idx "" []) s2
        | .error _ => none
  @[inline] dashed (w : SWord) : Bool :=
    match w.getLast? with
    | some (.lit t) => t.endsWith "-"
    | _ => false
  @[inline] copied (known : Nat → SRedirOp) (out : Bool) (w : SWord) (dash : Bool) : SRedirOp × SWord :=
    match dash, w.getLast?, w with
    | true, some (.lit t), _ => (.dup out true, w.dropLast ++ (if t == "-" then [] else [.lit (t.dropEnd 1).toString]))
    | _, _, [.lit t] =>
      match if t.all Char.isDigit then t.toNat? else none with
      | some n => (known n, w)
      | none => (.dup out false, w)
    | _, _, _ => (.dup out false, w)
  plain (st : PSt) : Except SynErr (Option (SRedir × PSt)) := do
  let (fdOpt, s0) :=
    match peekLeadingFd st with
    | some (n, s') => if n > 0x7fffffff then (none, st) else (some n, s')
    | none => (none, st)
  match pPeek s0 with
  | some '<' =>
    if pPeekAt s0 1 == some '(' then return none
    else if pPeekAt s0 1 == some '<' && pPeekAt s0 2 == some '<' then
      let s1 := pSkipHws (pAdv s0 3)
      let (w, s2) ← readSWord s1 (named := false)
      return some ({ fd := fdOpt.getD 0, op := .herestr, target := w }, s2)
    else if pPeekAt s0 1 == some '<' then
      let (stripTabs, s1) :=
        if pPeekAt s0 2 == some '-' then (true, pAdv s0 3) else (false, pAdv s0 2)
      let (delim, expand, s2) ← readHeredocDelim s1
      let id := s2.nextId
      let hd : PendingHD := { id := id, delim := delim, stripTabs := stripTabs, expand := expand }
      let s3 := { s2 with nextId := id + 1, pending := s2.pending ++ [hd] }
      return some ({ fd := fdOpt.getD 0, op := .heredoc id "" expand, target := [] }, s3)
    else if pPeekAt s0 1 == some '&' then
      let s1 := pSkipHws (pAdv s0 2)
      if pPeek s1 == some '-' then return some ({ fd := fdOpt.getD 0, op := .closeFd, target := [] }, pAdv s1)
      let (w, s2) ← readSWord s1
      let (op, target) := copied .dupIn false w (dashed w && pSlice s2 (s2.pos - 1) s2.pos == "-")
      return some ({ fd := fdOpt.getD 0, op, target }, s2)
    else if pPeekAt s0 1 == some '>' then
      let s1 := pSkipHws (pAdv s0 2)
      let (w, s2) ← readSWord s1
      return some ({ fd := fdOpt.getD 0, op := .inout, target := w }, s2)
    else
      let s1 := pSkipHws (pAdv s0 1)
      let (w, s2) ← readSWord s1
      return some ({ fd := fdOpt.getD 0, op := .inp, target := w }, s2)
  | some '>' =>
    if pPeekAt s0 1 == some '(' then return none
    else if pPeekAt s0 1 == some '>' then
      let s1 := pSkipHws (pAdv s0 2)
      let (w, s2) ← readSWord s1
      return some ({ fd := fdOpt.getD 1, op := .outA, target := w }, s2)
    else if pPeekAt s0 1 == some '&' then
      let s1 := pSkipHws (pAdv s0 2)
      if pPeek s1 == some '-' then return some ({ fd := fdOpt.getD 1, op := .closeFd, target := [] }, pAdv s1)
      let (w, s2) ← readSWord s1
      let (op, target) := copied .dupOut true w (dashed w && pSlice s2 (s2.pos - 1) s2.pos == "-")
      return some ({ fd := fdOpt.getD 1, op, target }, s2)
    else if pPeekAt s0 1 == some '|' then
      let s1 := pSkipHws (pAdv s0 2)
      let (w, s2) ← readSWord s1
      return some ({ fd := fdOpt.getD 1, op := .outForce, target := w }, s2)
    else
      let s1 := pSkipHws (pAdv s0 1)
      let (w, s2) ← readSWord s1
      return some ({ fd := fdOpt.getD 1, op := .outT, target := w }, s2)
  | some '&' =>
    if fdOpt.isNone && pPeekAt s0 1 == some '>' then
      if pPeekAt s0 2 == some '>' then
        let s1 := pSkipHws (pAdv s0 3)
        let (w, s2) ← readSWord s1
        return some ({ fd := 1, op := .bothA, target := w }, s2)
      else
        let s1 := pSkipHws (pAdv s0 2)
        let (w, s2) ← readSWord s1
        return some ({ fd := 1, op := .bothT, target := w }, s2)
    else return none
  | _ => return none

def parseTrailingRedirs (st : PSt) : Except SynErr (List SRedir × PSt) := do
  let mut cur := st
  let mut acc : List SRedir := []
  for _ in [0:loopFuel st] do
    match ← parseRedirAt cur with
    | some (r, cur') =>
      acc := r :: acc
      cur := cur'
    | none => break
  return (acc.reverse, cur)

def pSkipNewlines (st : PSt) : Except SynErr PSt := do
  let mut cur := pSkipHwsComment st
  for _ in [0:loopFuel st] do
    match pPeek cur with
    | some '\n' =>
      cur := pAdv cur
      cur ← drainPendingHDs cur
      cur := pSkipHwsComment cur
    | _ => break
  return cur

def isListStop (s : PSt) : Bool :=
  let s := pSkipHwsComment s
  match pPeek s with
  | none => true
  | some ')' => true
  | some ';' => pPeekAt s 1 == some ';'
  | _ => false

def peekWordLit (st : PSt) : Option (String × PSt) :=
  let s := pSkipHwsComment st
  match pPeek s with
  | none => none
  | some c =>
    if isWordBreak c || c == '\'' || c == '"' || c == '\\' || c == '$' || c == '`' then none
    else
      let start := s.pos
      let rec go : Nat → PSt → PSt
        | 0, t => t
        | f + 1, t =>
          match pPeek t with
          | none => t
          | some ch =>
            if isWordBreak ch || ch == '\'' || ch == '"' || ch == '\\' || ch == '$' || ch == '`' then t
            else go f (pAdv t)
      let s' := go (loopFuel s) s
      if s'.pos == start then none else some (pSlice s' start s'.pos, s')

def wrapRedirs (c : SCmd) (rs : List SRedir) : SCmd :=
  if rs.isEmpty then c else .redir c rs

def isFunDefAhead (st : PSt) : Bool :=
  match peekWordLit st with
  | some (w, s1) =>
    if w == "function" then true
    else if named w && !isKeyword w then
      let s2 := pSkipHws s1
      pPeek s2 == some '(' && pPeekAt (pSkipHws (pAdv s2)) 0 == some ')'
    else false
  | none => false
where
  named (w : String) : Bool :=
    !w.isEmpty && w.toList.all (fun c => isIdentChar c || c == '-' || c == '.' || c == ':' || c == '+' || c == '@' || c == '/')

def isCondUnaryOp (s : String) : Bool :=
  s == "-a" || s == "-o" || s == "-R" || s == "-z" || s == "-n" || s == "-e" || s == "-f" || s == "-d" || s == "-s" ||
  s == "-r" || s == "-w" || s == "-x" || s == "-L" || s == "-h" || s == "-b" ||
  s == "-c" || s == "-p" || s == "-S" || s == "-O" || s == "-G" || s == "-u" ||
  s == "-g" || s == "-k" || s == "-t" || s == "-v"

def isCondBinaryOp (s : String) : Bool :=
  s == "==" || s == "=" || s == "!=" || s == "=~" || s == "<" || s == ">" ||
  s == "-eq" || s == "-ne" || s == "-lt" || s == "-le" || s == "-gt" || s == "-ge" ||
  s == "-ef" || s == "-nt" || s == "-ot"

def readCondRegexWord (st : PSt) : Except SynErr (SWord × PSt) := do
  let mut cur := pSkipHws st
  let start := cur.pos
  let mut acc : List SPart := []
  let mut litAcc : List Char := []
  let mut inBracket := false
  let mut sawAny := false
  let flush := fun (la : List Char) (a : List SPart) =>
    if la.isEmpty then a else .lit (String.ofList la.reverse) :: a
  for _ in [0:loopFuel st] do
    match pPeek cur with
    | none => break
    | some c =>
      if !inBracket && (c == ' ' || c == '\t' || c == '\r' || c == '\n') then break
      else if !inBracket && c == ']' && pPeekAt cur 1 == some ']' then break
      else if !inBracket && ((c == '&' && pPeekAt cur 1 == some '&') || (c == '|' && pPeekAt cur 1 == some '|')) then break
      else if c == '\\' then
        match pPeekAt cur 1 with
        | some ch =>
          sawAny := true
          litAcc := ch :: '\\' :: litAcc
          cur := pAdv cur 2
        | none => break
      else if c == '\'' then
        sawAny := true
        acc := flush litAcc acc
        litAcc := []
        let (t, cur') ← scanSqRaw (pAdv cur)
        acc := .sq t :: acc
        cur := cur'
      else if c == '"' then
        sawAny := true
        acc := flush litAcc acc
        litAcc := []
        let (ps, cur') ← scanDoubleQuoteParts (pAdv cur)
        acc := .dq ps :: acc
        cur := cur'
      else if c == '$' then
        sawAny := true
        match pPeekAt cur 1 with
        | some '\'' =>
          acc := flush litAcc acc
          litAcc := []
          let (t, cur') ← scanAnsiCRaw (pAdv cur 2)
          acc := .sq t :: acc
          cur := cur'
        | some '(' =>
          acc := flush litAcc acc
          litAcc := []
          if pPeekAt cur 2 == some '(' then
            let (ps, cur') ← scanArithParts (pAdv cur 3)
            acc := .arith ps :: acc
            cur := cur'
          else
            let (src, cur') ← scanCmdSubBody (pAdv cur 2)
            acc := .cmdSub src :: acc
            cur := cur'
        | some '[' =>
          acc := flush litAcc acc
          litAcc := []
          let (ps, cur') ← scanBracketExprF (nestFuel cur) (pAdv cur 2)
          acc := .arith ps :: acc
          cur := cur'
        | some '{' =>
          acc := flush litAcc acc
          litAcc := []
          let (p, cur') ← scanParamBrace (pAdv cur 2)
          acc := p :: acc
          cur := cur'
        | some nxt =>
          if isIdentStart nxt || isSpecialParamChar nxt then
            acc := flush litAcc acc
            litAcc := []
            let (p, cur') ← scanDollarShort (pAdv cur)
            acc := p :: acc
            cur := cur'
          else
            litAcc := '$' :: litAcc
            cur := pAdv cur
        | none =>
          litAcc := '$' :: litAcc
          cur := pAdv cur
      else
        if c == '[' then inBracket := true
        else if c == ']' && inBracket then inBracket := false
        sawAny := true
        litAcc := c :: litAcc
        cur := pAdv cur
  if !sawAny then throw { pos := start, msg := "expected regex", incomplete := false }
  return ((flush litAcc acc).reverse, cur)

def peekCondOp (st : PSt) : Option (String × PSt) :=
  let s := pSkipHws st
  match pPeek s, pPeekAt s 1 with
  | some '<', some '(' | some '>', some '(' => none
  | some '<', _ => some ("<", pAdv s)
  | some '>', _ => some (">", pAdv s)
  | _, _ =>
    match peekWordLit s with
    | some (op, s') => if isCondBinaryOp op then some (op, s') else none
    | none => none

def readCondWord (st : PSt) : Except SynErr (SWord × PSt) := do
  let s := pSkipHws st
  if (pPeek s == some '<' || pPeek s == some '>') && pPeekAt s 1 != some '(' then
    return ([.lit (String.singleton (pPeek s |>.getD '<'))], pAdv s)
  readSWord s

mutual
def pCondOrF (fuel : Nat) (st : PSt) : Except SynErr (CondExpr × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let (first, s1) ← pCondAndF f st
  let mut acc := first
  let mut cur := s1
  for _ in [0:loopFuel st] do
    let c0 := pSkipHws cur
    if pPeek c0 == some '|' && pPeekAt c0 1 == some '|' then
      let (rhs, c1) ← pCondAndF f (pAdv c0 2)
      acc := .or acc rhs
      cur := c1
    else
      cur := c0
      break
  return (acc, cur)

def pCondAndF (f : Nat) (st : PSt) : Except SynErr (CondExpr × PSt) :=
  match f with
  | 0 => .error (fuelErr st)
  | g + 1 => do
  let (first, s1) ← pCondNotF g st
  let mut acc := first
  let mut cur := s1
  for _ in [0:loopFuel st] do
    let c0 := pSkipHws cur
    if pPeek c0 == some '&' && pPeekAt c0 1 == some '&' then
      let (rhs, c1) ← pCondNotF g (pAdv c0 2)
      acc := .and acc rhs
      cur := c1
    else
      cur := c0
      break
  return (acc, cur)

def pCondNotF (f : Nat) (st : PSt) : Except SynErr (CondExpr × PSt) :=
  match f with
  | 0 => .error (fuelErr st)
  | g + 1 => do
  let s := pSkipHws st
  if pPeek s == some '!' then
    match pPeekAt s 1 with
    | some '=' => pCondPrimaryF g s
    | _ =>
      let (e, s1) ← pCondNotF g (pAdv s)
      return (.not e, s1)
  else
    pCondPrimaryF g s

def pCondPrimaryF (f : Nat) (st : PSt) : Except SynErr (CondExpr × PSt) :=
  match f with
  | 0 => .error (fuelErr st)
  | g + 1 => do
  let s := pSkipHws st
  if pPeek s == some '(' then
    let (e, s1) ← pCondOrF g (pAdv s)
    let s1 := pSkipHws s1
    if pPeek s1 == some ')' then
      return (.group e, pAdv s1)
    else
      throw { pos := s.pos, msg := "expected ')' in [[ ... ]]", incomplete := pEof s1 }
  else
    let (w1, s1) ← readCondWord s
    let s1h := pSkipHws s1
    match peekCondOp s1h with
    | some (op, sAfterOp) =>
      let (w2, s2) ← if op == "=~" then readCondRegexWord sAfterOp else readCondWord sAfterOp
      return (.binary op w1 w2, s2)
    | none =>
      match wordAsLit w1 with
      | some op =>
        if isCondUnaryOp op then
          let s1n := pSkipHws s1
          if pPeek s1n == some ']' && pPeekAt s1n 1 == some ']' then
            return (.word w1, s1)
          else
            let (w2, s2) ← readCondWord s1n
            return (.unary op w2, s2)
        else
          return (.word w1, s1)
      | none => return (.word w1, s1)
end

def pCondCmdF (fuel : Nat) (startPos : Nat) (st : PSt) : Except SynErr (SCmd × PSt) := do
  let (e, s1) ← pCondOrF fuel st
  let s2 := pSkipHws s1
  if pPeek s2 == some ']' && pPeekAt s2 1 == some ']' then
    let (rs, s3) ← parseTrailingRedirs (pAdv s2 2)
    return (wrapRedirs (.condC e) rs, s3)
  else
    throw { pos := startPos, msg := "expected ']]'", incomplete := pEof s2 }

def scanArithSeg (st : PSt) : Except SynErr (List SPart × PSt) := do
  let mut cur := st
  let mut depth : Nat := 0
  let mut acc : List SPart := []
  let mut litAcc : List Char := []
  let flush := fun (la : List Char) (a : List SPart) =>
    if la.isEmpty then a else .lit (String.ofList la.reverse) :: a
  for _ in [0:loopFuel st] do
    match pPeek cur with
    | none => throw { pos := st.pos, msg := "unterminated (( ... ))", incomplete := true }
    | some ';' =>
      if depth == 0 then return ((flush litAcc acc).reverse, cur)
      else
        litAcc := ';' :: litAcc
        cur := pAdv cur
    | some '(' =>
      depth := depth + 1
      litAcc := '(' :: litAcc
      cur := pAdv cur
    | some ')' =>
      if depth == 0 then throw { pos := cur.pos, msg := "unexpected ')' in for (( ... ))", incomplete := false }
      else
        depth := depth - 1
        litAcc := ')' :: litAcc
        cur := pAdv cur
    | some '\'' =>
      acc := flush litAcc acc
      litAcc := []
      let (t, cur') ← scanSqRaw (pAdv cur)
      acc := .sq t :: acc
      cur := cur'
    | some '"' =>
      acc := flush litAcc acc
      litAcc := []
      let (ps, cur') ← scanDoubleQuoteParts (pAdv cur)
      acc := .dq ps :: acc
      cur := cur'
    | some '$' =>
      acc := flush litAcc acc
      litAcc := []
      match pPeekAt cur 1 with
      | some '(' =>
        if pPeekAt cur 2 == some '(' then
          let (ps, cur') ← scanArithParts (pAdv cur 3)
          acc := .arith ps :: acc
          cur := cur'
        else
          let (src, cur') ← scanCmdSubBody (pAdv cur 2)
          acc := .cmdSub src :: acc
          cur := cur'
      | some '[' =>
        let (ps, cur') ← scanBracketExprF (nestFuel cur) (pAdv cur 2)
        acc := .arith ps :: acc
        cur := cur'
      | some '{' =>
        let (p, cur') ← scanParamBrace (pAdv cur 2) true
        acc := p :: acc
        cur := cur'
      | some nxt =>
        if isIdentStart nxt || isSpecialParamChar nxt then
          let (p, cur') ← scanDollarShort (pAdv cur)
          acc := p :: acc
          cur := cur'
        else
          litAcc := '$' :: litAcc
          cur := pAdv cur
      | none =>
        litAcc := '$' :: litAcc
        cur := pAdv cur
    | some c =>
      litAcc := c :: litAcc
      cur := pAdv cur
  throw { pos := st.pos, msg := "unterminated for (( ... ))", incomplete := true }

def splitArithTriple (st : PSt) : Except SynErr ((List SPart × List SPart × List SPart) × PSt) := do
  let (seg1, s1) ← scanArithSeg st
  if pPeek s1 != some ';' then
    throw { pos := s1.pos, msg := "expected ';' in for (( ... ))", incomplete := pEof s1 }
  let (seg2, s2) ← scanArithSeg (pAdv s1)
  if pPeek s2 != some ';' then
    throw { pos := s2.pos, msg := "expected ';' in for (( ... ))", incomplete := pEof s2 }
  let (seg3, s3) ← scanArithParts (pAdv s2)
  return ((seg1, seg2, seg3), s3)

def parseArrayElems (fuel : Nat) (st : PSt) : Except SynErr (List SWord × PSt) := do
  let mut cur := st
  let mut elems : List SWord := []
  for _ in [0:loopFuel st] do
    let s ← pSkipNewlines cur
    match pPeek s with
    | none => throw { pos := st.pos, msg := "unterminated array literal '('", incomplete := true }
    | some ')' => return (elems.reverse, pAdv s)
    | some c =>
      let keyed : Option (SWord × PSt) :=
        if c != '[' then none
        else
          match scanBracketExprF fuel (pAdv s) with
          | .ok (idxPs, sR) =>
            let app := pPeek sR == some '+'
            let sE := if app then pAdv sR else sR
            if pPeek sE != some '=' then none
            else
              let sV := pAdv sE
              match pPeek sV with
              | none | some ' ' | some '\t' | some '\n' | some ')' => some ([.keyed idxPs [] app], sV)
              | _ =>
                match readSWord sV true with
                | .ok (vw, s2) => some ([.keyed idxPs vw app], s2)
                | .error _ => none
          | .error _ => none
      match keyed with
      | some (w, s') =>
        elems := w :: elems
        cur := s'
      | none =>
        let (w, s') ← readSWord s (named := false)
        elems := w :: elems
        cur := s'
  throw { pos := st.pos, msg := "unterminated array literal '('", incomplete := true }

def peekArrAssignAhead (st : PSt) : Option (String × Bool × PSt) :=
  let s := pSkipHws st
  match pPeek s with
  | some c =>
    if isIdentStart c then
      let s1 := scanIdentEnd (pAdv s)
      let name := pSlice s1 s.pos s1.pos
      if pPeek s1 == some '=' && pPeekAt s1 1 == some '(' then
        some (name, false, pAdv s1 2)
      else if pPeek s1 == some '+' && pPeekAt s1 1 == some '=' && pPeekAt s1 2 == some '(' then
        some (name, true, pAdv s1 3)
      else none
    else none
  | none => none

def peekArrElemAssignAhead (st : PSt) : Option (String × PSt) :=
  let s := pSkipHws st
  match pPeek s with
  | some c =>
    if isIdentStart c then
      let s1 := scanIdentEnd (pAdv s)
      let name := pSlice s1 s.pos s1.pos
      if pPeek s1 == some '[' then
        some (name, pAdv s1)
      else none
    else none
  | none => none

def tryParseArrSimple (fuel : Nat) (sInit : PSt) : Except SynErr (Option (SCmd × PSt)) := do
  match peekArrAssignAhead sInit with
  | some (arrName, isApp, sAfterOpen) =>
    let (elems, sAfterClose) ← parseArrayElems fuel sAfterOpen
    let (rs, sEnd) ← parseTrailingRedirs sAfterClose
    return some (wrapRedirs (.arrAssign arrName isApp elems) rs, sEnd)
  | none => pure ()
  match peekArrElemAssignAhead sInit with
  | some (arrName, sAfterBracket) =>
    match scanBracketExprF fuel sAfterBracket with
    | .ok (idxPs, sAfterR) =>
      if pPeek sAfterR == some '=' then
        let nxt := pPeekAt sAfterR 1
        let (vw, sAfterV) ←
          if nxt == some ' ' || nxt == some '\t' || nxt == some '\n' || nxt == some ';' || pEof (pAdv sAfterR) then
            pure ([.lit ""], pAdv sAfterR)
          else readSWord (pAdv sAfterR) true
        let (rs, sEnd) ← parseTrailingRedirs sAfterV
        return some (wrapRedirs (.arrElemAssign arrName idxPs vw false) rs, sEnd)
      else if pPeek sAfterR == some '+' && pPeekAt sAfterR 1 == some '=' then
        let sVal := pAdv sAfterR 2
        let (vw, sAfterV) ← if (pPeek sVal).all isWordBreak then pure ([], sVal) else readSWord sVal true
        let (rs, sEnd) ← parseTrailingRedirs sAfterV
        return some (wrapRedirs (.arrElemAssign arrName idxPs vw true) rs, sEnd)
      else pure ()
    | .error _ => pure ()
  | none => pure ()
  match peekWordLit sInit with
  | some (kw, sAfterKw) =>
    if kw == "local" || kw == "declare" || kw == "typeset" || kw == "readonly" || kw == "export" then
      let mut dcur := sAfterKw
      let mut flags : List String := []
      let mut items : List (String × Bool × Option (List SWord)) := []
      let mut sawArr := false
      let mut abort := false
      for _ in [0:loopFuel sInit] do
        let ds := pSkipHwsComment dcur
        if pEof ds then break
        match pPeek ds with
        | some '\n' | some ';' | some '|' | some '&' | some ')' =>
          dcur := ds
          break
        | _ =>
          if sawArr then
            if let some _ ← parseRedirAt ds then break
          match peekArrAssignAhead ds with
          | some (an, isApp, sOpen) =>
            sawArr := true
            let (elems, sClose) ← parseArrayElems fuel sOpen
            items := (an, isApp, some elems) :: items
            dcur := sClose
          | none =>
            match peekWordLit ds with
            | some (fl, ds') =>
              if fl.startsWith "-" && fl.length > 1 then
                flags := fl :: flags
                dcur := ds'
              else if isValidVarName fl then
                items := (fl, false, none) :: items
                dcur := ds'
              else
                abort := true
                break
            | none =>
              abort := true
              break
      if sawArr && !abort then
        let (rs, sEnd) ← parseTrailingRedirs dcur
        return some (wrapRedirs (.declArr kw flags.reverse items.reverse) rs, sEnd)
  | none => pure ()
  return none

def pArithCmdF (s : PSt) : Except SynErr (SCmd × PSt) := do
  let (ps, s1) ← scanArithParts (pAdv s 2)
  let (rs, s2) ← parseTrailingRedirs s1
  return (wrapRedirs (.arithC ps) rs, s2)

def pForArithHead (startPos : Nat) (s0 : PSt) : Except SynErr ((List SPart × List SPart × List SPart) × PSt) := do
  let ((initPs, condPs, stepPs), s1) ← splitArithTriple (pAdv s0 2)
  let s1h := pSkipHwsComment s1
  let s2 := if pPeek s1h == some ';' then pAdv s1h else s1h
  let s3 ← pSkipNewlines s2
  match peekWordLit s3 with
  | some ("do", s4) => return ((initPs, condPs, stepPs), s4)
  | _ => throw { pos := startPos, msg := "expected 'do'", incomplete := pEof s3 }

def pPrefix : Nat → Bool → Option Bool → PSt → Bool × Option Bool × PSt
  | 0, neg, timing, st => (neg, timing, st)
  | fuel + 1, neg, timing, st =>
    match peekWordLit st with
    | some ("!", rest) => pPrefix fuel (!neg) timing (pSkipHwsComment rest)
    | some ("time", rest) =>
      let s := pSkipHwsComment rest
      let (posix, s) := match peekWordLit s with
        | some ("-p", after) => (true, pSkipHwsComment after)
        | _ => (false, s)
      let s := match peekWordLit s with
        | some ("--", after) => pSkipHwsComment after
        | _ => s
      pPrefix fuel neg (some (posix || timing.getD false)) s
    | _ => (neg, timing, st)
where
  filled (stop : PSt) : SCmd → Except SynErr Unit
    | .seq [] => .error { pos := stop.pos, msg := "syntax error: a command is missing here", incomplete := pEof (pSkipHwsComment stop) }
    | _ => .ok ()
  lineAt (p : PSt) (upto : Nat) : Nat :=
    match p.marks with
    | none => 0
    | some (seen, line) => (List.range (upto - seen)).foldl (fun n i => if pPeekAt { p with pos := seen } i == some '\n' then n + 1 else n) line
  word (s : PSt) (inner : Bool) : Except SynErr (SWord × PSt) := do
    let (w, after) ← readSWord s (inner := inner)
    let named := match w with
      | [.lit t] => t.startsWith "{" && t.endsWith "}" && isValidVarName ((t.drop 1).dropEnd 1).toString
      | _ => false
    if named && (pPeek after == some '<' || pPeek after == some '>') && pPeekAt after 1 != some '(' then
      throw { pos := s.pos, msg := "a descriptor name in braces is not supported", incomplete := false }
    pure (w, after)
  marked (p : PSt) : PSt :=
    if p.marks.isNone then p else
      let q := pSkipHwsComment p
      { q with marks := some (q.pos, lineAt q q.pos) }
  placed (p : PSt) (c : SCmd) (after : PSt) : SCmd :=
    if p.marks.isNone then c else
      let text := (pSlice p p.pos after.pos).trimAscii.toString
      let head := ((text.splitOn "\n").headD "").trimAscii.toString
      match (match c with | .redir inner _ => inner | _ => c) with
      | .ifC _ _ | .whileC _ _ _ | .group _ | .seq _ => c
      | .simple _ _ _ => .at (match readSWord p with | .ok (_, q) => lineAt p q.pos | .error _ => lineAt p p.pos) text c
      | .arrAssign _ _ _ | .arrElemAssign _ _ _ _ | .declArr _ _ _ => .at (lineAt p after.pos) text c
      | .funDef _ src => .at (lineAt p (after.pos - src.length)) text c
      | .forC _ _ _ => .at (lineAt p p.pos) (((head.splitOn ";").headD "").trimAscii.toString) c
      | .caseC _ _ => .at (lineAt p p.pos) ((head.splitOn " in").headD "" ++ " in ") c
      | .forArith _ _ _ _ => .at (lineAt p p.pos) head c
      | _ => .at (lineAt p p.pos) text c

set_option maxHeartbeats 400000 in
mutual

def pSeqF (fuel : Nat) (stopFn : PSt → Bool) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let mut cur ← pSkipNewlines st
  let mut cmds : List SCmd := []
  for _ in [0:loopFuel st] do
    if stopFn cur || pEof cur then break
    let (c, cur1) ← pAndOrF f cur
    let s1 := pSkipHwsComment cur1
    match pPeek s1 with
    | some '&' =>
      if pPeekAt s1 1 == some '&' then
        cmds := c :: cmds
        cur := s1
      else
        cmds := .bg c (pSlice cur cur.pos cur1.pos).trimAscii.toString :: cmds
        cur ← pSkipNewlines (pAdv s1)
    | some ';' =>
      if pPeekAt s1 1 == some ';' then
        cmds := c :: cmds
        cur := s1
        break
      else
        cmds := c :: cmds
        cur ← pSkipNewlines (pAdv s1)
    | some '\n' =>
      cmds := c :: cmds
      cur ← pSkipNewlines s1
    | _ =>
      cmds := c :: cmds
      cur := s1
      break
  let out :=
    match cmds.reverse with
    | [] => .seq []
    | [x] => x
    | xs => .seq xs
  return (out, cur)

def pAndOrF (fuel : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let (first, cur0) ← pPipelineF f st
  let mut cur := cur0
  let mut rest : List (Bool × SCmd) := []
  for _ in [0:loopFuel st] do
    let s := pSkipHwsComment cur
    if pPeek s == some '&' && pPeekAt s 1 == some '&' then
      let s1 ← pSkipNewlines (pAdv s 2)
      if pEof s1 then
        throw { pos := s.pos, msg := "expected command after '&&'", incomplete := true }
      let (rhs, cur') ← pPipelineF f s1
      rest := (true, rhs) :: rest
      cur := cur'
    else if pPeek s == some '|' && pPeekAt s 1 == some '|' then
      let s1 ← pSkipNewlines (pAdv s 2)
      if pEof s1 then
        throw { pos := s.pos, msg := "expected command after '||'", incomplete := true }
      let (rhs, cur') ← pPipelineF f s1
      rest := (false, rhs) :: rest
      cur := cur'
    else
      break
  if rest.isEmpty then return (first, cur)
  else return (.andOr first rest.reverse, cur)

def pPipelineF (fuel : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let began := pSkipHwsComment st
  let (neg, timing, s1) := pPrefix (loopFuel st) false none began
  let wrap := fun (c : SCmd) => match timing with
    | some posix => SCmd.timed posix c
    | none => c
  let ended := match pPeek s1 with
    | none | some '\n' | some ';' | some '&' | some ')' => true
    | _ => false
  if (timing.isSome || neg || s1.pos != began.pos) && ended then
    return (wrap (if neg then .pipe true [.seq []] else .seq []), s1)
  let s1 := pPrefix.marked s1
  let (first, cur0) ← pCmdF f s1
  let first := pPrefix.placed s1 first cur0
  let mut cur := cur0
  let mut stages : List SCmd := [first]
  for _ in [0:loopFuel st] do
    let s := pSkipHwsComment cur
    if pPeek s == some '|' && pPeekAt s 1 != some '|' then
      let s2 ← pSkipNewlines (pAdv s 1)
      if pEof s2 then
        throw { pos := s.pos, msg := "expected command after '|'", incomplete := true }
      let s2 := pPrefix.marked s2
      let (nextC, cur') ← pCmdF f s2
      stages := pPrefix.placed s2 nextC cur' :: stages
      cur := cur'
    else
      break
  if !neg && stages.length == 1 then
    return (wrap first, cur)
  else
    let whole := SCmd.pipe neg stages.reverse
    return (wrap (match first, stages with
      | .at line _ _, .at _ text _ :: _ :: _ => .at line text whole
      | _, _ => whole), cur)

def pCmdF (fuel : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let s := pSkipHwsComment st
  if isFunDefAhead s then
    return ← pFunDefF f s
  match pPeek s with
  | some '(' =>
    if pPeekAt s 1 == some '(' then
      return ← pArithCmdF s
    else
    let (body, s1) ← pSeqF f (fun t => pPeek (pSkipHwsComment t) == some ')') (pAdv s)
    pPrefix.filled s1 body
    let s1 := pSkipHwsComment s1
    match pPeek s1 with
    | some ')' =>
      let (rs, s2) ← parseTrailingRedirs (pAdv s1)
      return (wrapRedirs (.subshell body) rs, s2)
    | _ => throw { pos := s.pos, msg := "unterminated subshell '('", incomplete := pEof s1 }
  | _ =>
    match peekWordLit s with
    | some ("{", s1) =>
      let (body, s2) ← pSeqF f (fun t => ((peekWordLit t).map (·.1)) == some "}") s1
      pPrefix.filled s2 body
      match peekWordLit s2 with
      | some ("}", s3) =>
        let (rs, s4) ← parseTrailingRedirs s3
        return (wrapRedirs (.group body) rs, s4)
      | _ => throw { pos := s.pos, msg := "expected '}'", incomplete := pEof (pSkipHwsComment s2) }
    | some ("[[", s1) => pCondCmdF f s.pos s1
    | some ("if", s1) => pIfF f s.pos s1
    | some ("for", s1) => pForF f s.pos s1
    | some ("while", s1) => pWhileF f s.pos false s1
    | some ("until", s1) => pWhileF f s.pos true s1
    | some ("case", s1) => pCaseF f s.pos s1
    | _ => pSimpleF f s

def pFunDefF (fuel : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let s0 := pSkipHwsComment st
  let (name, s1) ←
    match peekWordLit s0 with
    | some ("function", afterKw) =>
      match peekWordLit afterKw with
      | some (n, afterN) =>
        let a := pSkipHws afterN
        let a' :=
          if pPeek a == some '(' && pPeekAt (pSkipHws (pAdv a)) 0 == some ')' then
            pAdv (pSkipHws (pAdv a))
          else a
        pure (n, a')
      | none => throw { pos := afterKw.pos, msg := "expected function name", incomplete := pEof (pSkipHws afterKw) }
    | some (n, afterN) =>
      let a := pSkipHws afterN
      let a1 := pSkipHws (pAdv a)
      pure (n, pAdv a1)
    | none => throw { pos := s0.pos, msg := "expected function name", incomplete := false }
  if !isFunDefAhead.named name then
    throw { pos := s0.pos, msg := s!"invalid function name: {name}", incomplete := false }
  let bodyStart ← pSkipNewlines s1
  let (_parsedBody, bodyEnd) ← pCmdF f bodyStart
  let src := pSlice bodyEnd bodyStart.pos bodyEnd.pos
  return (.funDef name src, bodyEnd)

def pIfF (fuel : Nat) (startPos : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let isIfStop := fun (t : PSt) =>
    match peekWordLit t with
    | some ("then", _) | some ("elif", _) | some ("else", _) | some ("fi", _) => true
    | _ => isListStop t
  let mut branches : List (SCmd × SCmd) := []
  let mut els : Option SCmd := none
  let mut cur := st
  for _ in [0:loopFuel st] do
    let (cond, s1) ← pSeqF f isIfStop cur
    pPrefix.filled s1 cond
    match peekWordLit s1 with
    | some ("then", s2) =>
      let (body, s3) ← pSeqF f isIfStop s2
      pPrefix.filled s3 body
      branches := (cond, body) :: branches
      match peekWordLit s3 with
      | some ("elif", s4) => cur := s4
      | some ("else", s4) =>
        let (ebody, s5) ← pSeqF f (fun t => ((peekWordLit t).map (·.1)) == some "fi" || isListStop t) s4
        pPrefix.filled s5 ebody
        els := some ebody
        match peekWordLit s5 with
        | some ("fi", s6) =>
          let (rs, s7) ← parseTrailingRedirs s6
          return (wrapRedirs (.ifC branches.reverse els) rs, s7)
        | _ => throw { pos := startPos, msg := "expected 'fi'", incomplete := pEof (pSkipHwsComment s5) }
      | some ("fi", s4) =>
        let (rs, s5) ← parseTrailingRedirs s4
        return (wrapRedirs (.ifC branches.reverse els) rs, s5)
      | _ => throw { pos := startPos, msg := "expected 'fi'", incomplete := pEof (pSkipHwsComment s3) }
    | _ => throw { pos := startPos, msg := "expected 'then'", incomplete := pEof (pSkipHwsComment s1) }
  return (.ifC branches.reverse els, cur)

def pWhileF (fuel : Nat) (startPos : Nat) (isUntil : Bool) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let isStop := fun (t : PSt) =>
    match peekWordLit t with
    | some ("do", _) | some ("done", _) => true
    | _ => isListStop t
  let (cond, s1) ← pSeqF f isStop st
  pPrefix.filled s1 cond
  match peekWordLit s1 with
  | some ("do", s2) =>
    let (body, s3) ← pSeqF f isStop s2
    pPrefix.filled s3 body
    match peekWordLit s3 with
    | some ("done", s4) =>
      let (rs, s5) ← parseTrailingRedirs s4
      return (wrapRedirs (.whileC isUntil cond body) rs, s5)
    | _ => throw { pos := startPos, msg := "expected 'done'", incomplete := pEof (pSkipHwsComment s3) }
  | _ => throw { pos := startPos, msg := "expected 'do'", incomplete := pEof (pSkipHwsComment s1) }

def pForF (fuel : Nat) (startPos : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let s0 := pSkipHwsComment st
  if pPeek s0 == some '(' && pPeekAt s0 1 == some '(' then
    let ((initPs, condPs, stepPs), s4) ← pForArithHead startPos s0
    let isStop := fun (t : PSt) => ((peekWordLit t).map (·.1)) == some "done" || isListStop t
    let (body, s5) ← pSeqF f isStop s4
    pPrefix.filled s5 body
    match peekWordLit s5 with
    | some ("done", s6) =>
      let (rs, s7) ← parseTrailingRedirs s6
      return (wrapRedirs (.forArith initPs condPs stepPs body) rs, s7)
    | _ => throw { pos := startPos, msg := "expected 'done'", incomplete := pEof (pSkipHwsComment s5) }
  let (varName, s1) ←
    match peekWordLit s0 with
    | some (n, s') =>
      if isValidVarName n then pure (n, s')
      else throw { pos := s0.pos, msg := s!"invalid loop variable: {n}", incomplete := false }
    | none => throw { pos := startPos, msg := "expected variable name after 'for'", incomplete := pEof s0 }
  let s2 ← pSkipNewlines s1
  let (wordsOpt, s3) ←
    match peekWordLit s2 with
    | some ("in", afterIn) =>
      let mut wcur := afterIn
      let mut ws : List SWord := []
      for _ in [0:loopFuel st] do
        let wcur0 := pSkipHwsComment wcur
        match pPeek wcur0 with
        | none | some ';' | some '\n' =>
          wcur := wcur0
          break
        | _ =>
          let (w, wnext) ← readSWord wcur0
          ws := w :: ws
          wcur := wnext
      let sAfterSemi :=
        if pPeek wcur == some ';' then pAdv wcur else wcur
      pure (some ws.reverse, sAfterSemi)
    | some ("do", _) => pure (none, s2)
    | _ =>
      let sAfterSemi :=
        if pPeek s2 == some ';' then pAdv s2 else s2
      pure (none, sAfterSemi)
  let s4 ← pSkipNewlines s3
  match peekWordLit s4 with
  | some ("do", s5) =>
    let isStop := fun (t : PSt) => ((peekWordLit t).map (·.1)) == some "done" || isListStop t
    let (body, s6) ← pSeqF f isStop s5
    pPrefix.filled s6 body
    match peekWordLit s6 with
    | some ("done", s7) =>
      let (rs, s8) ← parseTrailingRedirs s7
      return (wrapRedirs (.forC varName wordsOpt body) rs, s8)
    | _ => throw { pos := startPos, msg := "expected 'done'", incomplete := pEof (pSkipHwsComment s6) }
  | _ => throw { pos := startPos, msg := "expected 'do'", incomplete := pEof s4 }

def pCaseF (fuel : Nat) (startPos : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let s0 := pSkipHwsComment st
  let (targetW, s1) ← readSWord s0
  let s2 ← pSkipNewlines s1
  match peekWordLit s2 with
  | some ("in", s3) =>
    let mut cur ← pSkipNewlines s3
    let mut arms : List (List SWord × SCmd) := []
    for _ in [0:loopFuel st] do
      cur ← pSkipNewlines cur
      if pEof cur then
        throw { pos := startPos, msg := "expected 'esac'", incomplete := true }
      match peekWordLit cur with
      | some ("esac", afterEsac) =>
        let (rs, sEnd) ← parseTrailingRedirs afterEsac
        return (wrapRedirs (.caseC targetW arms.reverse) rs, sEnd)
      | _ => pure ()
      let cur0 := if pPeek cur == some '(' then pSkipHwsComment (pAdv cur) else cur
      let mut pats : List SWord := []
      let mut pcur := cur0
      for _ in [0:loopFuel st] do
        let pcur0 := pSkipHwsComment pcur
        let (pw, pnext) ← readSWord pcur0
        pats := pw :: pats
        let pnext0 := pSkipHwsComment pnext
        if pPeek pnext0 == some '|' then
          pcur := pAdv pnext0
        else if pPeek pnext0 == some ')' then
          pcur := pAdv pnext0
          break
        else
          throw { pos := pnext0.pos, msg := "expected ')' in case arm", incomplete := pEof pnext0 }
      let isArmStop := fun (t : PSt) =>
        let t0 := pSkipHwsComment t
        (pPeek t0 == some ';' && pPeekAt t0 1 == some ';') ||
        (((peekWordLit t0).map (·.1)) == some "esac") ||
        pEof t0
      let (body, afterBody) ← pSeqF f isArmStop pcur
      arms := (pats.reverse, body) :: arms
      let ab := pSkipHwsComment afterBody
      if pPeek ab == some ';' && pPeekAt ab 1 == some ';' then
        cur := pAdv ab 2
      else
        cur := ab
    return (.caseC targetW arms.reverse, cur)
  | _ => throw { pos := startPos, msg := "expected 'in' after 'case' word", incomplete := pEof s2 }

def pSimpleF (fuel : Nat) (st : PSt) : Except SynErr (SCmd × PSt) :=
  match fuel with
  | 0 => .error (fuelErr st)
  | f + 1 => do
  let assigning := fun (t : PSt) =>
    (peekArrAssignAhead t).isSome || (peekArrElemAssignAhead t).isSome || (match readSWord t with
      | .ok (w, _) => (splitAssignWord w).isSome
      | .error _ => false)
  let joined := fun (first : SCmd) (t : PSt) => do
    let (rest, after) ← pSimpleF f t
    match rest with
    | .simple _ (_ :: _) _ => throw { pos := t.pos, msg := "an array assignment before a command is not supported", incomplete := false }
    | .seq more => return (.seq (first :: more), after)
    | rest => return (.seq [first, rest], after)
  match ← tryParseArrSimple f (pSkipHwsComment st) with
  | some (c, after) =>
    let next := pSkipHws after
    if (pPeek next).any isIdentStart && assigning next then return ← joined c next
    return (c, after)
  | none => pure ()
  let mut cur := st
  let mut assigns : List (String × SWord) := []
  let mut args : List SWord := []
  let mut declares := true
  let mut redirs : List SRedir := []
  for _ in [0:loopFuel st] do
    let s := pSkipHwsComment cur
    if pEof s then break
    match pPeek s with
    | some '\n' | some ';' | some '|' | some '&' | some ')' =>
      if pPeek s == some '&' && pPeekAt s 1 == some '>' && args.isEmpty && assigns.isEmpty then
        match ← parseRedirAt s with
        | some (r, s') =>
          redirs := r :: redirs
          cur := s'
        | none => break
      else if pPeek s == some '&' && pPeekAt s 1 == some '>' then
        match ← parseRedirAt s with
        | some (r, s') =>
          redirs := r :: redirs
          cur := s'
        | none => break
      else
        cur := s
        break
    | _ =>
      match ← parseRedirAt s with
      | some (r, s') =>
        redirs := r :: redirs
        cur := s'
      | none =>
        if args.isEmpty && redirs.isEmpty && !assigns.isEmpty && (peekArrAssignAhead s).isSome then
          return ← joined (.simple assigns.reverse [] []) s
        if args.isEmpty then
          match peekWordLit s with
          | some (kw, _) =>
            if kw == "then" || kw == "elif" || kw == "else" || kw == "fi" ||
               kw == "do" || kw == "done" || kw == "esac" || kw == "}" then
              cur := s
              break
          | none => pure ()
        let (w, s') ← pPrefix.word s declares
        if args.isEmpty then
          match splitAssignWord w with
          | some (k, vw) => assigns := (k, vw) :: assigns
          | none =>
            args := w :: args
            declares := match w with
              | [.lit c] => ["export", "local", "declare", "typeset", "readonly", "alias"].contains c
              | _ => false
        else
          args := w :: args
        cur := s'
  if args.isEmpty && assigns.isEmpty && redirs.isEmpty then
    throw { pos := cur.pos, msg := "syntax error near " ++ (match pPeek cur with | some c => s!"'{c}'" | none => "the end"), incomplete := pEof cur }
  return (.simple assigns.reverse args.reverse redirs.reverse, cur)
end

def pSeq (stopFn : PSt → Bool) (st : PSt) : Except SynErr (SCmd × PSt) :=
  pSeqF (nestFuel st) stopFn st

def patchRedirs (bodies : List (Nat × String)) (rs : List SRedir) : List SRedir :=
  rs.map fun r =>
    match r.op with
    | .heredoc id _ exp =>
      match lookupAssoc (toString id) (bodies.map (fun (k, v) => (toString k, v))) with
      | some b => { r with op := .heredoc id b exp }
      | none => r
    | _ => r

mutual
def patchHeredocs (bodies : List (Nat × String)) : SCmd → SCmd
  | .simple asgn args rs => .simple asgn args (patchRedirs bodies rs)
  | .pipe neg cs => .pipe neg (patchList bodies cs)
  | .andOr first rest => .andOr (patchHeredocs bodies first) (patchAndOr bodies rest)
  | .seq cs => .seq (patchList bodies cs)
  | .bg c src => .bg (patchHeredocs bodies c) src
  | .subshell c => .subshell (patchHeredocs bodies c)
  | .group c => .group (patchHeredocs bodies c)
  | .timed p c => .timed p (patchHeredocs bodies c)
  | .ifC brs els => .ifC (patchBranches bodies brs) (patchOpt bodies els)
  | .forC v ws b => .forC v ws (patchHeredocs bodies b)
  | .forArith i c st b => .forArith i c st (patchHeredocs bodies b)
  | .whileC u c b => .whileC u (patchHeredocs bodies c) (patchHeredocs bodies b)
  | .caseC w arms => .caseC w (patchArms bodies arms)
  | .arithC ps => .arithC ps
  | .condC e => .condC e
  | .arrAssign n a es => .arrAssign n a es
  | .arrElemAssign n i v a => .arrElemAssign n i v a
  | .declArr c fs is => .declArr c fs is
  | .funDef n src => .funDef n src
  | .redir c rs => .redir (patchHeredocs bodies c) (patchRedirs bodies rs)
  | .at line text c => .at line text (patchHeredocs bodies c)

def patchList (bodies : List (Nat × String)) : List SCmd → List SCmd
  | [] => []
  | c :: cs => patchHeredocs bodies c :: patchList bodies cs

def patchAndOr (bodies : List (Nat × String)) : List (Bool × SCmd) → List (Bool × SCmd)
  | [] => []
  | (b, c) :: rest => (b, patchHeredocs bodies c) :: patchAndOr bodies rest

def patchBranches (bodies : List (Nat × String)) : List (SCmd × SCmd) → List (SCmd × SCmd)
  | [] => []
  | (a, b) :: rest => (patchHeredocs bodies a, patchHeredocs bodies b) :: patchBranches bodies rest

def patchOpt (bodies : List (Nat × String)) : Option SCmd → Option SCmd
  | none => none
  | some c => some (patchHeredocs bodies c)

def patchArms (bodies : List (Nat × String)) : List (List SWord × SCmd) → List (List SWord × SCmd)
  | [] => []
  | (ps, c) :: rest => (ps, patchHeredocs bodies c) :: patchArms bodies rest
end

def hasTrailingUnescapedBackslash (s : String) : Bool :=
  let cs := s.toList.reverse
  let rec countBs : List Char → Nat
    | '\\' :: rest => 1 + countBs rest
    | _ => 0
  match cs with
  | '\n' :: rest => countBs rest % 2 == 1
  | _ => countBs cs % 2 == 1

def pLines (st : PSt) : Except SynErr (List SCmd × PSt) := do
  let mut cur ← pSkipNewlines st
  let mut lines : List SCmd := []
  let mut line : List SCmd := []
  let joined := fun (cs : List SCmd) => match cs with
    | [c] => c
    | cs => .seq cs.reverse
  for _ in [0:loopFuel st] do
    if isListStop cur || pEof cur then break
    let (c, cur1) ← pAndOrF (nestFuel st) cur
    let s1 := pSkipHwsComment cur1
    let sep := pPeek s1
    let doubled := pPeekAt s1 1 == sep
    line := (if sep == some '&' && !doubled then .bg c (pSlice cur cur.pos cur1.pos).trimAscii.toString else c) :: line
    if sep == some '\n' || ((sep == some '&' || sep == some ';') && !doubled) then
      let after := if sep == some '\n' then s1 else pAdv s1
      if pPeek (pSkipHwsComment after) == some '\n' then
        lines := joined line :: lines
        line := []
      cur ← pSkipNewlines after
    else
      cur := s1
      break
  return ((if line.isEmpty then lines else joined line :: lines).reverse, cur)

def parseBody (src : String) (line : Option Nat) : Except SynErr (SCmd × List String) := do
  let st0 : PSt := { cs := src.toList.toArray, pos := 0, marks := line.map (0, ·) }
  let (cmd, st1) ← pSeq isListStop st0
  let st2 ← drainPendingHDs st1
  let st3 := pSkipHwsComment st2
  if !pEof st3 then
    throw { pos := st3.pos, msg := s!"unexpected token '{pPeek st3 |>.getD ' '}'", incomplete := false }
  return (patchHeredocs st2.bodies cmd, st3.subs)

theorem parseBody_refuses (src : String) (line : Option Nat) (e : SynErr)
    (h : pSeq isListStop { cs := src.toList.toArray, pos := 0, marks := line.map (0, ·) } = .error e) :
    parseBody src line = .error e := by
  simp [parseBody, h, bind, Except.bind]

def checkSubs : Nat → List String → Except SynErr Unit
  | _, [] => .ok ()
  | 0, _ :: _ => .error { pos := 0, msg := "nesting too deep", incomplete := false }
  | f + 1, body :: more =>
    match parseBody body none with
    | .ok (_, inner) => checkSubs f (inner ++ more)
    | .error e => .error { e with incomplete := false }

theorem checkSubs_refuses (f : Nat) (body : String) (more : List String) (e : SynErr)
    (h : parseBody body none = .error e) : checkSubs f (body :: more) ≠ .ok () := by
  cases f <;> simp [checkSubs, h]

def parseLines (src : String) (line : Option Nat := none) : Except SynErr (List SCmd) := do
  let chars := src.toList
  let marks := (line <|> (if asksForPlace true chars then some 1 else none)).map (0, ·)
  let (cmds, st1) ← pLines { cs := chars.toArray, pos := 0, marks := marks }
  let st2 ← drainPendingHDs st1
  let st3 := pSkipHwsComment st2
  if !pEof st3 then
    throw { pos := st3.pos, msg := s!"unexpected token '{pPeek st3 |>.getD ' '}'", incomplete := false }
  checkSubs (st3.cs.size + 1) st3.subs
  return cmds.map (patchHeredocs st2.bodies)
where
  asksForPlace : Bool → List Char → Bool
    | _, [] => false
    | fresh, c :: rest =>
      (if c == '.' then fresh && rest.head?.any Char.isWhitespace
        else if c == '$' then ['_'].isPrefixOf rest || ['{', '_'].isPrefixOf rest
        else (c == 'L' || c == 'D' || c == 'S' || c == 'R' || c == 'E' || c == 'B' || c == 'c' || c == 's') &&
          ["LINENO", "DEBUG", "SECONDS", "RANDOM", "EPOCH", "BASH_COMMAND", "BASH_SUBSHELL", "caller", "source"].any
            (fun w => w.toList.isPrefixOf (c :: rest))) ||
      asksForPlace (c.isWhitespace || c == ';' || c == '&' || c == '|' || c == '(' || c == '{') rest

def parseScript (src : String) (line : Option Nat := none) : Except SynErr SCmd := do
  let (cmd, subs) ← parseBody src line
  if !subs.isEmpty then checkSubs (src.length + 1) subs
  return cmd

def isIncomplete (src : String) : Bool :=
  if hasTrailingUnescapedBackslash src then true
  else
    match parseScript src with
    | .error e => e.incomplete
    | .ok _ => false


theorem patchHeredocs_empty_simple (a : List (String × SWord)) (w : List SWord) :
    patchHeredocs [] (.simple a w []) = .simple a w [] := rfl

theorem patchHeredocs_empty_arith (ps : List SPart) :
    patchHeredocs [] (.arithC ps) = .arithC ps := rfl

theorem patchHeredocs_empty_funDef (n src : String) :
    patchHeredocs [] (.funDef n src) = .funDef n src := rfl

theorem patchList_nil (bodies : List (Nat × String)) :
    patchList bodies [] = [] := rfl

theorem patchAndOr_nil (bodies : List (Nat × String)) :
    patchAndOr bodies [] = [] := rfl

theorem patchOpt_none (bodies : List (Nat × String)) :
    patchOpt bodies none = none := rfl

theorem patchArms_nil (bodies : List (Nat × String)) :
    patchArms bodies [] = [] := rfl

theorem hasTrailingUnescapedBackslash_empty :
    hasTrailingUnescapedBackslash "" = false := by decide

theorem hasTrailingUnescapedBackslash_single :
    hasTrailingUnescapedBackslash "echo hi\\" = true := by decide

theorem hasTrailingUnescapedBackslash_escaped :
    hasTrailingUnescapedBackslash "echo hi\\\\" = false := by decide

theorem pEof_empty_st : pEof { cs := #[], pos := 0 } = true := rfl

theorem pPeek_empty_st : pPeek { cs := #[], pos := 0 } = none := rfl

theorem pSkipHws_empty_st : (pSkipHws { cs := #[], pos := 0 }).pos = 0 := rfl

theorem scanCmdSubBody_nested_quoted :
    (match scanCmdSubBody { cs := "echo \"a$(echo \"b$(echo c)\")\")".toList.toArray, pos := 0 } with
     | .ok (body, _) => some body
     | .error _ => none) =
    some "echo \"a$(echo \"b$(echo c)\")\"" := by
  decide +kernel

theorem scanCmdSubBody_case :
    (match scanCmdSubBody { cs := "case a in a) b;; esac) c".toList.toArray, pos := 0 } with
     | .ok (body, _) => some body
     | .error _ => none) =
    some "case a in a) b;; esac" := by
  decide +kernel

theorem scanParamBrace_multidigit :
    (match scanParamBrace { cs := "10}".toList.toArray, pos := 0 } with
     | .ok (.param name "" [], _) => some name
     | _ => none) = some "10" := by
  decide


theorem decodeAnsiC_newline_tab :
    decodeAnsiC "a\\nb\\tc" = "a\nb\tc" := by decide

theorem decodeAnsiC_quote_backslash :
    decodeAnsiC "\\\'\\\\" = "'\\" := by decide

theorem decodeAnsiC_cr :
    decodeAnsiC "x\\ry" = "x\ry" := by decide

theorem decodeAnsiC_hex_A :
    decodeAnsiC "\\x41" = "A" := by decide

theorem decodeAnsiC_octal_esc :
    decodeAnsiC "\\033" = String.singleton (Char.ofNat 27) := by decide

theorem decodeAnsiC_e_eq_octal :
    decodeAnsiC "\\e" = decodeAnsiC "\\033" := by decide

theorem wordIs_exact (cs : Array Char) (w : List Char) (i : Nat) :
    wordIs cs w i = true ↔
      (∀ k, (h : k < w.length) → cs[i + k]? = some w[k]) ∧ cs[i + w.length]?.all isWordBreak = true := by
  induction w generalizing i with
  | nil => simp [wordIs]
  | cons c rest ih =>
    simp only [wordIs, Bool.and_eq_true, beq_iff_eq, ih, List.length_cons]
    constructor
    · rintro ⟨first, others, stop⟩
      refine ⟨fun k h => ?_, by rwa [Nat.add_assoc, Nat.add_comm 1] at stop⟩
      cases k with
      | zero => simpa using first
      | succ k => simpa [Nat.add_assoc, Nat.add_comm 1] using others k (by omega)
    · rintro ⟨each, stop⟩
      refine ⟨by simpa using each 0 (by omega), fun k h => ?_, by rwa [Nat.add_assoc, Nat.add_comm 1]⟩
      have here := each (k + 1) (by omega)
      rw [List.getElem_cons_succ] at here
      simpa [Nat.add_assoc, Nat.add_comm 1] using here

theorem easyEnd_ends (cs : Array Char) (f : Nat) (inDq : Bool) (i : Nat) :
    (easyEnd cs f inDq i).all (fun j => i ≤ j && cs[j]? == some ')') = true := by
  cases h : easyEnd cs f inDq i with
  | none => rfl
  | some j => simpa using easyEnd_closes cs f inDq i j h

theorem easyCase_ends (cs : Array Char) (f : Nat) (place : Place) (word inDq again : Bool) (i : Nat) :
    (easyCase cs f place word inDq again i).all (fun r => i ≤ r.1 && cs[r.1]? == some ')') = true := by
  cases h : easyCase cs f place word inDq again i with
  | none => rfl
  | some r => simpa using easyCase_closes cs f place word inDq again i r.1 r.2 h

end Leash.ShellParse

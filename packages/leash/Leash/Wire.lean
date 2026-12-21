
namespace Leash.Wire

abbrev hexDigit (n : Nat) : Char := Nat.digitChar n

def unhexDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3
  | '4' => some 4 | '5' => some 5 | '6' => some 6 | '7' => some 7
  | '8' => some 8 | '9' => some 9
  | 'a' | 'A' => some 10 | 'b' | 'B' => some 11
  | 'c' | 'C' => some 12 | 'd' | 'D' => some 13
  | 'e' | 'E' => some 14 | 'f' | 'F' => some 15
  | _ => none

theorem unhexDigit_hexDigit (n : Nat) (h : n < 16) :
    unhexDigit (hexDigit n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

theorem hexDigit_ne_nl (n : Nat) : hexDigit n ≠ '\n' := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => simp [hexDigit, Nat.digitChar]

theorem hexDigit_ne_cr (n : Nat) : hexDigit n ≠ '\r' := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => simp [hexDigit, Nat.digitChar]

def escapeChar (c : Char) : List Char :=
  if c == '\\' then ['\\', '\\']
  else if c == '"' then ['\\', '"']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat == 8 then ['\\', 'b']
  else if c.toNat == 12 then ['\\', 'f']
  else if c.toNat < 32 then
    ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else
    [c]

def escapeChars : List Char → List Char
  | [] => []
  | c :: cs => escapeChar c ++ escapeChars cs

def unescapeChars : List Char → Option (List Char)
  | [] => some []
  | '\\' :: '\\' :: rest => (unescapeChars rest).map ('\\' :: ·)
  | '\\' :: '"' :: rest => (unescapeChars rest).map ('"' :: ·)
  | '\\' :: 'n' :: rest => (unescapeChars rest).map ('\n' :: ·)
  | '\\' :: 'r' :: rest => (unescapeChars rest).map ('\r' :: ·)
  | '\\' :: 't' :: rest => (unescapeChars rest).map ('\t' :: ·)
  | '\\' :: 'b' :: rest => (unescapeChars rest).map (Char.ofNat 8 :: ·)
  | '\\' :: 'f' :: rest => (unescapeChars rest).map (Char.ofNat 12 :: ·)
  | '\\' :: 'u' :: h1 :: h2 :: h3 :: h4 :: rest =>
    match unhexDigit h1, unhexDigit h2, unhexDigit h3, unhexDigit h4 with
    | some d1, some d2, some d3, some d4 =>
      let code := d1 * 4096 + d2 * 256 + d3 * 16 + d4
      (unescapeChars rest).map (Char.ofNat code :: ·)
    | _, _, _, _ => none
  | '\\' :: _ => none
  | c :: rest => (unescapeChars rest).map (c :: ·)

theorem unescapeChars_cons_ne_bs (c : Char) (rest : List Char) (h : c ≠ '\\') :
    unescapeChars (c :: rest) = (unescapeChars rest).map (c :: ·) := by
  cases rest with
  | nil => simp [unescapeChars]
  | cons c2 r2 =>
    simp [unescapeChars, h]

theorem unescapeChars_escapeChar_append (c : Char) (rest : List Char) :
    unescapeChars (escapeChar c ++ rest) = (unescapeChars rest).map (c :: ·) := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; simp [unescapeChars]
  · simp [h1]
    by_cases h2 : c = '"'
    · subst h2; simp [unescapeChars]
    · simp [h2]
      by_cases h3 : c = '\n'
      · subst h3; simp [unescapeChars]
      · simp [h3]
        by_cases h4 : c = '\r'
        · subst h4; simp [unescapeChars]
        · simp [h4]
          by_cases h5 : c = '\t'
          · subst h5; simp [unescapeChars]
          · simp [h5]
            by_cases h6 : c.toNat = 8
            · have hc : c = Char.ofNat 8 := by rw [← h6, Char.ofNat_toNat]
              simp [unescapeChars, hc]
            · simp [h6]
              by_cases h7 : c.toNat = 12
              · have hc : c = Char.ofNat 12 := by rw [← h7, Char.ofNat_toNat]
                simp [unescapeChars, hc]
              · simp [h7]
                by_cases h8 : c.toNat < 32
                · simp [h8, unescapeChars]
                  have hd1 : c.toNat / 16 < 16 := by omega
                  have hd2 : c.toNat % 16 < 16 := by omega
                  rw [unhexDigit_hexDigit (c.toNat / 16) hd1, unhexDigit_hexDigit (c.toNat % 16) hd2]
                  simp [show unhexDigit '0' = some 0 from rfl]
                  have hrec : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
                  rw [hrec, Char.ofNat_toNat]
                · rw [ite_eq_right h8]
                  simp only [List.singleton_append]
                  exact unescapeChars_cons_ne_bs c rest h1

theorem unescapeChars_escapeChars (cs : List Char) :
    unescapeChars (escapeChars cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold escapeChars
    rw [unescapeChars_escapeChar_append, ih]
    rfl

def escapeString (s : String) : String :=
  String.ofList (escapeChars s.toList)

def unescapeString (s : String) : Option String :=
  (unescapeChars s.toList).map String.ofList

theorem escape_unescape_roundtrip (s : String) :
    unescapeString (escapeString s) = some s := by
  unfold unescapeString escapeString
  rw [String.toList_ofList, unescapeChars_escapeChars]
  simp [String.ofList_toList]

theorem escapeChar_no_nl (c : Char) : '\n' ∉ escapeChar c := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; decide
  · simp [h1]
    by_cases h2 : c = '"'
    · subst h2; decide
    · simp [h2]
      by_cases h3 : c = '\n'
      · subst h3; decide
      · simp [h3]
        by_cases h4 : c = '\r'
        · subst h4; decide
        · simp [h4]
          by_cases h5 : c = '\t'
          · subst h5; decide
          · simp [h5]
            by_cases h6 : c.toNat = 8
            · simp [h6]
            · simp [h6]
              by_cases h7 : c.toNat = 12
              · simp [h7]
              · simp [h7]
                by_cases h8 : c.toNat < 32
                · simp [h8]
                  exact ⟨(hexDigit_ne_nl (c.toNat / 16)).symm, (hexDigit_ne_nl (c.toNat % 16)).symm⟩
                · simp [h8]
                  exact fun h => h3 h.symm

theorem escapeChar_no_cr (c : Char) : '\r' ∉ escapeChar c := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; decide
  · simp [h1]
    by_cases h2 : c = '"'
    · subst h2; decide
    · simp [h2]
      by_cases h3 : c = '\n'
      · subst h3; decide
      · simp [h3]
        by_cases h4 : c = '\r'
        · subst h4; decide
        · simp [h4]
          by_cases h5 : c = '\t'
          · subst h5; decide
          · simp [h5]
            by_cases h6 : c.toNat = 8
            · simp [h6]
            · simp [h6]
              by_cases h7 : c.toNat = 12
              · simp [h7]
              · simp [h7]
                by_cases h8 : c.toNat < 32
                · simp [h8]
                  exact ⟨(hexDigit_ne_cr (c.toNat / 16)).symm, (hexDigit_ne_cr (c.toNat % 16)).symm⟩
                · simp [h8]
                  exact fun h => h4 h.symm

theorem escapeChars_no_nl (cs : List Char) : '\n' ∉ escapeChars cs := by
  induction cs with
  | nil => simp [escapeChars]
  | cons c rest ih =>
    simp [escapeChars, escapeChar_no_nl c, ih]

theorem escapeChars_no_cr (cs : List Char) : '\r' ∉ escapeChars cs := by
  induction cs with
  | nil => simp [escapeChars]
  | cons c rest ih =>
    simp [escapeChars, escapeChar_no_cr c, ih]

structure WireReq where
  code : String
  reset : Bool := false

structure WireResp where
  ok : Bool
  exitCode : Int
  stdout : String
  stderr : String
  cwd : String
  durationMs : Nat
  reset : Bool

def boolChars (b : Bool) : List Char :=
  if b then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e']

def natCharsAux (n : Nat) (acc : List Char) : List Char :=
  if h : n < 10 then
    hexDigit n :: acc
  else
    natCharsAux (n / 10) (hexDigit (n % 10) :: acc)
termination_by n
decreasing_by omega

def natChars (n : Nat) : List Char :=
  natCharsAux n []

def intChars : Int → List Char
  | .ofNat n => natChars n
  | .negSucc n => '-' :: natChars (n + 1)

def quoteChars (s : String) : List Char :=
  '"' :: (escapeChars s.toList ++ ['"'])

def frameChars (r : WireResp) : List Char :=
  "{\"ok\":".toList ++ boolChars r.ok ++
  ",\"exit_code\":".toList ++ intChars r.exitCode ++
  ",\"stdout\":".toList ++ quoteChars r.stdout ++
  ",\"stderr\":".toList ++ quoteChars r.stderr ++
  ",\"cwd\":".toList ++ quoteChars r.cwd ++
  ",\"duration_ms\":".toList ++ natChars r.durationMs ++
  ",\"reset\":".toList ++ boolChars r.reset ++
  ['}']

def frameLine (r : WireResp) : String :=
  String.ofList (frameChars r)

theorem boolChars_no_nl (b : Bool) : '\n' ∉ boolChars b := by
  cases b <;> decide

theorem boolChars_no_cr (b : Bool) : '\r' ∉ boolChars b := by
  cases b <;> decide

theorem quoteChars_no_nl (s : String) : '\n' ∉ quoteChars s := by
  simp [quoteChars, escapeChars_no_nl]

theorem quoteChars_no_cr (s : String) : '\r' ∉ quoteChars s := by
  simp [quoteChars, escapeChars_no_cr]

theorem natCharsAux_no_nl (n : Nat) (acc : List Char) (hacc : '\n' ∉ acc) :
    '\n' ∉ natCharsAux n acc := by
  unfold natCharsAux
  split
  · simp [hacc]; exact (hexDigit_ne_nl n).symm
  · exact natCharsAux_no_nl (n / 10) (hexDigit (n % 10) :: acc) (by simp [hacc]; exact (hexDigit_ne_nl (n % 10)).symm)
termination_by n
decreasing_by omega

theorem natCharsAux_no_cr (n : Nat) (acc : List Char) (hacc : '\r' ∉ acc) :
    '\r' ∉ natCharsAux n acc := by
  unfold natCharsAux
  split
  · simp [hacc]; exact (hexDigit_ne_cr n).symm
  · exact natCharsAux_no_cr (n / 10) (hexDigit (n % 10) :: acc) (by simp [hacc]; exact (hexDigit_ne_cr (n % 10)).symm)
termination_by n
decreasing_by omega

theorem natChars_no_nl (n : Nat) : '\n' ∉ natChars n :=
  natCharsAux_no_nl n [] (by simp)

theorem natChars_no_cr (n : Nat) : '\r' ∉ natChars n :=
  natCharsAux_no_cr n [] (by simp)

theorem intChars_no_nl (n : Int) : '\n' ∉ intChars n := by
  cases n with
  | ofNat m => exact natChars_no_nl m
  | negSucc m => simp [intChars, natChars_no_nl]

theorem intChars_no_cr (n : Int) : '\r' ∉ intChars n := by
  cases n with
  | ofNat m => exact natChars_no_cr m
  | negSucc m => simp [intChars, natChars_no_cr]

theorem frameChars_no_newline (r : WireResp) :
    '\n' ∉ frameChars r ∧ '\r' ∉ frameChars r := by
  constructor
  · simp [frameChars, boolChars_no_nl, intChars_no_nl, natChars_no_nl, quoteChars_no_nl]
  · simp [frameChars, boolChars_no_cr, intChars_no_cr, natChars_no_cr, quoteChars_no_cr]

theorem frameLine_no_newline (r : WireResp) :
    '\n' ∉ (frameLine r).toList ∧ '\r' ∉ (frameLine r).toList := by
  unfold frameLine
  rw [String.toList_ofList]
  exact frameChars_no_newline r

private def skipWs : List Char → List Char
  | ' ' :: r | '\t' :: r | '\n' :: r | '\r' :: r => skipWs r
  | xs => xs

private def takeJsonStr (acc : List Char) : List Char → Except String (List Char × List Char)
  | [] => .error "unterminated string"
  | '"' :: r => .ok (acc.reverse, r)
  | '\\' :: c :: r => takeJsonStr (c :: '\\' :: acc) r
  | '\\' :: [] => .error "trailing backslash"
  | c :: r => takeJsonStr (c :: acc) r

private def parseJsonStr : List Char → Except String (String × List Char)
  | '"' :: r => do
      let (raw, rest) ← takeJsonStr [] r
      match unescapeChars raw with
      | some cs => .ok (String.ofList cs, rest)
      | none => .error "invalid string escape"
  | _ => .error "expected string"

def skipNum : List Char → List Char
  | c :: r =>
      if (c >= '0' && c <= '9') || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-' then skipNum r
      else c :: r
  | [] => []

mutual
def skipJsonValFuel : Nat → List Char → Except String (List Char)
  | 0, _ => .error "nesting limit exceeded"
  | f + 1, xs =>
      match skipWs xs with
      | '"' :: r => do let (_, rest) ← takeJsonStr [] r; .ok rest
      | '{' :: r => skipObjFuel f (skipWs r)
      | '[' :: r => skipArrFuel f (skipWs r)
      | 't' :: 'r' :: 'u' :: 'e' :: r => .ok r
      | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => .ok r
      | 'n' :: 'u' :: 'l' :: 'l' :: r => .ok r
      | c :: r =>
          if c == '-' || (c >= '0' && c <= '9') then .ok (skipNum r)
          else .error s!"unexpected char '{c}'"
      | [] => .error "unexpected end of input"

def skipObjFuel : Nat → List Char → Except String (List Char)
  | 0, _ => .error "nesting limit exceeded"
  | _ + 1, '}' :: r => .ok r
  | f + 1, xs => do
      let (_, r1) ← parseJsonStr xs
      match skipWs r1 with
      | ':' :: r2 =>
          let r3 ← skipJsonValFuel f r2
          match skipWs r3 with
          | ',' :: r4 => skipObjFuel f (skipWs r4)
          | '}' :: r4 => .ok r4
          | _ => .error "expected ',' or '}'"
      | _ => .error "expected ':'"

def skipArrFuel : Nat → List Char → Except String (List Char)
  | 0, _ => .error "nesting limit exceeded"
  | _ + 1, ']' :: r => .ok r
  | f + 1, xs => do
      let r1 ← skipJsonValFuel f xs
      match skipWs r1 with
      | ',' :: r2 => skipArrFuel f (skipWs r2)
      | ']' :: r2 => .ok r2
      | _ => .error "expected ',' or ']'"
end

def skipJsonVal (xs : List Char) : Except String (List Char) :=
  skipJsonValFuel (xs.length + 1) xs

def parseReqFieldsFuel : Nat → List Char → Option String → Bool →
    Except String (Option String × Bool × List Char)
  | 0, _, _, _ => .error "too many fields"
  | f + 1, xs, code, reset =>
      match skipWs xs with
      | '}' :: r => .ok (code, reset, r)
      | rest => do
          let (k, r1) ← parseJsonStr rest
          match skipWs r1 with
          | ':' :: r2 =>
              let (code', reset', r3) ←
                if k == "code" then do
                  let (v, rem) ← parseJsonStr (skipWs r2)
                  .ok (some v, reset, rem)
                else if k == "reset" then
                  match skipWs r2 with
                  | 't' :: 'r' :: 'u' :: 'e' :: rem => .ok (code, true, rem)
                  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rem => .ok (code, false, rem)
                  | _ => do let rem ← skipJsonValFuel f r2; .ok (code, reset, rem)
                else do
                  let rem ← skipJsonValFuel f r2
                  .ok (code, reset, rem)
              match skipWs r3 with
              | ',' :: r4 => parseReqFieldsFuel f r4 code' reset'
              | '}' :: r4 => .ok (code', reset', r4)
              | _ => .error "expected ',' or '}'"
          | _ => .error "expected ':'"

def parseReqFields (xs : List Char) (code : Option String) (reset : Bool) :
    Except String (Option String × Bool × List Char) :=
  parseReqFieldsFuel (xs.length + 1) xs code reset

def decodeReq (line : String) : Except String WireReq :=
  match skipWs line.toList with
  | '{' :: r => do
      let (codeOpt, reset, rem) ← parseReqFields r none false
      match skipWs rem with
      | [] =>
          match codeOpt with
          | some code => .ok { code, reset }
          | none => .error "missing or invalid 'code'"
      | _ => .error "trailing garbage"
  | _ => .error "expected JSON object"

private theorem skipWs_len_le (xs : List Char) : (skipWs xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [skipWs]
  | cons c r ih =>
    unfold skipWs
    split <;> simp_all <;> omega

private theorem skipNum_len_le (xs : List Char) : (skipNum xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [skipNum]
  | cons c r ih =>
    unfold skipNum
    split <;> simp_all
    omega

private theorem takeJsonStr_len_le (acc xs : List Char) {raw rest : List Char}
    (h : takeJsonStr acc xs = .ok (raw, rest)) : rest.length ≤ xs.length := by
  fun_induction takeJsonStr acc xs with
  | case1 => cases h
  | case2 acc r =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; simp
  | case3 acc c r ih =>
    have := ih h; simp at this ⊢; omega
  | case4 => cases h
  | case5 acc c r _ _ _ ih =>
    have := ih h; simp at this ⊢; omega

private theorem parseJsonStr_len_le (xs : List Char) {s : String} {rest : List Char}
    (h : parseJsonStr xs = .ok (s, rest)) : rest.length ≤ xs.length := by
  cases xs with
  | nil => cases h
  | cons c r =>
    by_cases hc : c = '"'
    · subst hc
      simp only [parseJsonStr, bind, Except.bind] at h
      cases ht : takeJsonStr [] r with
      | error e => simp [ht] at h
      | ok p =>
        rcases p with ⟨raw, r1⟩
        simp only [ht] at h
        cases hu : unescapeChars raw with
        | none => simp [hu] at h
        | some cs =>
          simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have := takeJsonStr_len_le [] r ht
          simp; omega
    · simp [parseJsonStr, hc] at h

private theorem skipJsonValFuel_len_le_aux (f : Nat) :
    (∀ xs rest, skipJsonValFuel f xs = .ok rest → rest.length ≤ xs.length) ∧
    (∀ xs rest, skipObjFuel f xs = .ok rest → rest.length ≤ xs.length) ∧
    (∀ xs rest, skipArrFuel f xs = .ok rest → rest.length ≤ xs.length) := by
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> (intro xs rest h; simp [skipJsonValFuel, skipObjFuel, skipArrFuel] at h)
  | succ f ih =>
    rcases ih with ⟨ihVal, ihObj, ihArr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro xs rest h
      have hws := skipWs_len_le xs
      simp only [skipJsonValFuel] at h
      split at h
      · simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i r heq _ _ ht
          cases h; have := takeJsonStr_len_le [] r ht; rw [heq] at hws; simp at hws ⊢; omega
      · rename_i r heq
        have := ihObj _ _ h; have := skipWs_len_le r; rw [heq] at hws; simp at hws ⊢; omega
      · rename_i r heq
        have := ihArr _ _ h; have := skipWs_len_le r; rw [heq] at hws; simp at hws ⊢; omega
      · rename_i r heq; cases h; rw [heq] at hws; simp at hws ⊢; omega
      · rename_i r heq; cases h; rw [heq] at hws; simp at hws ⊢; omega
      · rename_i r heq; cases h; rw [heq] at hws; simp at hws ⊢; omega
      · rename_i c r _ _ _ _ _ _ heq
        split at h
        · cases h; have := skipNum_len_le r; rw [heq] at hws; simp at hws ⊢; omega
        · cases h
      · cases h
    · intro xs rest h
      cases xs with
      | nil => simp [skipObjFuel, parseJsonStr, bind, Except.bind] at h
      | cons c r =>
        by_cases hc : c = '}'
        · subst hc; simp [skipObjFuel] at h; subst h; simp
        · rw [skipObjFuel] at h
          rotate_left
          · intro _ ht; exact hc (List.cons.inj ht).1
          simp only [bind, Except.bind] at h
          cases hp : parseJsonStr (c :: r) with
          | error e => simp [hp] at h
          | ok p =>
            rcases p with ⟨k, r1⟩
            simp only [hp] at h
            have hp_le := parseJsonStr_len_le (c :: r) hp
            have hw1 := skipWs_len_le r1
            split at h
            · rename_i r2 heq1
              rw [heq1] at hw1
              cases hv : skipJsonValFuel f r2 with
              | error e => simp [hv] at h
              | ok r3 =>
                simp only [hv] at h
                have hv_le := ihVal r2 r3 hv
                have hw3 := skipWs_len_le r3
                split at h
                · rename_i r4 heq3
                  rw [heq3] at hw3
                  have ho := ihObj _ _ h
                  have hw4 := skipWs_len_le r4
                  simp at hp_le hw1 hw3 hw4 ho ⊢; omega
                · rename_i r4 heq3
                  rw [heq3] at hw3
                  cases h; simp at hp_le hw1 hw3 ⊢; omega
                · cases h
            · cases h
    · intro xs rest h
      cases xs with
      | nil =>
        cases f <;> simp [skipArrFuel, skipJsonValFuel, skipWs, bind, Except.bind] at h
      | cons c r =>
        by_cases hc : c = ']'
        · subst hc; simp [skipArrFuel] at h; subst h; simp
        · have hstep : skipArrFuel (f + 1) (c :: r) =
            match skipJsonValFuel f (c :: r) with
            | .error e => .error e
            | .ok r1 =>
              match skipWs r1 with
              | ',' :: r2 => skipArrFuel f (skipWs r2)
              | ']' :: r2 => .ok r2
              | _ => .error "expected ',' or ']'" := by
            rw [skipArrFuel]
            simp only [bind, Except.bind]
            · cases skipJsonValFuel f (c :: r) <;> rfl
            · intro _ ht; exact hc (List.cons.inj ht).1
          rw [hstep] at h
          cases hv : skipJsonValFuel f (c :: r) with
          | error e => simp [hv] at h
          | ok r1 =>
            simp only [hv] at h
            have hv_le := ihVal (c :: r) r1 hv
            have hw1 := skipWs_len_le r1
            split at h
            · rename_i r2 heq1
              rw [heq1] at hw1
              have ha := ihArr _ _ h
              have hw2 := skipWs_len_le r2
              simp at hv_le hw1 hw2 ha ⊢; omega
            · rename_i r2 heq1
              rw [heq1] at hw1
              cases h; simp at hv_le hw1 ⊢; omega
            · cases h

theorem skipJsonValFuel_zero (xs : List Char) :
    skipJsonValFuel 0 xs = .error "nesting limit exceeded" := rfl

theorem skipJsonVal_len_le (xs rest : List Char) (h : skipJsonVal xs = .ok rest) :
    rest.length ≤ xs.length :=
  (skipJsonValFuel_len_le_aux (xs.length + 1)).1 xs rest h

theorem skipJsonVal_true (r : List Char) :
    skipJsonVal ('t' :: 'r' :: 'u' :: 'e' :: r) = .ok r := by
  simp [skipJsonVal, skipJsonValFuel, skipWs]

theorem skipJsonVal_false (r : List Char) :
    skipJsonVal ('f' :: 'a' :: 'l' :: 's' :: 'e' :: r) = .ok r := by
  simp [skipJsonVal, skipJsonValFuel, skipWs]

theorem skipJsonVal_null (r : List Char) :
    skipJsonVal ('n' :: 'u' :: 'l' :: 'l' :: r) = .ok r := by
  simp [skipJsonVal, skipJsonValFuel, skipWs]

theorem decodeReq_empty :
    decodeReq "" = .error "expected JSON object" := by
  simp [decodeReq, skipWs]

theorem decodeReq_missing_code :
    decodeReq "{}" = .error "missing or invalid 'code'" := by
  simp [decodeReq, skipWs, parseReqFields, parseReqFieldsFuel, bind, Except.bind]

private theorem hexDigit_ne_quote (n : Nat) : hexDigit n ≠ '"' := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => simp [hexDigit, Nat.digitChar]

private theorem hexDigit_ne_bs (n : Nat) : hexDigit n ≠ '\\' := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => simp [hexDigit, Nat.digitChar]

private theorem takeJsonStr_escapeChar_append (c : Char) (acc tail : List Char) :
    takeJsonStr acc (escapeChar c ++ tail) = takeJsonStr ((escapeChar c).reverse ++ acc) tail := by
  unfold escapeChar
  by_cases h1 : c = '\\'
  · subst h1; simp [takeJsonStr]
  · simp [h1]
    by_cases h2 : c = '"'
    · subst h2; simp [takeJsonStr]
    · simp [h2]
      by_cases h3 : c = '\n'
      · subst h3; simp [takeJsonStr]
      · simp [h3]
        by_cases h4 : c = '\r'
        · subst h4; simp [takeJsonStr]
        · simp [h4]
          by_cases h5 : c = '\t'
          · subst h5; simp [takeJsonStr]
          · simp [h5]
            by_cases h6 : c.toNat = 8
            · simp [h6, takeJsonStr]
            · simp [h6]
              by_cases h7 : c.toNat = 12
              · simp [h7, takeJsonStr]
              · simp [h7]
                by_cases h8 : c.toNat < 32
                · simp [h8, takeJsonStr, hexDigit_ne_quote, hexDigit_ne_bs]
                · simp [h8, takeJsonStr, h1]

private theorem takeJsonStr_escapeChars_append (cs acc rest : List Char) :
    takeJsonStr acc (escapeChars cs ++ '"' :: rest) =
      .ok (acc.reverse ++ escapeChars cs, rest) := by
  induction cs generalizing acc with
  | nil => simp [escapeChars, takeJsonStr]
  | cons c cs ih =>
    simp only [escapeChars, List.append_assoc]
    rw [takeJsonStr_escapeChar_append]
    rw [ih]
    simp [List.append_assoc]

theorem decodeReq_code_reset_roundtrip (code : String) (reset : Bool) :
    decodeReq (String.ofList (['{', '"', 'c', 'o', 'd', 'e', '"', ':'] ++
      quoteChars code ++ [',', '"', 'r', 'e', 's', 'e', 't', '"', ':'] ++
      boolChars reset ++ ['}'])) = .ok { code, reset } := by
  cases reset <;>
    simp [decodeReq, String.toList_ofList, skipWs, parseReqFields, parseReqFieldsFuel,
      parseJsonStr, takeJsonStr, quoteChars, boolChars,
      takeJsonStr_escapeChars_append, unescapeChars, unescapeChars_escapeChars,
      String.ofList_toList, bind, Except.bind]

end Leash.Wire

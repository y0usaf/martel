import Cleanker.Core

namespace Cleanker.Meaning

open Cleanker.Core

def Has (d : ByteArray) (i : Nat) : Bytes → Prop
  | [] => True
  | b :: p => i < d.size ∧ byte d i = b ∧ Has d (i + 1) p

instance decHas (d : ByteArray) : (i : Nat) → (p : Bytes) → Decidable (Has d i p)
  | _, [] => isTrue trivial
  | i, b :: p =>
    if h : i < d.size then
      if hb : d[i] = b then
        match decHas d (i + 1) p with
        | isTrue hp => isTrue ⟨h, by simp [byte, h, hb], hp⟩
        | isFalse hp => isFalse fun hh => hp hh.2.2
      else isFalse fun hh => hb (by have := hh.2.1; simpa [byte, h] using this)
    else isFalse fun hh => h hh.1

def First (P : Nat → Prop) (i j : Nat) : Prop := i ≤ j ∧ P j ∧ ∀ t, i ≤ t → t < j → ¬ P t

def While (d : ByteArray) (p : UInt8 → Bool) (i j : Nat) : Prop :=
  First (fun t => d.size ≤ t ∨ p (byte d t) = false) i j

def LineEnd (d : ByteArray) (i j : Nat) : Prop := While d (· != 10) i j

def Past (d : ByteArray) (p : Bytes) (i j : Nat) : Prop :=
  (∃ k, First (Has d · p) i k ∧ j = k + p.length) ∨ ((∀ k, i ≤ k → ¬ Has d k p) ∧ j = d.size)

def beforeCr (d : ByteArray) (i e : Nat) : Nat := if i < e ∧ byte d (e - 1) = 13 then e - 1 else e

def isBlank (b : UInt8) : Bool := b == 32 || b == 9 || b == 13

def before (d : ByteArray) (i : Nat) : UInt8 := if i = 0 then 0 else byte d (i - 1)

def StartsLine (d : ByteArray) (i : Nat) : Prop := i = 0 ∨ before d i = 10

def LineOf (d : ByteArray) (i s : Nat) : Prop := s ≤ i ∧ StartsLine d s ∧ ∀ t, s ≤ t → t < i → byte d t ≠ 10

def OnlyBlankBefore (d : ByteArray) (i : Nat) : Prop :=
  ∃ s, LineOf d i s ∧ ∀ t, s ≤ t → t < i → isBlank (byte d t) = true

inductive Move (σ ρ : Type) where
  | stop (r : ρ)
  | go (s : σ) (i : Nat)

inductive Walk {σ ρ : Type} (next : σ → Nat → Move σ ρ) : σ → Nat → ρ → Prop where
  | stop {s i r} : next s i = .stop r → Walk next s i r
  | go {s i s' i' r} : next s i = .go s' i' → Walk next s' i' r → Walk next s i r

def tripled : Bytes → Bool
  | [x, y, z] => x == y && y == z
  | _ => false

def strNext (d : ByteArray) (q : StrSpec) (_ : Unit) (i : Nat) : Move Unit Nat :=
  if d.size ≤ i then .stop d.size
  else if q.multi = false ∧ (byte d i = 10 ∨ byte d i = 13) then .stop i
  else if q.esc ≠ [] ∧ Has d i q.esc then .go () (i + 1 + q.esc.length)
  else if Has d i q.cl then
    if q.dbl = true ∧ Has d (i + q.cl.length) q.cl then .go () (i + 1 + (2 * q.cl.length - 1))
    else if tripled q.cl = true ∧ Has d (i + 1) q.cl then .go () (i + 1)
    else .stop (i + q.cl.length)
  else .go () (i + 1)

def blockNext (d : ByteArray) (q : BlockSpec) (depth i : Nat) : Move Nat Nat :=
  if d.size ≤ i then .stop d.size
  else if q.nested = true ∧ Has d i q.op then .go (depth + 1) (i + 1 + (q.op.length - 1))
  else if Has d i q.cl then
    if depth ≤ 1 then .stop (i + q.cl.length) else .go (depth - 1) (i + 1 + (q.cl.length - 1))
  else .go depth (i + 1)

def contNext (d : ByteArray) (_ : Unit) (i : Nat) : Move Unit Nat :=
  if d.size ≤ i then .stop d.size
  else if byte d i = 10 then .stop i
  else if byte d i = 92 then .go () (if Has d (i + 1) [13, 10] then i + 3 else i + 2)
  else .go () (i + 1)

def parensNext (d : ByteArray) (s : UInt8 × Nat) (i : Nat) : Move (UInt8 × Nat) Nat :=
  if d.size ≤ i then .stop d.size
  else if s.1 ≠ 0 then
    if byte d i = s.1 then .go (0, s.2) (i + 1)
    else if byte d i = 92 then .go s (i + 2)
    else .go s (i + 1)
  else if byte d i = 34 ∨ byte d i = 39 then .go (byte d i, s.2) (i + 1)
  else if byte d i = 40 then .go (0, s.2 + 1) (i + 1)
  else if byte d i = 41 then if s.2 ≤ 1 then .stop (i + 1) else .go (0, s.2 - 1) (i + 1)
  else .go s (i + 1)

def regexNext (d : ByteArray) (inClass : Bool) (i : Nat) : Move Bool (Option Nat) :=
  if d.size ≤ i ∨ byte d i = 10 ∨ byte d i = 13 then .stop none
  else if byte d i = 92 then .go inClass (i + 2)
  else if inClass = true then .go (byte d i != 93) (i + 1)
  else if byte d i = 91 then .go true (i + 1)
  else if byte d i = 47 then .stop (some (i + 1))
  else .go false (i + 1)

def sigilNext (d : ByteArray) (close : UInt8) (_ : Unit) (i : Nat) : Move Unit Nat :=
  if d.size ≤ i then .stop d.size
  else if byte d i = 92 then .go () (i + 2)
  else if byte d i = close then .stop (i + 1)
  else .go () (i + 1)

def holeNext (d : ByteArray) (m : IM) (_ : Unit) (i : Nat) : Move Unit (Nat × Bool) :=
  if d.size ≤ i then .stop (d.size, false)
  else match m.lits.find? (fun l => decide (Has d i l.1)) with
    | some l => .go () (i + 1 + (l.1.length - 1 + l.2))
    | none => match m.opens.find? (fun o => decide (Has d i o.1)) with
      | some o => .stop (i + o.2, true)
      | none =>
        if m.esc = true ∧ byte d i = 92 then .go () (i + 2)
        else if Has d i m.cl then .stop (i + m.cl.length, false)
        else if m.multi = false ∧ byte d i = 10 then .stop (i, false)
        else .go () (i + 1)

abbrev Rule := Tok → Prop

def code (j : Nat) : Tok := { kind := .code, stop := j }
def lit (j : Nat) : Tok := { kind := .lit, stop := j }
def com (j : Nat) : Tok := { kind := .com, stop := j }

def outsidePhp (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Rule := fun t =>
  L.php = true ∧ m.php = false ∧
    ((∃ k, First (Has d · [60, 63]) i k ∧
        t = { lit (if Has d (k + 2) [112, 104, 112] then k + 5 else if Has d (k + 2) [61] then k + 3 else k + 2) with php := some true }) ∨
      ((∀ k, i ≤ k → ¬ Has d k [60, 63]) ∧ t = lit d.size))

def shebang (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.shebang = true ∧ i = 0 ∧ Has d 0 [35, 33] ∧ byte d 2 ≠ 91 ∧ ∃ j, LineEnd d 0 j ∧ t = lit j

def recipe (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Rule := fun t =>
  L.tabsRecipe = true ∧ (m.recipe = true ∨ (byte d i = 9 ∧ StartsLine d i)) ∧
    ∃ e, LineEnd d i e ∧
      t = { code (e + 1) with recipe := decide (i < beforeCr d i e ∧ byte d (beforeCr d i e - 1) = 92) }

def Deeper (d : ByteArray) (base p : Nat) : Prop :=
  (∃ e, LineEnd d p e ∧ ∀ t, p ≤ t → t < e → isBlank (byte d t) = true) ∨ (∀ t, p ≤ t → t ≤ p + base → byte d t = 32)

def yamlBlock (d : ByteArray) (i : Nat) (m : Mode) : Rule := fun t =>
  ∃ base, m.yblk = some base ∧ byte d i = 10 ∧
    ∃ j, First (fun p => d.size ≤ p ∨ (byte d (p - 1) = 10 ∧ ¬ Deeper d base p)) (i + 1) j ∧ t = { lit j with yblk := some none }

def phpClose (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.php = true ∧ Has d i [63, 62] ∧ t = { code (i + 2) with php := some false }

def notMarkerEnd (b : UInt8) : Bool := !(b == 10 || b == 13 || b == 32 || b == 9)

def ClosesHere (d : ByteArray) (marker : Bytes) (tabs : Bool) (p j : Nat) : Prop :=
  ∃ e s, LineEnd d p e ∧ (if tabs = true then While d (· == 9) p s else s = p) ∧ j = beforeCr d p e ∧
    j = s + marker.length ∧ Has d s marker

def heredoc (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.heredoc = true ∧ Has d i [60, 60] ∧ byte d (i + 2) ≠ 60 ∧
    ∃ tabs from_ to_ marker q, tabs = decide (byte d (i + 2) = 45) ∧ from_ = (if tabs = true then i + 3 else i + 2) ∧
      While d notMarkerEnd from_ to_ ∧ to_ = from_ + marker.length ∧ Has d from_ marker ∧ marker ≠ [] ∧ 34 ∉ marker ∧ 39 ∉ marker ∧
      LineEnd d to_ q ∧ q < d.size ∧
      ((∃ p j, First (fun p => byte d (p - 1) = 10 ∧ ∃ j, ClosesHere d marker tabs p j) (q + 1) p ∧ ClosesHere d marker tabs p j ∧ t = lit j) ∨
        ((∀ p j, q < p → byte d (p - 1) = 10 → ¬ ClosesHere d marker tabs p j) ∧ t = lit d.size))

def hereStart (d : ByteArray) (i : Nat) (h : Bytes × Bytes) : Nat :=
  if byte d (i + h.1.length) = 13 then i + h.1.length + 1 else i + h.1.length

def hereString (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  ∃ h, L.here.find? (fun h => decide (Has d i h.1 ∧ Has d (hereStart d i h) [10])) = some h ∧
    ((∃ p, First (fun p => byte d (p - 1) = 10 ∧ Has d p h.2) (hereStart d i h + 1) p ∧ t = lit (p + h.2.length)) ∨
      ((∀ p, hereStart d i h < p → byte d (p - 1) = 10 → ¬ Has d p h.2) ∧ t = lit d.size))

def charPrefix (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  ∃ p, L.chars.find? (fun p => decide (Has d i p)) = some p ∧ t = lit (i + p.length + 1)

def lineString (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  (∃ p ∈ L.lineStrs, Has d i p) ∧ ∃ j, LineEnd d i j ∧ t = lit j

def LongBracket (d : ByteArray) (i j : Nat) : Prop :=
  Has d i [91] ∧ ∃ k, While d (· == 61) (i + 1) k ∧ Has d k [91] ∧ Past d (93 :: List.replicate (k - (i + 1)) 61 ++ [93]) (k + 1) j

def longComment (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.longBracket = true ∧ Has d i [45, 45] ∧ ∃ j, LongBracket d (i + 2) j ∧ t = com j

def longString (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.longBracket = true ∧ ∃ j, LongBracket d i j ∧ t = lit j

def cdata (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  ∃ c, L.cdata.find? (fun c => decide (Has d i c.1)) = some c ∧ ∃ j, Past d c.2 (i + c.1.length) j ∧ t = lit j

def isTagByte (b : UInt8) : Bool := b == 95 || isAlpha b || isDigit b

def DollarTag (d : ByteArray) (i j : Nat) : Prop :=
  Has d i [36] ∧ (byte d (i + 1) = 95 ∨ isAlpha (byte d (i + 1)) = true ∨ byte d (i + 1) = 36) ∧
    ∃ k, While d isTagByte (i + 1) k ∧ Has d k [36] ∧ j = k + 1

def dollarString (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.dollar = true ∧ ∃ e, DollarTag d i e ∧ ∃ j, Past d (d.extract i e).data.toList e j ∧ t = lit j

def urlCall (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.url = true ∧ lower (byte d i) = 117 ∧ lower (byte d (i + 1)) = 114 ∧ lower (byte d (i + 2)) = 108 ∧ byte d (i + 3) = 40 ∧
    ∃ j, Walk (parensNext d) (0, 0) (i + 3) j ∧ t = lit j

def escaped (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.escape ≠ [] ∧ Has d i L.escape ∧ t = lit (i + L.escape.length + 1)

def rubyBlock (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.rubyDoc = true ∧ StartsLine d i ∧ Has d i [61, 98, 101, 103, 105, 110] ∧
    ((∃ k j, First (Has d · [10, 61, 101, 110, 100]) i k ∧ LineEnd d (k + 1) j ∧ t = com j) ∨
      ((∀ k, i ≤ k → ¬ Has d k [10, 61, 101, 110, 100]) ∧ t = com d.size))

def CharEnd (d : ByteArray) (i j : Nat) : Prop :=
  (byte d (i + 1) = 92 ∧ ∃ k, First (fun t => byte d t = 39 ∨ byte d t = 10) (i + 2) k ∧ byte d k = 39 ∧ k < i + 16 ∧ j = k + 1) ∨
    (byte d (i + 1) ≠ 92 ∧ byte d (i + 1) ≠ 10 ∧ byte d (i + 1) ≠ 39 ∧
      j = i + 1 + utf8Len (byte d (i + 1)) + 1 ∧ Has d (i + 1 + utf8Len (byte d (i + 1))) [39])

def charLiteral (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.charLit = true ∧ byte d i = 39 ∧
    (L.charIdent = true → isIdent (before d i) = false ∧ before d i ≠ 39 ∧ before d i ≠ 46) ∧ ∃ j, CharEnd d i j ∧ t = lit j

def rawString (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.rawStr = true ∧ isIdent (before d i) = false ∧
    ∃ r k j, (Has d i [98, 114] ∧ r = i + 2 ∨ Has d i [114] ∧ r = i + 1) ∧
      While d (· == 35) r k ∧ Has d k [34] ∧ Past d (34 :: List.replicate (k - r) 35) (k + 1) j ∧ t = lit j

def cppDelim (c : UInt8) : Bool := c != 40 && c != 41 && c != 92 && !isWs c && c != 34

def cppRawString (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.cppRaw = true ∧ isIdent (before d i) = false ∧ Has d i [82, 34] ∧
    ∃ k j, While d cppDelim (i + 2) k ∧ k ≤ i + 18 ∧ Has d k [40] ∧
      Past d (41 :: (d.extract (i + 2) k).data.toList ++ [34]) (k + 1) j ∧ t = lit j

def questionChar (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.qmark = true ∧ byte d i = 63 ∧ isIdent (before d i) = false ∧ i + 1 < d.size ∧
    t = lit (if byte d (i + 1) = 92 then i + 3 else i + 1 + utf8Len (byte d (i + 1)))

def SigilEnd (d : ByteArray) (o : UInt8) (s j : Nat) : Prop :=
  if (o = 34 ∨ o = 39) ∧ Has d s [o, o] then
    (∃ k, First (Has d · [o, o, o]) (s + 2) k ∧ While d isAlpha (k + 3) j) ∨
      ((∀ k, s + 2 ≤ k → ¬ Has d k [o, o, o]) ∧ j = d.size)
  else o ∈ [47, 124, 34, 39, 40, 91, 123, 60] ∧ ∃ e, Walk (sigilNext d (sigilClose o)) () s e ∧ While d isAlpha e j

def sigil (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.sigils = true ∧ byte d i = 126 ∧ isAlpha (byte d (i + 1)) = true ∧
    ∃ k j, While d isAlpha (i + 1) k ∧ SigilEnd d (byte d k) (k + 1) j ∧ t = lit j

def holeEdge (d : ByteArray) (i : Nat) (m : Mode) : Rule := fun t =>
  ∃ depth q rest, m.ip = (depth, q) :: rest ∧
    ((byte d i = q.ob ∧ t = { code (i + 1) with ip := some ((depth + 1, q) :: rest) }) ∨
      (byte d i ≠ q.ob ∧ byte d i = q.cb ∧
        ((∃ outer, depth = outer + 1 ∧ t = { code (i + 1) with ip := some ((outer, q) :: rest) }) ∨
          (depth = 0 ∧ ∃ j again, Walk (holeNext d q) () (i + 1) (j, again) ∧
            t = { lit j with ip := some (if again = true then (0, q) :: rest else rest) }))))

def word (d : ByteArray) (m : Mode) : Bytes := (d.extract m.wordFrom m.wordTo).data.toList

def fPrefix (w : Bytes) : Bool :=
  w.length ≤ 2 && w.all (fun x => x == 102 || x == 70 || x == 114 || x == 82) && w.any (fun x => x == 102 || x == 70)

def WordFits (d : ByteArray) (m : Mode) (rule : Nat) : Prop :=
  match rule with
  | 1 => m.inWord = true ∧ fPrefix (word d m) = true
  | 2 => m.inWord = true
  | 3 => ¬ (m.inWord = true ∧ word d m = [114])
  | _ => True

instance (d : ByteArray) (m : Mode) (rule : Nat) : Decidable (WordFits d m rule) := by
  unfold WordFits; split <;> infer_instance

def holeString (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Rule := fun t =>
  ∃ q, L.istrs.find? (fun q => decide (Has d i q.op ∧ WordFits d m q.word)) = some q ∧
    ∃ j opened, Walk (holeNext d q.m) () (i + q.op.length) (j, opened) ∧
      t = { lit j with ip := if opened = true then some ((0, q.m) :: m.ip) else none }

def quotedString (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  (L.yaml = true → (byte d i = 39 ∨ byte d i = 34) → OnlyBlankBefore d i ∨ before d i ∈ [32, 9, 58, 91, 123, 44, 45, 63]) ∧
    ∃ q, L.strs.find? (fun q => decide (Has d i q.op)) = some q ∧ ∃ j, Walk (strNext d q) () (i + q.op.length) j ∧ t = lit j

def blockComment (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  ∃ q, L.blocks.find? (fun q => decide (Has d i q.op)) = some q ∧ ∃ j, Walk (blockNext d q) 1 (i + q.op.length) j ∧ t = com j

def wordBreak : Bytes := [32, 9, 13, 10, 59, 124, 38, 40, 41, 60, 62, 96]

def MarkerFits (L : Spec) (d : ByteArray) (i : Nat) (p : Bytes) : Prop :=
  Has d i p ∧ (L.lineStartOnly = true → OnlyBlankBefore d i) ∧
    (L.hashWord = true → p = [35] → i = 0 ∨ before d i ∈ wordBreak) ∧
    (L.yaml = true → OnlyBlankBefore d i ∨ before d i = 32 ∨ before d i = 9) ∧
    (L.hashNoBracket = true → p = [35] → byte d (i + 1) ≠ 91) ∧
    (L.hsDash = true → p = [45, 45] → ∀ k, While d (· == 45) i k → hsSym (byte d k) = false)

def lineComment (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  ∃ p before after, L.line = before ++ p :: after ∧ MarkerFits L d i p ∧ (∀ q ∈ before, ¬ MarkerFits L d i q) ∧
    if L.lineCont = true then ∃ j, Walk (contNext d) () (i + p.length) j ∧ t = com j
    else ∃ e, LineEnd d (i + p.length) e ∧ t = com (if e < d.size then beforeCr d (i + p.length) e else e)

def regexWords : List Bytes :=
  ["return", "typeof", "instanceof", "in", "of", "new", "delete", "void", "throw", "case", "do", "else", "yield", "await"].map
    (·.toUTF8.data.toList)

def RegexMayStart (d : ByteArray) (i : Nat) (m : Mode) : Prop :=
  before d i ≠ 60 ∧
    (m.sig ∈ ([0, 40, 44, 61, 58, 91, 33, 38, 124, 63, 123, 125, 59, 43, 45, 42, 37, 60, 62, 126, 94] : Bytes) ∨
      isIdent m.sig = true ∧ word d m ∈ regexWords)

def regexLiteral (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Rule := fun t =>
  L.regex = true ∧ byte d i = 47 ∧ RegexMayStart d i m ∧
    ∃ k j, Walk (regexNext d) false (i + 1) (some k) ∧ While d isAlpha k j ∧ t = lit j

def KeyColumn (d : ByteArray) (i c : Nat) : Prop :=
  ∃ s k, LineOf d i s ∧ First (fun t => t = i ∨ (byte d t ≠ 32 ∧ byte d t ≠ 45)) s k ∧ c = if k = i then 0 else k - s

def yamlHeader (L : Spec) (d : ByteArray) (i : Nat) : Rule := fun t =>
  L.yaml = true ∧ (byte d i = 124 ∨ byte d i = 62) ∧ (before d i = 32 ∨ before d i = 58 ∨ before d i = 45) ∧
    (∃ a k, While d (fun c => c == 43 || c == 45 || isDigit c) (i + 1) a ∧ While d (fun c => c == 32 || c == 9) a k ∧
      (d.size ≤ k ∨ byte d k = 10 ∨ byte d k = 13 ∨ byte d k = 35)) ∧
    ∃ c, KeyColumn d i c ∧ t = { code (i + 1) with yblk := some (some c) }

def rules (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : List Rule :=
  [outsidePhp L d i m, shebang L d i, recipe L d i m, yamlBlock d i m, phpClose L d i, heredoc L d i, hereString L d i,
    charPrefix L d i, lineString L d i, longComment L d i, longString L d i, cdata L d i, dollarString L d i, urlCall L d i,
    escaped L d i, rubyBlock L d i, charLiteral L d i, rawString L d i, cppRawString L d i, questionChar L d i, sigil L d i,
    holeEdge d i m, holeString L d i m, quotedString L d i, blockComment L d i, lineComment L d i, regexLiteral L d i m,
    yamlHeader L d i]

def FirstRule (i : Nat) : List Rule → Rule
  | [], t => t = code (i + 1)
  | r :: rs, t => r t ∨ ((∀ u, ¬ r u) ∧ FirstRule i rs t)

def see (d : ByteArray) (k : Kind) (m : Mode) (i : Nat) : Mode :=
  if k = .com ∨ isWs (byte d i) = true then { m with inWord := false }
  else if k = .code ∧ isIdent (byte d i) = true then
    { m with sig := byte d i, wordFrom := if m.inWord = true then m.wordFrom else i, wordTo := i + 1, inWord := true }
  else { m with sig := byte d i, wordFrom := 0, wordTo := 0, inWord := false }

def after (d : ByteArray) (m : Mode) (t : Tok) (i j : Nat) : Mode :=
  (List.range' i (j - i)).foldl (see d t.kind)
    { m with recipe := t.recipe, php := t.php.getD m.php, yblk := t.yblk.getD m.yblk, ip := t.ip.getD m.ip }

structure Piece where
  kind : Kind
  start : Nat
  stop : Nat

inductive Reads (L : Spec) (d : ByteArray) : Nat → Mode → List Piece → Prop where
  | done {i m} : d.size ≤ i → Reads L d i m []
  | piece {i j m t ps} : i < d.size → FirstRule i (rules L d i m) t → j = min (max t.stop (i + 1)) d.size →
      Reads L d j (after d m t i j) ps → Reads L d i m (⟨t.kind, i, j⟩ :: ps)

def Reading (L : Spec) (d : ByteArray) (ps : List Piece) : Prop := Reads L d 0 {} ps

end Cleanker.Meaning

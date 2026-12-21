import Tsp.Json
import Tsp.Blob

namespace Tsp

def SafeChar (c : Char) : Prop := 32 ≤ c.toNat ∧ c ≠ ';'

def SafeByte (b : UInt8) : Prop := 32 ≤ b.toNat ∧ b ≠ 59

instance (c : Char) : Decidable (SafeChar c) := inferInstanceAs (Decidable (_ ∧ _))
instance (b : UInt8) : Decidable (SafeByte b) := inferInstanceAs (Decidable (_ ∧ _))

def Safe (s : String) : Prop := ∀ c ∈ s.toList, SafeChar c

instance (s : String) : Decidable (Safe s) := inferInstanceAs (Decidable (∀ c ∈ s.toList, SafeChar c))

def SafeBytes (b : ByteArray) : Prop := ∀ x ∈ b.data.toList, SafeByte x

theorem Safe.append {a b : String} (ha : Safe a) (hb : Safe b) : Safe (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem Safe.push {a : String} {c : Char} (ha : Safe a) (hc : SafeChar c) : Safe (a.push c) := by
  intro x hx
  rw [String.toList_push, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (ha x) (fun h => h ▸ hc)

theorem safe_empty : Safe "" := by decide

namespace Json

theorem hexDigit_safe (n : Nat) (h : n < 16) : SafeChar (hexDigit n) := by
  revert n
  decide

theorem escapeChar_safe (c : Char) : Safe (escapeChar c) := by
  unfold escapeChar
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  rename_i hsemi
  split
  · refine Safe.push (Safe.push (by decide) (hexDigit_safe _ ?_)) (hexDigit_safe _ ?_) <;> omega
  · rename_i hlow
    intro x hx
    rw [Char.toString_eq_singleton, String.toList_singleton, List.mem_singleton] at hx
    subst hx
    exact ⟨by omega, hsemi⟩

theorem escape_safe (s : String) : Safe (escape s) := by
  unfold escape
  suffices h : ∀ (l : List Char) (out : String), Safe out →
      Safe (l.foldl (fun out c => out ++ escapeChar c) out) from h _ _ safe_empty
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons c _ ih => exact fun out h => ih _ (h.append (escapeChar_safe c))

theorem quote_safe (s : String) : Safe (quote s) :=
  Safe.append (Safe.append (by decide) (escape_safe s)) (by decide)

theorem digits_safe (n : Nat) : Safe (digits n) := by
  intro c hc
  have h : c.isDigit := by
    simp only [digits, Nat.repr, String.toList_ofList] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 : 48 ≤ c.toNat := h.1
  have h9 : c.toNat ≤ 57 := h.2
  refine ⟨by omega, ?_⟩
  intro hs
  subst hs
  exact absurd h9 (by decide)

theorem pad_safe (w n : Nat) : Safe (pad n w) := by
  induction w generalizing n with
  | zero => exact safe_empty
  | succ w ih => exact (ih _).push (hexDigit_safe _ (by omega))

theorem renderDec_safe (d : Dec) : Safe (renderDec d) := by
  unfold renderDec
  have hs : Safe (if d.mant < 0 then "-" else "") := by split <;> decide
  simp only
  split
  · exact hs.append (digits_safe _)
  · exact ((hs.append (digits_safe _)).append (by decide)).append (pad_safe _ _)

mutual

theorem render_safe : (j : Json) → Safe j.render
  | null => by unfold render; decide
  | bool true => by unfold render; decide
  | bool false => by unfold render; decide
  | num d => by unfold render; exact renderDec_safe d
  | str s => by unfold render; exact quote_safe s
  | arr l => by
    unfold render
    exact Safe.append (Safe.append (by decide) (renderItems_safe l)) (by decide)
  | obj l => by
    unfold render
    exact Safe.append (Safe.append (by decide) (renderFields_safe l)) (by decide)

theorem renderItems_safe : (l : List Json) → Safe (renderItems l)
  | [] => by unfold renderItems; exact safe_empty
  | [j] => by unfold renderItems; exact render_safe j
  | j :: k :: rest => by
    unfold renderItems
    exact ((render_safe j).append (by decide)).append (renderItems_safe (k :: rest))

theorem renderFields_safe : (l : List (String × Json)) → Safe (renderFields l)
  | [] => by unfold renderFields; exact safe_empty
  | [(k, j)] => by
    unfold renderFields
    exact ((quote_safe k).append (by decide)).append (render_safe j)
  | (k, j) :: p :: rest => by
    unfold renderFields
    exact ((((quote_safe k).append (by decide)).append (render_safe j)).append (by decide)).append
      (renderFields_safe (p :: rest))

end

end Json

theorem encodeChar_safe {c : Char} (h : SafeChar c) : ∀ b ∈ String.utf8EncodeChar c, SafeByte b := by
  have hs : c.val.toNat ≠ 59 := fun e => h.2 (Char.ext (UInt32.toNat.inj e))
  have h0 : 32 ≤ c.val.toNat := h.1
  intro b hb
  have key : 32 ≤ b.toNat ∧ b.toNat ≠ 59 := by
    simp only [String.utf8EncodeChar] at hb
    split at hb
    · simp only [List.mem_singleton] at hb
      subst hb
      rw [UInt8.toNat_ofNat']
      omega
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | hb <;> subst hb <;> rw [UInt8.toNat_ofNat'] <;> omega
      · split at hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with hb | hb | hb <;> subst hb <;> rw [UInt8.toNat_ofNat'] <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with hb | hb | hb | hb <;> subst hb <;> rw [UInt8.toNat_ofNat'] <;> omega
  exact ⟨key.1, fun e => key.2 (congrArg UInt8.toNat e)⟩

theorem Safe.bytes {s : String} (h : Safe s) : SafeBytes s.toUTF8 := by
  intro b hb
  have e : s.toUTF8 = s.toList.utf8Encode := by
    have := String.toByteArray_ofList (l := s.toList)
    rw [String.ofList_toList] at this
    exact this
  rw [e, List.utf8Encode, List.toList_data_toByteArray, List.mem_flatMap] at hb
  obtain ⟨c, hc, hb⟩ := hb
  exact encodeChar_safe (h c hc) b hb

structure Body where
  bytes : ByteArray
  safe : SafeBytes bytes

def Json.body (j : Json) : Body := ⟨j.render.toUTF8, (Json.render_safe j).bytes⟩

def Body.slice (b : Body) (i j : Nat) : Body where
  bytes := b.bytes.extract i j
  safe := by
    intro x hx
    rw [ByteArray.data_extract, Array.toList_extract] at hx
    exact b.safe x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

def pieces (size limit : Nat) : Nat := (size + limit - 1) / limit

def Body.chunks (b : Body) (limit : Nat) : List Body :=
  (List.range (pieces b.bytes.size limit)).map fun i => b.slice (i * limit) (i * limit + limit)

def joinBodies (l : List Body) : ByteArray := l.foldl (fun out b => out ++ b.bytes) ByteArray.empty

theorem chunks_bounded (b : Body) (limit : Nat) : ∀ c ∈ b.chunks limit, c.bytes.size ≤ limit := by
  intro c hc
  simp only [Body.chunks, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  simp only [Body.slice, ByteArray.size_extract]
  omega

theorem join_prefix (b : Body) (limit n : Nat) :
    joinBodies ((List.range n).map fun i => b.slice (i * limit) (i * limit + limit)) =
      b.bytes.extract 0 (n * limit) := by
  induction n with
  | zero =>
    apply ByteArray.ext
    simp [joinBodies]
  | succ n ih =>
    rw [List.range_succ, List.map_append, joinBodies, List.foldl_append]
    change joinBodies _ ++ (b.bytes.extract (n * limit) (n * limit + limit)) = _
    rw [ih, ByteArray.extract_append_extract, Nat.succ_mul]
    congr 1
    omega

theorem chunks_join (b : Body) (limit : Nat) (h : 0 < limit) :
    joinBodies (b.chunks limit) = b.bytes := by
  have cover : b.bytes.size ≤ pieces b.bytes.size limit * limit := by
    unfold pieces
    have h1 := Nat.div_add_mod (b.bytes.size + limit - 1) limit
    have h2 := Nat.mod_lt (b.bytes.size + limit - 1) h
    rw [Nat.mul_comm] at h1
    omega
  rw [Body.chunks, join_prefix]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le cover

inductive Verb where
  | query
  | «open»
  | frame
  | blob
  | close

def Verb.letter : Verb → String
  | query => "q"
  | «open» => "o"
  | frame => "f"
  | blob => "b"
  | close => "x"

structure Part where
  verb : Verb
  chunk : Option Nat
  more : Bool
  mime : Option Mime := none

def Part.head (p : Part) : String :=
  "_tsp;" ++ p.verb.letter ++ ";" ++
    (match p.mime with
    | some m => "mime=" ++ m.word ++ ";"
    | none => "") ++
    (match p.chunk with
    | some id => "c=" ++ Nat.repr id ++ ";" ++ (if p.more then "m=1;" else "")
    | none => "")

def escape : ByteArray := [27].toByteArray

def terminator : ByteArray := [27, 92].toByteArray

def apc (p : Part) (b : Body) : ByteArray := escape ++ (p.head.toUTF8 ++ b.bytes) ++ terminator

theorem head_printable (p : Part) : ∀ c ∈ p.head.toList, 32 ≤ c.toNat := by
  have lit : ∀ s : String, (∀ c ∈ s.toList, 32 ≤ c.toNat) → ∀ t : String,
      (∀ c ∈ t.toList, 32 ≤ c.toNat) → ∀ c ∈ (s ++ t).toList, 32 ≤ c.toNat := by
    intro s hs t ht c hc
    rw [String.toList_append, List.mem_append] at hc
    exact hc.elim (hs c) (ht c)
  unfold Part.head
  apply lit
  · apply lit
    · apply lit
      · apply lit
        · decide
        · cases p.verb <;> decide
      · decide
    · split
      · rename_i m _
        cases m <;> decide
      · decide
  · split
    · apply lit
      · apply lit
        · apply lit
          · decide
          · exact fun c hc => (Json.digits_safe _ c hc).1
        · decide
      · split <;> decide
    · decide

theorem encodeChar_printable {c : Char} (h : 32 ≤ c.toNat) :
    ∀ b ∈ String.utf8EncodeChar c, 32 ≤ b.toNat := by
  by_cases hs : c = ';'
  · subst hs
    decide
  · exact fun b hb => (encodeChar_safe ⟨h, hs⟩ b hb).1

theorem apc_sealed (p : Part) (b : Body) :
    ∃ inner : ByteArray, apc p b = escape ++ inner ++ terminator ∧
      ∀ x ∈ inner.data.toList, 32 ≤ x.toNat := by
  refine ⟨_, rfl, ?_⟩
  intro x hx
  rw [ByteArray.data_append, Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  · have e : p.head.toUTF8 = p.head.toList.utf8Encode := by
      have := String.toByteArray_ofList (l := p.head.toList)
      rw [String.ofList_toList] at this
      exact this
    rw [e, List.utf8Encode, List.toList_data_toByteArray, List.mem_flatMap] at hx
    obtain ⟨c, hc, hx⟩ := hx
    exact encodeChar_printable (head_printable p c hc) x hx
  · exact (b.safe x hx).1

def Body.ofText (s : String) : Body where
  bytes := (String.ofList (s.toList.filter fun c => decide (SafeChar c))).toUTF8
  safe := Safe.bytes (by
    intro c hc
    rw [String.toList_ofList, List.mem_filter] at hc
    exact of_decide_eq_true hc.2)

def parts (verb : Verb) (limit id : Nat) (b : Body) (mime : Option Mime := none) : List (Part × Body) :=
  if b.bytes.size ≤ limit then [({ verb, chunk := none, more := false, mime }, b)]
  else
    let cut := b.chunks limit
    cut.zipIdx.map fun (piece, i) =>
      ({ verb, chunk := some id, more := i + 1 < cut.length, mime := if i == 0 then mime else none }, piece)

theorem parts_bounded (verb : Verb) (limit id : Nat) (b : Body) (mime : Option Mime) :
    ∀ p ∈ parts verb limit id b mime, p.2.bytes.size ≤ limit := by
  intro p hp
  unfold parts at hp
  split at hp
  · rename_i h
    rw [List.mem_singleton] at hp
    exact hp ▸ h
  · simp only [List.mem_map] at hp
    obtain ⟨⟨c, i⟩, hc, rfl⟩ := hp
    exact chunks_bounded b limit c (List.fst_mem_of_mem_zipIdx hc)

theorem parts_join (verb : Verb) (limit id : Nat) (b : Body) (mime : Option Mime) (h : 0 < limit) :
    joinBodies ((parts verb limit id b mime).map Prod.snd) = b.bytes := by
  unfold parts
  split
  · simp [joinBodies]
  · rw [List.map_map]
    change joinBodies ((b.chunks limit).zipIdx.map Prod.fst) = b.bytes
    rw [List.zipIdx_map_fst]
    exact chunks_join b limit h

def send (verb : Verb) (limit id : Nat) (b : Body) (mime : Option Mime := none) : ByteArray :=
  (parts verb limit id b mime).foldl (fun out (p, piece) => out ++ apc p piece) ByteArray.empty

def message (verb : Verb) (limit id : Nat) (j : Json) : ByteArray := send verb limit id j.body

def blobMessage (limit id : Nat) (b : Blob) : ByteArray :=
  send .blob limit id (.ofText (base64 b.data)) (some b.mime)

end Tsp

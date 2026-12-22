namespace Cleanker.Arr

def aset (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then
    let b := a.push v
    (b.swap i a.size (by simp [b]; omega) (by simp [b])).pop
  else a

def amodify (a : Array α) (i : Nat) (f : α -> α) : Array α :=
  match a[i]? with | some x => aset a i (f x) | none => a

def arep (n : Nat) (v : α) : Array α :=
  let rec go : Nat → Array α → Array α
    | 0, out => out
    | k + 1, out => go k (out.push v)
  go n (Array.emptyWithCapacity n)

def amap (f : α -> β) (a : Array α) : Array β :=
  a.foldl (fun out x => out.push (f x)) (Array.emptyWithCapacity a.size)

def bytesEq (a b : ByteArray) : {r : Bool // r = true ↔ a = b} :=
  if hs : a.size = b.size then
    let rec go (i : Nat) (h : ∀ j, (hj : j < i) → (ha : j < a.size) → a[j] = b[j]) : {r : Bool // r = true ↔ a = b} :=
      if hi : i < a.size then
        if he : a[i] = b[i] then
          go (i + 1) fun j hj ha => by
            by_cases e : j = i
            · subst e; exact he
            · exact h j (by omega) ha
        else ⟨false, by simp; rintro rfl; exact he rfl⟩
      else ⟨true, by
        simp only [true_iff]
        exact ByteArray.ext_getElem hs fun j ha _ => h j (by omega) ha⟩
    termination_by a.size - i
    go 0 fun _ hj => absurd hj (Nat.not_lt_zero _)
  else ⟨false, by simp; rintro rfl; exact hs rfl⟩

def bmap (f : UInt8 -> UInt8) (d : ByteArray) : ByteArray :=
  let rec go : Nat → Nat → Array UInt8 → ByteArray
    | 0, _, out => ByteArray.mk out
    | k + 1, i, out => go k (i + 1) (out.push (f (d.get! i)))
  go d.size 0 (Array.emptyWithCapacity d.size)

def matchAt (tb kb : ByteArray) (off : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => tb.get! (off + k) == kb.get! k && matchAt tb kb off k

def hasBadByte (kb : ByteArray) (b1 b2 : UInt8) : Nat → Bool
  | 0 => false
  | k + 1 => let c := kb.get! k; c == b1 || c == b2 || hasBadByte kb b1 b2 k

def inWords (tbl w : String) : Bool :=
  let wb := w.toUTF8
  let n := wb.size
  if n == 0 || hasBadByte wb 32 32 n then false
  else
    let tb := tbl.toUTF8
    let lim := tb.size
    if n + 2 > lim then false
    else
      let rec go : Nat → Nat → Bool
        | 0, _ => false
        | f + 1, i =>
          if i + n + 1 ≥ lim then false
          else if tb.get! i == 32 && tb.get! (i + n + 1) == 32 && matchAt tb wb (i + 1) n then true
          else go f (i + 1)
      go (lim - n - 1) 0

def lookupWord (tbl key : String) : Option String :=
  let kb := key.toUTF8
  let n := kb.size
  if n == 0 || hasBadByte kb 32 58 n then none
  else
    let tb := tbl.toUTF8
    let lim := tb.size
    let rec findEnd : Nat → Nat → Nat
      | 0, e => e
      | f + 1, e => if e < lim && tb.get! e != 32 then findEnd f (e + 1) else e
    let rec go : Nat → Nat → Option String
      | 0, _ => none
      | f + 1, i =>
        if i + n + 2 ≥ lim then none
        else if tb.get! i == 32 && tb.get! (i + n + 1) == 58 && matchAt tb kb (i + 1) n then
          let st := i + n + 2
          String.fromUTF8? (tb.extract st (findEnd (lim - st) st))
        else go f (i + 1)
    go (lim - n) 0

class At (c : Type) (e : outParam Type) where
  ix : c -> Nat -> e

instance [Inhabited α] : At (Array α) α where
  ix a i := if h : i < a.size then a[i] else default

instance : At ByteArray UInt8 where
  ix a i := a.get! i

instance [Inhabited α] : At (List α) α where
  ix l i := l.getD i default

end Cleanker.Arr

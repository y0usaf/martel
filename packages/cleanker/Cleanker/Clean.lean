import Cleanker.Scan

namespace Cleanker.Clean

open Cleanker.Core Cleanker.Meaning Cleanker.Scan Cleanker.Rewrite Cleanker.Policy

def containers (lang : String) (d : ByteArray) : Array (Nat × Nat) × Array (Nat × Nat) :=
  if lang = "Tsx" then jsxContainers d (specOf lang) else (#[], #[])

def Cleaned (lang : String) (d new : ByteArray) : Prop :=
  ∃ ns cs, Found lang d ns ∧ Picks d (ns.map toRw) (containers lang d).1.toList 0 (ns.map toRw) cs ∧ Tidied d (Protected lang d) cs new

theorem cleaned_none {lang d} (h : Found lang d []) : Cleaned lang d d := ⟨[], [], h, .done, .inl ⟨rfl, rfl⟩⟩

def sameBrackets (lang : String) (a b : ByteArray) : Bool :=
  (Arr.bytesEq (codeBrackets (specOf lang) a (lang != "Tsx")) (codeBrackets (specOf lang) b (lang != "Tsx"))).1

def bracketsKept (lang : String) (hot : Hots (specOf lang)) (a b : ByteArray) : {r // r = sameBrackets lang a b} :=
  ⟨(Arr.bytesEq (codeBrackets (specOf lang) a (lang != "Tsx") hot) (codeBrackets (specOf lang) b (lang != "Tsx") hot)).1, by
    rw [codeBrackets_hots hot (Read.hotTable _), codeBrackets_hots (d := b) hot (Read.hotTable _)]; rfl⟩

inductive Verdict where
  | same
  | badText
  | risky (found : Nat)
  | write (new : ByteArray) (found : Nat)

def edit (alter : Option (ByteArray → ByteArray)) (c : ByteArray) : ByteArray := match alter with | none => c | some f => f c

def Danger (lang : String) (d : ByteArray) (ns : List SNode) (c : ByteArray) : Prop :=
  (containers lang d).2.any (collapses d (ns.map toRw) ·) = true ∨ sameBrackets lang d c = false

def Fair (lang : String) (dry : Bool) (alter : Option (ByteArray → ByteArray)) (d : ByteArray) : Verdict → Prop
  | .same => ∃ c, Cleaned lang d c ∧ edit alter c = d
  | .badText => String.fromUTF8? d = none
  | .risky _ => dry = false ∧ ∃ ns c, Found lang d ns ∧ Cleaned lang d c ∧ c ≠ d ∧ Danger lang d ns c
  | .write new _ => new ≠ d ∧ ∃ c, Cleaned lang d c ∧ new = edit alter c ∧ (dry = false → c = d ∨ sameBrackets lang d c = true)

def judge (lang : String) (hot : Hots (specOf lang)) (dry : Bool) (alter : Option (ByteArray → ByteArray)) (d : ByteArray) :
    {v // Fair lang dry alter d v} :=
  let ns := scanDataWith lang hot d
  if h0 : ns.1 = [] ∧ alter = none then ⟨.same, d, cleaned_none (h0.1 ▸ ns.2), by rw [h0.2]; rfl⟩
  else if h1 : (String.fromUTF8? d).isNone = true then ⟨.badText, by simpa [Fair] using h1⟩
  else
    let rw := ns.1.map toRw
    let box := containers lang d
    let c := stripSrc d (Protected lang d) marked (fun _ => guard lang d hot) rw box.1.toList
    have hc : Cleaned lang d c.1 := by
      obtain ⟨cs, h⟩ := c.2
      exact ⟨ns.1, cs, ns.2, h⟩
    if h2 : (Arr.bytesEq c.1 d).1 = true then
      have h2 := (Arr.bytesEq c.1 d).2.mp h2
      if h3 : (Arr.bytesEq (edit alter c.1) d).1 = true then ⟨.same, c.1, hc, (Arr.bytesEq _ _).2.mp h3⟩
      else ⟨.write (edit alter c.1) ns.1.length, fun h => h3 ((Arr.bytesEq _ _).2.mpr h), c.1, hc, rfl, fun _ => .inl h2⟩
    else if h4 : dry = false ∧ (box.2.any (collapses d rw ·) = true ∨ (bracketsKept lang hot d c.1).1 = false) then
      ⟨.risky ns.1.length, h4.1, ns.1, c.1, ns.2, hc, fun h => h2 ((Arr.bytesEq _ _).2.mpr h), h4.2.imp_right fun h => (bracketsKept lang hot d c.1).2 ▸ h⟩
    else if h3 : (Arr.bytesEq (edit alter c.1) d).1 = true then ⟨.same, c.1, hc, (Arr.bytesEq _ _).2.mp h3⟩
    else ⟨.write (edit alter c.1) ns.1.length, fun h => h3 ((Arr.bytesEq _ _).2.mpr h), c.1, hc, rfl, fun hd => .inr (by
      simp only [hd, true_and, not_or, Bool.not_eq_false, (bracketsKept lang hot d c.1).2] at h4; exact h4.2)⟩

structure Edit (dry : Bool) where
  lang : String
  path : String
  old : ByteArray → Prop
  new : ByteArray
  found : Nat
  alter : Option (ByteArray → ByteArray)
  read : ∃ b, old b
  fair : ∀ b, old b → Fair lang dry alter b (.write new found)

end Cleanker.Clean

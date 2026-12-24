import Cleanker.Laws

namespace Cleanker.Proofs

open Cleanker.Core Cleanker.Policy Cleanker.Read Cleanker.Meaning Cleanker.Scan

theorem baseChars_path (dir base : List Char) (h : '/' ∉ base) : baseChars (dir ++ '/' :: base) = base := by
  have hp : ∀ a ∈ base.reverse, (fun c => c != '/') a = true := by
    intro x hx
    simp only [bne_iff_ne, ne_eq]
    exact fun e => h (e ▸ List.mem_reverse.mp hx)
  simp only [baseChars, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [List.takeWhile_append_of_pos hp]
  simp

theorem readme_allowed (dir : List Char) : isAllowedMarkdown (dir ++ "/README.md".toList) = true := by
  have := baseChars_path dir "README.md".toList (by decide)
  simp only [isAllowedMarkdown]
  rw [show dir ++ "/README.md".toList = dir ++ '/' :: "README.md".toList by rfl, this]
  decide

theorem agents_allowed (dir : List Char) : isAllowedMarkdown (dir ++ "/AGENTS.md".toList) = true := by
  have := baseChars_path dir "AGENTS.md".toList (by decide)
  simp only [isAllowedMarkdown]
  rw [show dir ++ "/AGENTS.md".toList = dir ++ '/' :: "AGENTS.md".toList by rfl, this]
  decide

theorem stray_md_rejected (dir base : List Char) (h : '/' ∉ base) (h1 : startsWithL "README".toList base = false)
    (h2 : base ≠ "AGENTS.md".toList) : isAllowedMarkdown (dir ++ '/' :: base) = false := by
  simp only [isAllowedMarkdown, baseChars_path dir base h, h1, Bool.false_and, Bool.false_or]
  exact beq_eq_false_iff_ne.mpr h2

theorem markdown_by_last_name (dir base : List Char) (h : '/' ∉ base) : isAllowedMarkdown (dir ++ '/' :: base) = isAllowedMarkdown base := by
  have bare : baseChars base = base := by
    have whole := List.takeWhile_append_of_pos (p := fun c => c != '/') (l₂ := []) (l₁ := base.reverse) fun x hx => by
      simp only [bne_iff_ne, ne_eq]
      exact fun e => h (e ▸ List.mem_reverse.mp hx)
    simpa [baseChars] using congrArg List.reverse whole
  simp only [isAllowedMarkdown, baseChars_path dir base h, bare]

theorem readme_policy (dir : String) : mdPolicy (dir ++ "/README.md") = "keep" := by
  simp only [mdPolicy, String.toList_append, readme_allowed, ↓reduceIte]

def found (lang text : String) : Array (Nat × Nat) := (scanWith (specOf lang) (hotTable (specOf lang)) text.toUTF8).1

theorem second_run_can_find_more :
    found "JavaScript" "/**/#!`\n//x`" = #[(0, 4)] ∧ found "JavaScript" "#!`\n//x`" = #[(4, 8)] := by decide +kernel

def kept (lang text : String) (a z : Nat) : Bool :=
  let m := (Scan.guard lang text.toUTF8).1
  (List.range' a (z - a)).all (Scan.marked m)

theorem html_can_cut_inside_a_script_string :
    ((scanData "Html" "<script>`<style>/* c */</style>`</script>".toUTF8).1.map fun n => (n.s, n.e)) = [(16, 23)] ∧
      kept "Html" "<script>`<style>/* c */</style>`</script>" 16 23 = true := by decide +kernel

theorem plain_possible : Laws.Plain "TypeScript" := ⟨by decide, by decide, by decide⟩

theorem changed_string_refused {lang text new : String} {a z : Nat} (hl : Laws.Plain lang) (h1 : a < z) (h2 : z ≤ text.toUTF8.size)
    (h3 : kept lang text a z = true) (h4 : ¬ slice text.toUTF8 a z <:+: new.toUTF8.data.toList) :
    ¬ Clean.Cleaned lang text.toUTF8 new.toUTF8 :=
  Laws.changing_a_string_fails hl h1 h2 (fun t h5 h6 => ((Scan.guard lang text.toUTF8).2 t).mp
    (List.all_eq_true.mp h3 t (List.mem_range'_1.mpr ⟨h5, by omega⟩))) h4

end Cleanker.Proofs

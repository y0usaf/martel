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

theorem notes_rejected : isAllowedMarkdown "NOTES.md".toList = false := by decide
theorem docs_foo_rejected : isAllowedMarkdown "docs/foo.md".toList = false := by decide
theorem readme_bare : isAllowedMarkdown "README.md".toList = true := by decide
theorem agents_bare : isAllowedMarkdown "AGENTS.md".toList = true := by decide
theorem readme_policy (dir : String) : mdPolicy (dir ++ "/README.md") = "keep" := by
  simp only [mdPolicy, String.toList_append, readme_allowed, ↓reduceIte]

def found (lang text : String) : Array (Nat × Nat) := (scanWith (specOf lang) (hotTable (specOf lang)) text.toUTF8).1

def cut (lang text : String) (s e : Nat) (h : Fits text.toUTF8 0 [⟨s, e, ByteArray.empty⟩]) : ByteArray :=
  (tidy text.toUTF8 (Scan.Protected lang text.toUTF8) Scan.marked (fun _ => Scan.guard lang text.toUTF8) [⟨s, e, ByteArray.empty⟩] h).1

theorem python_hash_in_string : found "Python" "x = \"# no\" # yes" = #[(11, 16)] := by decide +kernel
theorem js_url_in_string : found "JavaScript" "u = \"https://x.io\" // c" = #[(19, 23)] := by decide +kernel
theorem c_block_in_string : found "C" "s = \"/* no */\"; /* yes */ t" = #[(16, 25)] := by decide +kernel
theorem rust_slashes_in_string : found "Rust" "let s = \"// no\"; // yes" = #[(17, 23)] := by decide +kernel
theorem lean_markers_in_string : found "Lean" "def s := \"-- /- no\" -- yes" = #[(20, 26)] := by decide +kernel
theorem lean_char_literal : found "Lean" "def c := '-' -- x" = #[(13, 17)] := by decide +kernel
theorem lean_nested_block : found "Lean" "/- outer /- inner -/ still comment -/ code" = #[(0, 37)] := by decide +kernel
theorem lean_shebang : found "Lean" "#!/usr/bin/env lean\n-- c\ndef x := 1" = #[(20, 24)] := by decide +kernel
theorem lisp_semicolon_in_string : found "Lisp" "(s \"; no\") ; yes" = #[(11, 16)] := by decide +kernel
theorem bash_shebang_and_hash_in_string : found "Bash" "#!/bin/bash\necho \"# no\" # yes" = #[(24, 29)] := by decide +kernel
theorem nix_hash_in_string : found "Nix" "{ a = \"# no\"; } # yes" = #[(16, 21)] := by decide +kernel

theorem second_run_can_find_more :
    found "JavaScript" "/**/#!`\n//x`" = #[(0, 4)] ∧ found "JavaScript" "#!`\n//x`" = #[(4, 8)] := by decide +kernel

def kept (lang text : String) (a z : Nat) : Bool :=
  let m := (Scan.guard lang text.toUTF8).1
  (List.range' a (z - a)).all (Scan.marked m)

theorem html_can_cut_inside_a_script_string :
    ((scanData "Html" "<script>`<style>/* c */</style>`</script>".toUTF8).1.map fun n => (n.s, n.e)) = [(16, 23)] ∧
      kept "Html" "<script>`<style>/* c */</style>`</script>" 16 23 = true := by decide +kernel

theorem spaces_inside_a_string_are_kept :
    cut "TypeScript" "const t = /* c */ `line one   \n  two`" 10 17 (by decide +kernel) = "const t =  `line one   \n  two`".toUTF8 ∧
      cut "TypeScript" "f(/* c */ `a  \r\n`)" 2 9 (by decide +kernel) = "f( `a  \r\n`)".toUTF8 ∧
      cut "Html" "<script>\nf(/* c */ `a  \n`)</script>" 11 18 (by decide +kernel) = "<script>\nf( `a  \n`)</script>".toUTF8 := by
  decide +kernel

theorem spaces_outside_a_string_still_go :
    cut "TypeScript" "f(`a  \n`)  // c" 11 15 (by decide +kernel) = "f(`a  \n`)".toUTF8 := by decide +kernel

theorem a_space_character_is_kept :
    cut "Lisp" "(f #\\  ; c\n)" 7 10 (by decide +kernel) = "(f #\\ \n)".toUTF8 := by decide +kernel

theorem last_line_of_a_string_is_kept :
    cut "Yaml" "a: |+\n  b\n\n# c\n" 11 14 (by decide +kernel) = "a: |+\n  b\n\n".toUTF8 := by decide +kernel

theorem changed_string_refused {lang text new : String} {a z : Nat} (hl : Laws.Plain lang) (h1 : a < z) (h2 : z ≤ text.toUTF8.size)
    (h3 : kept lang text a z = true) (h4 : ¬ slice text.toUTF8 a z <:+: new.toUTF8.data.toList) :
    ¬ Clean.Cleaned lang text.toUTF8 new.toUTF8 :=
  Laws.changing_a_string_fails hl h1 h2 (fun t h5 h6 => ((Scan.guard lang text.toUTF8).2 t).mp
    (List.all_eq_true.mp h3 t (List.mem_range'_1.mpr ⟨h5, by omega⟩))) h4

theorem trimming_a_string_is_refused :
    ¬ Clean.Cleaned "TypeScript" "f(/* c */ `a  \n`)".toUTF8 "f( `a\n`)".toUTF8 :=
  changed_string_refused (a := 10) (z := 16) ⟨by decide, by decide, by decide⟩ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dropping_a_blank_line_of_a_string_is_refused :
    ¬ Clean.Cleaned "Yaml" "a: |+\n  b\n\n# c\n".toUTF8 "a: |+\n  b\n".toUTF8 :=
  changed_string_refused (a := 5) (z := 11) ⟨by decide, by decide, by decide⟩ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Cleanker.Proofs

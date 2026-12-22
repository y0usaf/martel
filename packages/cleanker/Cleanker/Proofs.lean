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

def cut (text : String) (c : Cut) (h : Fits text.toUTF8 0 [c]) : ByteArray := (tidy text.toUTF8 [c] h).1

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

theorem spaces_inside_a_string_can_be_trimmed :
    cut "f(/* c */ `a  \n`)" ⟨2, 9, ByteArray.empty⟩ (by decide +kernel) = "f( `a\n`)".toUTF8 := by decide +kernel

end Cleanker.Proofs

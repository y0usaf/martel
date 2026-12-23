import OutputCheck.Tiny
import OutputCheck.Line
import OutputCheck.Rule

open OutputCheck

def expected : String → Option (List Nat)
  | "true" => some tinyFile
  | "line" => some lineFile
  | "rule" => some ruleFile
  | _ => none

def firstDiff (a b : List Nat) (i : Nat) : Option Nat :=
  match a, b with
  | [], [] => none
  | x :: xs, y :: ys => if x = y then firstDiff xs ys (i + 1) else some i
  | _, _ => some i

def main (args : List String) : IO UInt32 := do
  match args with
  | [name, path] =>
    match expected name with
    | none =>
      IO.eprintln s!"unknown program {name}"
      pure 2
    | some want =>
      let got := (← IO.FS.readBinFile path).toList.map (·.toNat)
      match firstDiff got want 0 with
      | none =>
        IO.println s!"{path}: the {got.length} bytes the proof is about"
        pure 0
      | some i =>
        IO.println s!"{path}: differs from the proved bytes at offset {i}"
        pure 1
  | _ =>
    IO.eprintln "usage: output-check (true|line|rule) FILE"
    pure 2

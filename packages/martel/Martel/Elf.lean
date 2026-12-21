import Martel.Compat

namespace Martel.Elf

def baseVaddr : Nat := 0x400000
def pageSize : Nat := 0x1000
def ehdrSize : Nat := 64
def phdrSize : Nat := 56

def align (v a : Nat) : Nat := (v + a - 1) / a * a

def phnum (bssSize : Nat) : Nat := if bssSize > 0 then 2 else 1

def codeOffset (phnum : Nat) : Nat := ehdrSize + phdrSize * phnum

def rodataVaddr (codeLen bssSize : Nat) : Nat :=
  baseVaddr + codeOffset (phnum bssSize) + codeLen

def bssVaddr (codeLen rodataLen : Nat) : Nat :=
  baseVaddr + align (codeOffset 2 + codeLen + rodataLen) pageSize

def codeVaddr (bssSize : Nat) : Nat := baseVaddr + codeOffset (phnum bssSize)

def le (n v : Nat) : List UInt8 :=
  (List.range n).map fun i => (v >>> (8 * i)).toUInt8

def ehdrBytes (entry ph : Nat) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
  le 2 2 ++ le 2 62 ++ le 4 1 ++
  le 8 entry ++ le 8 ehdrSize ++ le 8 0 ++ le 4 0 ++
  le 2 ehdrSize ++ le 2 phdrSize ++ le 2 ph ++ le 2 0 ++ le 2 0 ++ le 2 0

def phdrBytes (flags foff vaddr filesz memsz : Nat) : List UInt8 :=
  le 4 1 ++ le 4 flags ++ le 8 foff ++ le 8 vaddr ++ le 8 vaddr ++
  le 8 filesz ++ le 8 memsz ++ le 8 pageSize

def headerBytes (codeLen entryOffset rodataLen bssSize : Nat) : List UInt8 :=
  let ph := phnum bssSize
  let total := codeOffset ph + codeLen + rodataLen
  ehdrBytes (baseVaddr + codeOffset ph + entryOffset) ph ++
  phdrBytes 5 0 baseVaddr total total ++
  (if bssSize > 0 then phdrBytes 6 0 (bssVaddr codeLen rodataLen) 0 bssSize else [])

def image (code : ByteArray) (entryOffset : Nat) (rodata : ByteArray) (bssSize : Nat) : ByteArray :=
  let hdr := ByteArray.mk (headerBytes code.size entryOffset rodata.size bssSize).toArray
  hdr ++ code ++ rodata

def writeElf64 (path : System.FilePath) (code : ByteArray) (entryOffset : Nat)
    (rodata : ByteArray) (bssSize : Nat) : IO Unit := do
  let out := image code entryOffset rodata bssSize
  try
    let _ ← try IO.FS.removeFile path; pure () catch _ => pure ()
    let h ← IO.FS.Handle.mk path .write
    h.write out
    h.flush
    let child ← IO.Process.spawn {
      cmd := "chmod"
      args := #["755", path.toString]
      stdin := .null
      stdout := .null
      stderr := .null
    }
    let _ ← child.wait
  catch e =>
    throw (IO.userError s!"write {path}: {e}")

theorem le_length (n v : Nat) : (le n v).length = n := by
  simp [le]

theorem ehdrBytes_length (entry ph : Nat) : (ehdrBytes entry ph).length = ehdrSize := by
  simp [ehdrBytes, le_length, ehdrSize]

theorem phdrBytes_length (flags foff vaddr filesz memsz : Nat) :
    (phdrBytes flags foff vaddr filesz memsz).length = phdrSize := by
  simp [phdrBytes, le_length, phdrSize]

theorem headerBytes_length (codeLen entryOffset rodataLen bssSize : Nat) :
    (headerBytes codeLen entryOffset rodataLen bssSize).length = codeOffset (phnum bssSize) := by
  unfold headerBytes codeOffset phnum
  by_cases h : bssSize > 0 <;> simp [h, ehdrBytes_length, phdrBytes_length, ehdrSize, phdrSize]

theorem codeOffset_one : codeOffset 1 = 120 := rfl

theorem codeOffset_two : codeOffset 2 = 176 := rfl

end Martel.Elf

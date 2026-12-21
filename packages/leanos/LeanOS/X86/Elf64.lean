import LeanOS.X86.Encode

namespace LeanOS.X86

def baseVaddr : UInt64 := 0x400000
def codeOffset : Nat := 120
def entryVaddr : UInt64 := baseVaddr + 120

def rodataVaddr (codeLen : Nat) : UInt64 :=
  baseVaddr + 120 + codeLen.toUInt64

def elf64Header : List UInt8 :=
  [ 0x7f, 0x45, 0x4c, 0x46
  , 2, 1, 1, 0
  , 0, 0, 0, 0
  , 0, 0, 0, 0
  ] ++
  le16 2 ++
  le16 62 ++
  le32 1 ++
  le64 entryVaddr ++
  le64 64 ++
  le64 0 ++
  le32 0 ++
  le16 64 ++
  le16 56 ++
  le16 1 ++
  le16 0 ++
  le16 0 ++
  le16 0

def elf64Phdr (totalSize : UInt64) : List UInt8 :=
  le32 1 ++
  le32 5 ++
  le64 0 ++
  le64 baseVaddr ++
  le64 baseVaddr ++
  le64 totalSize ++
  le64 totalSize ++
  le64 0x1000

def buildElf64Bytes (code : List UInt8) (rodata : List UInt8) : List UInt8 :=
  let total := (codeOffset + code.length + rodata.length).toUInt64
  elf64Header ++ elf64Phdr total ++ code ++ rodata

def buildElf64 (code : List UInt8) (rodata : List UInt8) : ByteArray :=
  ByteArray.mk (buildElf64Bytes code rodata).toArray

theorem elf64Header_length : elf64Header.length = 64 := rfl

theorem elf64Phdr_length (total : UInt64) : (elf64Phdr total).length = 56 := by
  simp [elf64Phdr, le32, le64]

theorem elf64_prefix_length (total : UInt64) : (elf64Header ++ elf64Phdr total).length = 120 := by
  simp [elf64Header_length, elf64Phdr_length]

private theorem toList_loop_eq (bs : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i := by
  induction h : bs.size - i generalizing i acc with
  | zero =>
    unfold ByteArray.toList.loop
    have hge : ¬(i < bs.size) := by omega
    have hle : bs.data.toList.length ≤ i := by
      rw [Array.length_toList]
      exact Nat.le_of_not_lt hge
    simp only [hge, ↓reduceIte, List.drop_eq_nil_of_le hle, List.append_nil]
  | succ k ih =>
    unfold ByteArray.toList.loop
    have hlt : i < bs.size := by omega
    simp only [hlt, ↓reduceIte]
    have hiArr : i < bs.data.size := hlt
    have hGet : bs.get! i = bs.data[i]'hiArr := by
      change bs.data[i]! = bs.data[i]'hiArr
      exact getElem!_pos bs.data i hiArr
    rw [ih (i + 1) (bs.get! i :: acc) (by omega), hGet]
    have hi : i < bs.data.toList.length := by simpa [Array.length_toList] using hiArr
    rw [List.drop_eq_getElem_cons hi]
    simp [List.reverse_cons, List.append_assoc]

private theorem buildElf64_toList (code rodata : List UInt8) :
    (buildElf64 code rodata).toList = buildElf64Bytes code rodata := by
  unfold ByteArray.toList
  rw [toList_loop_eq]
  simp [buildElf64]

theorem elf64_size (code rodata : List UInt8) :
    (buildElf64 code rodata).size = 120 + code.length + rodata.length := by
  simp only [buildElf64, ByteArray.size, List.size_toArray, buildElf64Bytes, List.length_append, elf64Header_length, elf64Phdr_length]

theorem elf64_magic (code rodata : List UInt8) :
    (buildElf64 code rodata).toList.take 4 = [0x7f, 0x45, 0x4c, 0x46] := by
  rw [buildElf64_toList]
  rfl

theorem elf64_arch (code rodata : List UInt8) :
    let bs := (buildElf64 code rodata).toList
    bs[4]? = some 2 ∧
    bs[5]? = some 1 ∧
    bs[16]? = some 2 ∧
    bs[17]? = some 0 ∧
    bs[18]? = some 62 ∧
    bs[19]? = some 0 := by
  rw [buildElf64_toList]
  simp [buildElf64Bytes, elf64Header, le16, le32, le64]
  decide

theorem elf64_code_verbatim (code rodata : List UInt8) :
    ((buildElf64 code rodata).toList.drop 120).take code.length = code := by
  rw [buildElf64_toList]
  unfold buildElf64Bytes
  have hLen : (elf64Header ++ elf64Phdr (codeOffset + code.length + rodata.length).toUInt64).length = 120 :=
    elf64_prefix_length _
  rw [List.append_assoc, List.drop_append]
  rw [show 120 - (elf64Header ++ elf64Phdr (codeOffset + code.length + rodata.length).toUInt64).length = 0 by omega]
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq hLen)]
  simp

theorem elf64_rodata_verbatim (code rodata : List UInt8) :
    ((buildElf64 code rodata).toList.drop (120 + code.length)).take rodata.length = rodata := by
  rw [buildElf64_toList]
  unfold buildElf64Bytes
  have hLen : (elf64Header ++ elf64Phdr (codeOffset + code.length + rodata.length).toUInt64 ++ code).length =
      120 + code.length := by
    rw [List.length_append, elf64_prefix_length]
  rw [List.drop_append]
  rw [show 120 + code.length - (elf64Header ++ elf64Phdr (codeOffset + code.length + rodata.length).toUInt64 ++ code).length = 0 by omega]
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq hLen)]
  simp

end LeanOS.X86

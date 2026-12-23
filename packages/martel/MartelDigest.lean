namespace MartelDigest

@[inline] def word (data : ByteArray) (i : Nat) : UInt64 :=
  (data.get! i).toUInt64 ||| ((data.get! (i + 1)).toUInt64 <<< 8) |||
  ((data.get! (i + 2)).toUInt64 <<< 16) ||| ((data.get! (i + 3)).toUInt64 <<< 24) |||
  ((data.get! (i + 4)).toUInt64 <<< 32) ||| ((data.get! (i + 5)).toUInt64 <<< 40) |||
  ((data.get! (i + 6)).toUInt64 <<< 48) ||| ((data.get! (i + 7)).toUInt64 <<< 56)

def words (data : ByteArray) (i : Nat) (h : UInt64) : UInt64 :=
  if i + 8 ≤ data.size then words data (i + 8) (mixHash h (word data i))
  else h
termination_by data.size - i

def ofBytes (data : ByteArray) : String := Id.run do
  let mut h := words data 0 data.size.toUInt64
  for i in [data.size / 8 * 8:data.size] do
    h := mixHash h (data.get! i).toUInt64
  return s!"{data.size}-{h}"

def setRunBit (path : System.FilePath) : IO Unit :=
  IO.setAccessRights path {
    user := { read := true, write := true, execution := true }
    group := { read := true, execution := true }
    other := { read := true, execution := true } }

def ofFile (path : String) : IO String := return ofBytes (← IO.FS.readBinFile path)

def toolchainFiles : List String :=
  ["bin/lean", "bin/.lean-wrapped", "lib/lean/libInit_shared.so", "lib/lean/libleanshared.so",
    "lib/lean/libleanshared_1.so", "lib/lean/libleanshared_2.so"]

def ofToolchain (sysroot : String) : IO String := do
  let mut out := ""
  for f in toolchainFiles do
    let path := s!"{sysroot}/{f}"
    if ← (System.FilePath.mk path).pathExists then
      out := out ++ s!"{f}={← ofFile path};"
  return out

end MartelDigest

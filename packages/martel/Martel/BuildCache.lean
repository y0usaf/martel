import Martel.Compat
import MartelDigest

namespace Martel.BuildCache

open Martel

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def sha256Init : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def sha256CompressBuf (st w0 : Array UInt32) (data : ByteArray) (off : Nat) : Array UInt32 × Array UInt32 := Id.run do
  let mut w := w0
  for i in [0:16] do
    let p := off + 4 * i
    let b0 := (data.get! p).toUInt32
    let b1 := (data.get! (p + 1)).toUInt32
    let b2 := (data.get! (p + 2)).toUInt32
    let b3 := (data.get! (p + 3)).toUInt32
    w := arrSet w i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
  for i in [16:64] do
    let w15 := arrGetD w (i - 15) 0
    let w2 := arrGetD w (i - 2) 0
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := arrSet w i (arrGetD w (i - 16) 0 + s0 + arrGetD w (i - 7) 0 + s1)
  let mut a := arrGetD st 0 0
  let mut b := arrGetD st 1 0
  let mut c := arrGetD st 2 0
  let mut d := arrGetD st 3 0
  let mut e := arrGetD st 4 0
  let mut f := arrGetD st 5 0
  let mut g := arrGetD st 6 0
  let mut h := arrGetD st 7 0
  for i in [0:64] do
    let bigS1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ (u32Not e &&& g)
    let t1 := h + bigS1 + ch + arrGetD sha256K i 0 + arrGetD w i 0
    let bigS0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let mj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := bigS0 + mj
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  let mut st' := st
  st' := arrSet st' 0 (arrGetD st' 0 0 + a)
  st' := arrSet st' 1 (arrGetD st' 1 0 + b)
  st' := arrSet st' 2 (arrGetD st' 2 0 + c)
  st' := arrSet st' 3 (arrGetD st' 3 0 + d)
  st' := arrSet st' 4 (arrGetD st' 4 0 + e)
  st' := arrSet st' 5 (arrGetD st' 5 0 + f)
  st' := arrSet st' 6 (arrGetD st' 6 0 + g)
  st' := arrSet st' 7 (arrGetD st' 7 0 + h)
  return (st', w)

def sha256PaddedTail (data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let full := (n / 64) * 64
  let mut tail := (data.extract full n).push 0x80
  let zeros := if tail.size ≤ 56 then 56 - tail.size else 120 - tail.size
  for _ in [0:zeros] do
    tail := tail.push 0
  let bits := n * 8
  for j in [0:8] do
    tail := tail.push ((bits >>> (8 * (7 - j))) % 256).toUInt8
  return tail

def sha256 (data : ByteArray) : ByteArray := Id.run do
  let mut st : Array UInt32 := Array.mkEmpty 8
  for i in [0:8] do st := st.push (arrGetD sha256Init i 0)
  let mut w : Array UInt32 := arrReplicate 64 0
  for blk in [0:data.size / 64] do
    let (st', w') := sha256CompressBuf st w data (blk * 64)
    st := st'
    w := w'
  let tail := sha256PaddedTail data
  for blk in [0:tail.size / 64] do
    let (st', w') := sha256CompressBuf st w tail (blk * 64)
    st := st'
    w := w'
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:8] do
    let word := arrGetD st i 0
    out := out.push (word >>> 24).toUInt8
    out := out.push (word >>> 16).toUInt8
    out := out.push (word >>> 8).toUInt8
    out := out.push word.toUInt8
  return out

@[inline] def hexNibble (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for i in [0:bs.size] do
    let b := (bs.get! i).toNat
    s := s.push (hexNibble (b / 16))
    s := s.push (hexNibble (b % 16))
  return s

def sha256Hex (data : ByteArray) : String :=
  bytesToHex (sha256 data)

def sha256Str (s : String) : String :=
  sha256Hex s.toUTF8

def strictLeanOptions : Array String := #[
  "warningAsError=true",
  "linter.unusedVariables=true",
  "linter.unusedVariables.funArgs=true",
  "linter.unusedVariables.patternVars=true",
  "linter.unusedVariables.analyzeTactics=true",
  "linter.unusedSectionVars=true",
  "linter.unusedRCasesPattern=true",
  "linter.unusedSimpArgs=true",
  "linter.unnecessarySimpa=true",
  "linter.unnecessaryRwa=true",
  "linter.tactic.unusedName=true",
  "linter.deprecated=true",
  "linter.deprecated.arg=true",
  "linter.deprecated.module=true",
  "linter.deprecated.options=true",
  "linter.deprecated.syntax=true",
  "linter.deprecatedCoercions=true",
  "linter.constructorNameAsVariable=true",
  "linter.suspiciousUnexpanderPatterns=true",
  "linter.ambiguousOpen=true",
  "linter.checkUnivs=true",
  "linter.defProp=true",
  "linter.redundantVisibility=true",
  "linter.omit=true",
  "linter.loopingSimpArgs=true",
  "linter.extra.unnecessarySeqFocus=true",
  "linter.extra.unreachableTactic=true",
  "linter.extra.unusedDecidableInType=true",
  "linter.extra.dupNamespace=true"
]

def strictLeanFlagArgs : Array String := Id.run do
  let mut out : Array String := Array.mkEmpty (strictLeanOptions.size * 2)
  for opt in strictLeanOptions do
    out := out.push "-D"
    out := out.push opt
  return out

def strictFlagsDigest : String :=
  sha256Str (String.intercalate "\n" strictLeanOptions.toList)

def computeModuleHash (leanVersion pkgName modName : String)
    (depPairs : Array (String × String)) (srcBytes : ByteArray) : String := Id.run do
  let sorted := arrStableSort depPairs (fun a b => a.1 < b.1)
  let mut hdr := s!"martel-mod-v1\n{leanVersion}\n{strictFlagsDigest}\n{pkgName}\n{modName}\n"
  for (dm, dh) in sorted do
    hdr := hdr ++ dm ++ "=" ++ dh ++ "\n"
  hdr := hdr ++ "==src==\n"
  let hbytes := hdr.toUTF8
  let mut buf := ByteArray.emptyWithCapacity (hbytes.size + srcBytes.size)
  buf := buf ++ hbytes
  buf := buf ++ srcBytes
  return sha256Hex buf

def computeLirHash (targetName exporterHash : String)
    (rootPairs : Array (String × String)) (withInits : Bool) : String := Id.run do
  let sorted := arrStableSort rootPairs (fun a b => a.1 < b.1)
  let mut s := s!"martel-lir-v1\n{targetName}\n{exporterHash}\n{withInits}\n"
  for (m, h) in sorted do
    s := s ++ m ++ "=" ++ h ++ "\n"
  return sha256Str s

def computeBinHash (targetName compilerHash lirHash : String) : String :=
  sha256Str s!"martel-bin-v1\n{targetName}\n{compilerHash}\n{lirHash}\n"

def parentDirOf (path : String) : Option String :=
  let parts := path.splitOn "/"
  if parts.length ≤ 1 then none
  else
    let pref := parts.take (parts.length - 1)
    let joined := String.intercalate "/" pref
    if strIsEmpty joined then none else some joined

def ensureDir (dir : String) : IO Unit := do
  unless strIsEmpty dir do
    IO.FS.createDirAll dir

def ensureParentDir (path : String) : IO Unit := do
  match parentDirOf path with
  | some d => ensureDir d
  | none => pure ()

def modCachePath (cacheDir modName : String) : String :=
  s!"{cacheDir}/mod/{modName}.hash"

def lirCachePath (cacheDir targetName : String) : String :=
  s!"{cacheDir}/lir/{targetName}.hash"

def binCachePath (cacheDir targetName : String) : String :=
  s!"{cacheDir}/bin/{targetName}.hash"

def fileDigest (path : String) : IO (Option String) := do
  try
    let md ← (System.FilePath.mk path).metadata
    if md.type == .file && md.byteSize > 0 then return some (← MartelDigest.ofFile path)
    return none
  catch _ =>
    return none

def cacheHit (record key file : String) : IO (Option String) := do
  try
    match (← IO.FS.readFile record).trimAscii.toString.splitOn "\n" with
    | [savedKey, savedDigest] =>
      if savedKey != key then return none
      match ← fileDigest file with
      | some d => return if d == savedDigest then some d else none
      | none => return none
    | _ => return none
  catch _ =>
    return none

def writeCacheRecord (record key file : String) : IO String := do
  let some d ← fileDigest file
    | throw (IO.userError s!"{file} is missing or empty after it was built")
  ensureParentDir record
  IO.FS.writeFile record (key ++ "\n" ++ d ++ "\n")
  return d

def removeIfPresent (path : String) : IO Unit := do
  if ← (System.FilePath.mk path).pathExists then
    IO.FS.removeFile path

def fileExistsNonEmpty (path : String) : IO Bool := do
  try
    let md ← (System.FilePath.mk path).metadata
    return md.type == .file && md.byteSize > 0
  catch _ =>
    return false

end Martel.BuildCache

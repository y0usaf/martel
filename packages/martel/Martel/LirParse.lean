import Martel.Compat
import Martel.LirAst

namespace Martel.Lir

structure Src where
  data : ByteArray
  strs : Array String

abbrev Parser := ReaderT Src (EStateM String Nat)

def rdU8 : Parser UInt8 := do
  let s ← read
  let p ← get
  if h : p < s.data.size then
    set (p + 1)
    pure s.data[p]
  else
    throw s!"lir: unexpected eof at {p}"

def rdU16 : Parser UInt16 := do
  let s ← read
  let p ← get
  if p + 2 ≤ s.data.size then
    set (p + 2)
    pure (u16OfBytes s.data[p]! s.data[p + 1]!)
  else
    throw s!"lir: unexpected eof u16 at {p}"

def rdU32 : Parser UInt32 := do
  let s ← read
  let p ← get
  if p + 4 ≤ s.data.size then
    set (p + 4)
    pure (s.data[p]!.toUInt32 ||| (s.data[p + 1]!.toUInt32 <<< 8) ||| (s.data[p + 2]!.toUInt32 <<< 16) |||
      (s.data[p + 3]!.toUInt32 <<< 24))
  else
    throw s!"lir: unexpected eof u32 at {p}"

def rdU64 : Parser UInt64 := do
  let lo ← rdU32
  let hi ← rdU32
  pure (lo.toUInt64 ||| (hi.toUInt64 <<< 32))

def rdStr : Parser String := do
  let id ← rdU32
  let s ← read
  match s.strs[id.toNat]? with
  | some v => pure v
  | none => throw s!"lir: bad str id {id}"

def rdBool : Parser Bool := do
  pure ((← rdU8) != 0)

def rdIrType : Nat → Parser IrType
  | 0 => throw "lir: type nesting exceeds input"
  | f + 1 => do
    match ← rdU8 with
    | 0 => pure .float
    | 1 => pure .uint8
    | 2 => pure .uint16
    | 3 => pure .uint32
    | 4 => pure .uint64
    | 5 => pure .usize
    | 6 => pure .erased
    | 7 => pure .object
    | 8 => pure .tobject
    | 9 => pure .float32
    | 10 => pure .tagged
    | 11 => pure .void
    | 12 => do
      let n ← rdU16
      let mut v : Array IrType := Array.mkEmpty n.toNat
      for _ in [0:n.toNat] do
        v := v.push (← rdIrType f)
      pure (.struct v)
    | 13 => do
      let n ← rdU16
      let mut v : Array IrType := Array.mkEmpty n.toNat
      for _ in [0:n.toNat] do
        v := v.push (← rdIrType f)
      pure (.union v)
    | t => throw s!"lir: bad type tag {t}"

def rdArg : Parser Arg := do
  match ← rdU8 with
  | 0 => pure .erased
  | 1 => pure (.var (← rdU32))
  | t => throw s!"lir: bad arg tag {t}"

def rdArgs : Parser (Array Arg) := do
  let n ← rdU16
  let mut v : Array Arg := Array.mkEmpty n.toNat
  for _ in [0:n.toNat] do
    v := v.push (← rdArg)
  pure v

def rdParams (fuel : Nat) : Parser (Array Param) := do
  let n ← rdU16
  let mut v : Array Param := Array.mkEmpty n.toNat
  for _ in [0:n.toNat] do
    let var ← rdU32
    let borrow ← rdBool
    let ty ← rdIrType fuel
    v := v.push { var, borrow, ty }
  pure v

def rdCtor : Parser CtorInfo := do
  let name ← rdStr
  let cidx ← rdU32
  let size ← rdU16
  let usizeCnt ← rdU16
  let ssize ← rdU16
  pure { name, cidx, size, usizeCnt, ssize }

def rdExpr (fuel : Nat) : Parser Expr := do
  match ← rdU8 with
  | 0 => do
    let info ← rdCtor
    pure (.ctor info (← rdArgs))
  | 1 => do
    let n ← rdU16
    pure (.reset n (← rdU32))
  | 2 => do
    let slot ← rdU32
    let info ← rdCtor
    let updt ← rdBool
    pure (.reuse slot info updt (← rdArgs))
  | 3 => do
    let idx ← rdU16
    pure (.proj idx (← rdU32))
  | 4 => do
    let idx ← rdU16
    pure (.uproj idx (← rdU32))
  | 5 => do
    let n ← rdU16
    let off ← rdU16
    pure (.sproj n off (← rdU32))
  | 6 => do
    let fn ← rdStr
    pure (.fap fn (← rdArgs))
  | 7 => do
    let fn ← rdStr
    pure (.pap fn (← rdArgs))
  | 8 => do
    let fn ← rdU32
    pure (.ap fn (← rdArgs))
  | 9 => do
    let ty ← rdIrType fuel
    pure (.box ty (← rdU32))
  | 10 => pure (.unbox (← rdU32))
  | 11 => do
    let lo ← rdU64
    pure (.litNum lo (← rdU64))
  | 12 => pure (.litStr (← rdStr))
  | 13 => pure (.isShared (← rdU32))
  | t => throw s!"lir: bad expr tag {t}"

def rdBody : Nat → Parser FnBody
  | 0 => throw "lir: body nesting exceeds input"
  | f + 1 => do
    match ← rdU8 with
    | 0 => do
      let var ← rdU32
      let ty ← rdIrType f
      let e ← rdExpr f
      pure (.vdecl var ty e (← rdBody f))
    | 1 => do
      let jp ← rdU32
      let ps ← rdParams f
      let val ← rdBody f
      pure (.jdecl jp ps val (← rdBody f))
    | 2 => do
      let var ← rdU32
      let idx ← rdU16
      let arg ← rdArg
      pure (.set var idx arg (← rdBody f))
    | 3 => do
      let var ← rdU32
      let cidx ← rdU32
      pure (.setTag var cidx (← rdBody f))
    | 4 => do
      let var ← rdU32
      let idx ← rdU16
      let y ← rdU32
      pure (.uset var idx y (← rdBody f))
    | 5 => do
      let var ← rdU32
      let n ← rdU16
      let off ← rdU16
      let y ← rdU32
      let ty ← rdIrType f
      pure (.sset var n off y ty (← rdBody f))
    | 6 => do
      let var ← rdU32
      let n ← rdU32
      let fl ← rdU8
      pure (.inc var n (fl &&& 1 != 0) (fl &&& 2 != 0) (← rdBody f))
    | 7 => do
      let var ← rdU32
      let n ← rdU32
      let fl ← rdU8
      pure (.dec var n (fl &&& 1 != 0) (fl &&& 2 != 0) (← rdBody f))
    | 8 => do
      let var ← rdU32
      pure (.del var (← rdBody f))
    | 9 => do
      let tid ← rdStr
      let var ← rdU32
      let ty ← rdIrType f
      let na ← rdU16
      let mut alts : Array Alt := Array.mkEmpty na.toNat
      for _ in [0:na.toNat] do
        match ← rdU8 with
        | 0 => do
          let info ← rdCtor
          alts := alts.push (.ctor info (← rdBody f))
        | 1 => alts := alts.push (.dflt (← rdBody f))
        | t => throw s!"lir: bad alt tag {t}"
      pure (.case tid var ty alts)
    | 10 => pure (.ret (← rdArg))
    | 11 => do
      let jp ← rdU32
      pure (.jmp jp (← rdArgs))
    | 12 => pure .unreachable
    | t => throw s!"lir: bad body tag {t}"

def rdDecl (fuel : Nat) : Parser Decl := do
  match ← rdU8 with
  | 0 => do
    let name ← rdStr
    let ps ← rdParams fuel
    let ret ← rdIrType fuel
    pure (.fdecl name ps ret (← rdBody fuel))
  | 1 => do
    let name ← rdStr
    let ps ← rdParams fuel
    pure (.extern name ps (← rdIrType fuel))
  | k => throw s!"lir: bad decl kind {k}"

def initMagic : ByteArray := "INIT".toUTF8

def rdModuleTail (isV2 : Bool) (fuel : Nat) : Parser Module := do
  let ne ← rdU32
  let mut entries : Array String := Array.mkEmpty ne.toNat
  for _ in [0:ne.toNat] do
    entries := entries.push (← rdStr)
  let mut inits : Array String := #[]
  if isV2 then
    let ni ← rdU32
    inits := Array.mkEmpty ni.toNat
    for _ in [0:ni.toNat] do
      inits := inits.push (← rdStr)
  let nd ← rdU32
  let mut decls : Array Decl := Array.mkEmpty nd.toNat
  for _ in [0:nd.toNat] do
    decls := decls.push (← rdDecl fuel)
  let s ← read
  let p ← get
  if !isV2 && p < s.data.size then
    if p + 8 > s.data.size || !baEq (s.data.extract p (p + 4)) initMagic then
      throw "lir: unexpected trailing section"
    set (p + 4)
    let ni ← rdU32
    for _ in [0:ni.toNat] do
      inits := inits.push (← rdStr)
  pure { entries, decls, inits }

def rdStrings (data : ByteArray) : EStateM String Nat (Array String) := do
  let n ← (rdU32 : Parser UInt32).run { data, strs := #[] }
  let mut out : Array String := Array.mkEmpty n.toNat
  for _ in [0:n.toNat] do
    let len ← (rdU32 : Parser UInt32).run { data, strs := #[] }
    let p ← get
    if p + len.toNat > data.size then
      throw "lir: string out of bounds"
    match String.fromUTF8? (data.extract p (p + len.toNat)) with
    | some s =>
      out := out.push s
      set (p + len.toNat)
    | none => throw "lir: bad utf8"
  pure out

def lirMagic : ByteArray := "LIR1".toUTF8
def lirMagic2 : ByteArray := "LIR2".toUTF8

def readStringPool (data : ByteArray) : Except String (Array String × Nat) :=
  if data.size < 8 || (!baEq (data.extract 0 4) lirMagic && !baEq (data.extract 0 4) lirMagic2) then
    .error "lir: invalid magic (expected LIR1 or LIR2)"
  else
  match (rdStrings data).run 4 with
  | .error e _ => .error e
  | .ok strs p => .ok (strs, p)

def u32Bytes (v : UInt32) : ByteArray :=
  ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

def appendInitSection (data : ByteArray) (ids : Array UInt32) : ByteArray :=
  ids.foldl (fun b i => b ++ u32Bytes i) (data ++ initMagic ++ u32Bytes ids.size.toUInt32)

def decodeLir (data : ByteArray) : Except String Module := do
  if data.size < 8 then
    throw "lir: invalid magic (expected LIR1 or LIR2)"
  let hdr := data.extract 0 4
  let isV2 ←
    if baEq hdr lirMagic then pure false
    else if baEq hdr lirMagic2 then pure true
    else throw "lir: invalid magic (expected LIR1 or LIR2)"
  match (rdStrings data).run 4 with
  | .error e _ => throw e
  | .ok strs p =>
    match ((rdModuleTail isV2 data.size).run { data, strs }).run p with
    | .error e _ => throw e
    | .ok m _ => pure m

end Martel.Lir

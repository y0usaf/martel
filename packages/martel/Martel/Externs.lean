import Martel.Builder
import Martel.RtIo
import Martel.RtExt

namespace Martel.LeanIr

open Martel.Ir Bld

inductive RtFn where
  | natAdd
  | natSub
  | natMul
  | natDiv
  | natMod
  | natPow
  | natLand
  | natLor
  | natXor
  | natShl
  | natShr
  | natEq
  | natLe
  | natLt
  | intOfNat
  | intNegSucc
  | natLog2
  | intAdd
  | intSub
  | intMul
  | intEdiv
  | intEmod
  | intNeg
  | intNatAbs
  | intEq
  | intLe
  | intLt
  | uintOfNat
  | uint64ToNat
  | usizeRepr
  | strAppend
  | strPush
  | strEq
  | strLt
  | strOfList
  | strToList
  | strOfByteArray
  | strExtract
  | strDecodeChar
  | strNext
  | strSet
  | strMemcmp
  | baEmpty
  | baMk
  | baCopySlice
  | baValidateUtf8
  | arrEmpty
  | arrMk
  | arrToList
  | arrPush
  | arrPop
  | arrSwap
  | stMkRef
  | stRefGet
  | stRefSwap
  | panicCore
  | dbgSleep
  | ioGetStdin
  | ioGetStdout
  | ioGetStderr
  | ioHandleMk
  | ioHandleRead
  | ioHandleWrite
  | ioHandlePutstr
  | ioHandleFlush
  | ioCreateDir
  | ioRemoveFile
  | ioRename
  | ioChmod
  | ioRealPath
  | ioCurrentDir
  | ioAppPath
  | ioGetEnv
  | ioMonoMs
  | ioMonoNs
  | ioMetadata
  | ioSymlinkMetadata
  | ioReadDir
  | ioProcessSpawn
  | ioChildWait
  | ioChildKill
  | ioChildTakeStdin
  | ioAsTask
  | ioTaskGet
  | ioTaskState
  | arrUset
  | arrSetBang
  | mkArray
  | baPush
  | taskPure
  | taskMap
  | taskBind
  | mapTask
  | promiseNew
  | promiseResolve
  | setStdin
  | setStdout
  | setStderr
  | randomBytes
  | strHash
  | strIsValidPos
  | nameEq
  | natGcd
  | regionRead
  deriving BEq, Inhabited

def RtFn.id (f : RtFn) (rt : RtIds) : UInt32 :=
  match f with
  | .natAdd => rt.natAdd
  | .natSub => rt.natSub
  | .natMul => rt.natMul
  | .natDiv => rt.natDiv
  | .natMod => rt.natMod
  | .natPow => rt.natPow
  | .natLand => rt.natLand
  | .natLor => rt.natLor
  | .natXor => rt.natXor
  | .natShl => rt.natShl
  | .natShr => rt.natShr
  | .natEq => rt.natEq
  | .natLe => rt.natLe
  | .natLt => rt.natLt
  | .intOfNat => rt.intOfNat
  | .intNegSucc => rt.intNegSucc
  | .natLog2 => rt.natLog2
  | .intAdd => rt.intAdd
  | .intSub => rt.intSub
  | .intMul => rt.intMul
  | .intEdiv => rt.intEdiv
  | .intEmod => rt.intEmod
  | .intNeg => rt.intNeg
  | .intNatAbs => rt.intNatAbs
  | .intEq => rt.intEq
  | .intLe => rt.intLe
  | .intLt => rt.intLt
  | .uintOfNat => rt.uintOfNat
  | .uint64ToNat => rt.uint64ToNat
  | .usizeRepr => rt.usizeRepr
  | .strAppend => rt.strAppend
  | .strPush => rt.strPush
  | .strEq => rt.strEq
  | .strLt => rt.strLt
  | .strOfList => rt.strOfList
  | .strToList => rt.strToList
  | .strOfByteArray => rt.strOfByteArray
  | .strExtract => rt.strExtract
  | .strDecodeChar => rt.strDecodeChar
  | .strNext => rt.strNext
  | .strSet => rt.strSet
  | .strMemcmp => rt.strMemcmp
  | .baEmpty => rt.baEmpty
  | .baMk => rt.baMk
  | .baCopySlice => rt.baCopySlice
  | .baValidateUtf8 => rt.baValidateUtf8
  | .arrEmpty => rt.arrEmpty
  | .arrMk => rt.arrMk
  | .arrToList => rt.arrToList
  | .arrPush => rt.arrPush
  | .arrPop => rt.arrPop
  | .arrSwap => rt.arrSwap
  | .stMkRef => rt.stMkRef
  | .stRefGet => rt.stRefGet
  | .stRefSwap => rt.stRefSwap
  | .panicCore => rt.panicCore
  | .dbgSleep => rt.dbgSleep
  | .ioGetStdin => rt.ioGetStdin
  | .ioGetStdout => rt.ioGetStdout
  | .ioGetStderr => rt.ioGetStderr
  | .ioHandleMk => rt.ioHandleMk
  | .ioHandleRead => rt.ioHandleRead
  | .ioHandleWrite => rt.ioHandleWrite
  | .ioHandlePutstr => rt.ioHandlePutstr
  | .ioHandleFlush => rt.ioHandleFlush
  | .ioCreateDir => rt.ioCreateDir
  | .ioRemoveFile => rt.ioRemoveFile
  | .ioRename => rt.ioRename
  | .ioChmod => rt.ioChmod
  | .ioRealPath => rt.ioRealPath
  | .ioCurrentDir => rt.ioCurrentDir
  | .ioAppPath => rt.ioAppPath
  | .ioGetEnv => rt.ioGetEnv
  | .ioMonoMs => rt.ioMonoMs
  | .ioMonoNs => rt.ioMonoNs
  | .ioMetadata => rt.ioMetadata
  | .ioSymlinkMetadata => rt.ioSymlinkMetadata
  | .ioReadDir => rt.ioReadDir
  | .ioProcessSpawn => rt.ioProcessSpawn
  | .ioChildWait => rt.ioChildWait
  | .ioChildKill => rt.ioChildKill
  | .ioChildTakeStdin => rt.ioChildTakeStdin
  | .ioAsTask => rt.ioAsTask
  | .ioTaskGet => rt.ioTaskGet
  | .ioTaskState => rt.ioTaskState
  | .arrUset => rt.arrUset
  | .arrSetBang => rt.arrSetBang
  | .mkArray => rt.mkArray
  | .baPush => rt.baPush
  | .taskPure => rt.taskPure
  | .taskMap => rt.taskMap
  | .taskBind => rt.taskBind
  | .mapTask => rt.mapTask
  | .promiseNew => rt.promiseNew
  | .promiseResolve => rt.promiseResolve
  | .setStdin => rt.setStdin
  | .setStdout => rt.setStdout
  | .setStderr => rt.setStderr
  | .randomBytes => rt.randomBytes
  | .strHash => rt.strHash
  | .strIsValidPos => rt.strIsValidPos
  | .nameEq => rt.nameEq
  | .natGcd => rt.natGcd
  | .regionRead => rt.regionRead

inductive SpecialExtern where
  | strGetUtf8Byte
  | strPosAtEnd
  | strToUtf8
  | baUget
  | baUgetWord
  | baGet
  | baGetBang
  | arrUget (inc : Bool)
  | arrGet (inc : Bool)
  | arrGetBang (inc : Bool)
  | arrFset
  | fop (op : IBinOp)
  | u64ToFloat
  | incRet (i : Nat)
  | getTid
  | initializing
  | stub (name : String)
  | strConst (v : String)
  | exprData
  | exprMkData
  | exprMkAppData
  | levelMkData
  | profileit
  | markPersistent
  | refTake
  | refPut
  | strCompare
  | optGetOrBlock
  | mixHash
  deriving BEq, Inhabited

inductive PosixOp where
  | sys (nr : Int) (zeros : Nat) (narrow : Bool)
  | dynamic
  | signal
  | findByte
  | load (kind : LoadKind)
  | store (kind : StoreKind)
  deriving Inhabited

inductive ExternKind where
  | rtCall (f : RtFn) (args : Array Nat)
  | const (v : Int)
  | identity (i : Nat)
  | childPid
  | uintOfNat (bits : Nat)
  | uintToNat (bits : Nat)
  | uintMask (bits : Nat)
  | uintBin (op : IBinOp) (bits : Nat)
  | uintDiv (bits : Nat)
  | uintMod (bits : Nat)
  | uintShift (right : Bool) (bits : Nat)
  | uintCmp (op : CmpOp) (bits : Nat)
  | fieldLoad (arg : Nat) (off : Int) (sub1 boxNat : Bool)
  | special (sp : SpecialExtern)
  | posix (op : PosixOp)
  deriving Inhabited

structure ExternDesc where
  name : String
  minArity : Nat
  kind : ExternKind
  deriving Inhabited

inductive NativeOverrideKind where
  | ioReadBinFile
  | ttyTermCols
  | ttyPollWinch
  | ttyReadByte
  deriving BEq, Inhabited

structure NativeOverrideDesc where
  name : String
  arity : Nat
  kind : NativeOverrideKind
  needsWinch : Bool
  deriving Inhabited

def defaultNativeOverrides : Array NativeOverrideDesc := #[
  { name := "IO.FS.readBinFile", arity := 2, kind := .ioReadBinFile, needsWinch := false }
]

def parseNativeOverride (spec : String) : Except String NativeOverrideDesc :=
  match spec.splitOn "=" with
  | [sym, kindStr] =>
    if strIsEmpty sym then .error s!"invalid override (empty symbol): {spec}"
    else
      match kindStr with
      | "io.readBinFile" => .ok { name := sym, arity := 2, kind := .ioReadBinFile, needsWinch := false }
      | "tty.termCols" => .ok { name := sym, arity := 1, kind := .ttyTermCols, needsWinch := false }
      | "tty.pollWinch" => .ok { name := sym, arity := 1, kind := .ttyPollWinch, needsWinch := true }
      | "tty.readByte" => .ok { name := sym, arity := 1, kind := .ttyReadByte, needsWinch := true }
      | _ => .error s!"unknown override kind: {kindStr}"
  | _ => .error s!"invalid override (expected sym=kind): {spec}"

def lookupNativeOverrideGo (overrides : Array NativeOverrideDesc) (name : String) (arity i : Nat) :
    Nat → Option NativeOverrideDesc
  | 0 => none
  | f + 1 =>
    let d := arrGetD overrides i default
    if d.name == name && d.arity == arity then some d
    else lookupNativeOverrideGo overrides name arity (i + 1) f

def lookupNativeOverride (overrides : Array NativeOverrideDesc) (name : String) (arity : Nat) :
    Option NativeOverrideDesc :=
  lookupNativeOverrideGo overrides name arity 0 overrides.size

def buildNativeOverride (kind : NativeOverrideKind) (rt : RtIds) : IrFunc :=
  match kind with
  | .ioReadBinFile =>
    mkFn .i64 do
      let p0 ← allocI64
      let p1 ← allocI64
      let r ← call rt.ioReadBinFileFast #[p0]
      ret r
      pure #[(p0, .i64), (p1, .i64)]
  | .ttyTermCols => buildTtyTermCols rt
  | .ttyPollWinch => buildTtyPollWinch rt
  | .ttyReadByte => buildTtyReadByte rt

def externTable : Array ExternDesc := #[
  { name := "Array.emptyWithCapacity", minArity := 2, kind := .rtCall .arrEmpty #[1] },
  { name := "Array.get!Internal", minArity := 4, kind := .special (.arrGetBang true) },
  { name := "Array.get!InternalBorrowed", minArity := 4, kind := .special (.arrGetBang false) },
  { name := "Array.getInternal", minArity := 3, kind := .special (.arrGet true) },
  { name := "Array.getInternalBorrowed", minArity := 3, kind := .special (.arrGet false) },
  { name := "Array.mk", minArity := 2, kind := .rtCall .arrMk #[1] },
  { name := "Array.mkEmpty", minArity := 2, kind := .rtCall .arrEmpty #[1] },
  { name := "Array.pop", minArity := 2, kind := .rtCall .arrPop #[1] },
  { name := "Array.push", minArity := 3, kind := .rtCall .arrPush #[1, 2] },
  { name := "Array.size", minArity := 2, kind := .fieldLoad 1 8 false true },
  { name := "Array.swap", minArity := 4, kind := .rtCall .arrSwap #[1, 2, 3] },
  { name := "Array.toList", minArity := 2, kind := .rtCall .arrToList #[1] },
  { name := "Array.uget", minArity := 3, kind := .special (.arrUget true) },
  { name := "Array.ugetBorrowed", minArity := 3, kind := .special (.arrUget false) },
  { name := "Array.usize", minArity := 2, kind := .fieldLoad 1 8 false false },
  { name := "BaseIO.asTask", minArity := 2, kind := .rtCall .ioAsTask #[1] },
  { name := "ByteArray.copySlice", minArity := 6, kind := .rtCall .baCopySlice #[0, 1, 2, 3, 4, 5] },
  { name := "ByteArray.emptyWithCapacity", minArity := 1, kind := .rtCall .baEmpty #[0] },
  { name := "ByteArray.get", minArity := 2, kind := .special .baGet },
  { name := "ByteArray.get!", minArity := 2, kind := .special .baGetBang },
  { name := "ByteArray.mk", minArity := 1, kind := .rtCall .baMk #[0] },
  { name := "ByteArray.size", minArity := 1, kind := .fieldLoad 0 8 false true },
  { name := "ByteArray.uget", minArity := 2, kind := .special .baUget },
  { name := "ByteArray.ugetUInt64LE", minArity := 2, kind := .special .baUgetWord },
  { name := "ByteArray.usize", minArity := 1, kind := .fieldLoad 0 8 false false },
  { name := "ByteArray.validateUTF8", minArity := 1, kind := .rtCall .baValidateUtf8 #[0] },
  { name := "Char.ofNatAux", minArity := 1, kind := .uintOfNat 32 },
  { name := "IO.FS.Handle.flush", minArity := 1, kind := .rtCall .ioHandleFlush #[0] },
  { name := "IO.FS.Handle.mk", minArity := 2, kind := .rtCall .ioHandleMk #[0, 1] },
  { name := "IO.FS.Handle.putStr", minArity := 2, kind := .rtCall .ioHandlePutstr #[0, 1] },
  { name := "IO.FS.Handle.read", minArity := 2, kind := .rtCall .ioHandleRead #[0, 1] },
  { name := "IO.FS.Handle.write", minArity := 2, kind := .rtCall .ioHandleWrite #[0, 1] },
  { name := "IO.FS.createDir", minArity := 1, kind := .rtCall .ioCreateDir #[0] },
  { name := "IO.FS.realPath", minArity := 1, kind := .rtCall .ioRealPath #[0] },
  { name := "IO.FS.removeFile", minArity := 1, kind := .rtCall .ioRemoveFile #[0] },
  { name := "IO.FS.rename", minArity := 2, kind := .rtCall .ioRename #[0, 1] },
  { name := "IO.Prim.setAccessRights", minArity := 2, kind := .rtCall .ioChmod #[0, 1] },
  { name := "Posix.dup2", minArity := 2, kind := .posix (.sys 33 0 true) },
  { name := "Posix.fcntl", minArity := 3, kind := .posix (.sys 72 0 true) },
  { name := "Posix.close", minArity := 1, kind := .posix (.sys 3 0 true) },
  { name := "Posix.lseek", minArity := 3, kind := .posix (.sys 8 0 false) },
  { name := "Posix.fork", minArity := 0, kind := .posix (.sys 57 0 true) },
  { name := "Posix.pipe2", minArity := 2, kind := .posix (.sys 293 0 true) },
  { name := "Posix.waitpid", minArity := 3, kind := .posix (.sys 61 1 true) },
  { name := "Posix.syscall", minArity := 2, kind := .posix (.dynamic) },
  { name := "Posix.syscall6", minArity := 7, kind := .posix (.dynamic) },
  { name := "Posix.signal", minArity := 2, kind := .posix (.signal) },
  { name := "Posix.mmap", minArity := 6, kind := .posix (.sys 9 0 false) },
  { name := "Posix.munmap", minArity := 2, kind := .posix (.sys 11 0 true) },
  { name := "Posix.read", minArity := 3, kind := .posix (.sys 0 0 false) },
  { name := "Posix.write", minArity := 3, kind := .posix (.sys 1 0 false) },
  { name := "Posix.memrchr", minArity := 3, kind := .posix (.findByte) },
  { name := "Posix.load8", minArity := 1, kind := .posix (.load .u8) },
  { name := "Posix.load16", minArity := 1, kind := .posix (.load .u16) },
  { name := "Posix.load32", minArity := 1, kind := .posix (.load .u32) },
  { name := "Posix.load64", minArity := 1, kind := .posix (.load .i64) },
  { name := "Posix.store8", minArity := 2, kind := .posix (.store .u8) },
  { name := "Posix.store16", minArity := 2, kind := .posix (.store .u16) },
  { name := "Posix.store32", minArity := 2, kind := .posix (.store .u32) },
  { name := "Posix.store64", minArity := 2, kind := .posix (.store .i64) },
  { name := "Posix.memfd", minArity := 2, kind := .posix (.sys 319 0 true) },
  { name := "IO.Process.Child.pid", minArity := 2, kind := .childPid },
  { name := "IO.Process.Child.kill", minArity := 2, kind := .rtCall .ioChildKill #[1] },
  { name := "IO.Process.Child.takeStdin", minArity := 2, kind := .rtCall .ioChildTakeStdin #[1] },
  { name := "IO.Process.Child.wait", minArity := 2, kind := .rtCall .ioChildWait #[1] },
  { name := "IO.Process.spawn", minArity := 1, kind := .rtCall .ioProcessSpawn #[0] },
  { name := "IO.appPath", minArity := 0, kind := .rtCall .ioAppPath #[] },
  { name := "IO.currentDir", minArity := 0, kind := .rtCall .ioCurrentDir #[] },
  { name := "IO.getEnv", minArity := 1, kind := .rtCall .ioGetEnv #[0] },
  { name := "IO.getStderr", minArity := 0, kind := .rtCall .ioGetStderr #[] },
  { name := "IO.getStdin", minArity := 0, kind := .rtCall .ioGetStdin #[] },
  { name := "IO.getStdout", minArity := 0, kind := .rtCall .ioGetStdout #[] },
  { name := "IO.getTaskState", minArity := 2, kind := .rtCall .ioTaskState #[1] },
  { name := "IO.monoMsNow", minArity := 0, kind := .rtCall .ioMonoMs #[] },
  { name := "IO.monoNanosNow", minArity := 0, kind := .rtCall .ioMonoNs #[] },
  { name := "IO.wait", minArity := 2, kind := .rtCall .ioTaskGet #[1] },
  { name := "Int.add", minArity := 2, kind := .rtCall .intAdd #[0, 1] },
  { name := "Int.decEq", minArity := 2, kind := .rtCall .intEq #[0, 1] },
  { name := "Int.decLe", minArity := 2, kind := .rtCall .intLe #[0, 1] },
  { name := "Int.decLt", minArity := 2, kind := .rtCall .intLt #[0, 1] },
  { name := "Int.ediv", minArity := 2, kind := .rtCall .intEdiv #[0, 1] },
  { name := "Int.emod", minArity := 2, kind := .rtCall .intEmod #[0, 1] },
  { name := "Int.mul", minArity := 2, kind := .rtCall .intMul #[0, 1] },
  { name := "Int.natAbs", minArity := 1, kind := .rtCall .intNatAbs #[0] },
  { name := "Int.neg", minArity := 1, kind := .rtCall .intNeg #[0] },
  { name := "Int.negSucc", minArity := 1, kind := .rtCall .intNegSucc #[0] },
  { name := "Int.ofNat", minArity := 1, kind := .rtCall .intOfNat #[0] },
  { name := "Int.sub", minArity := 2, kind := .rtCall .intSub #[0, 1] },
  { name := "Nat.add", minArity := 2, kind := .rtCall .natAdd #[0, 1] },
  { name := "Nat.beq", minArity := 2, kind := .rtCall .natEq #[0, 1] },
  { name := "Nat.ble", minArity := 2, kind := .rtCall .natLe #[0, 1] },
  { name := "Nat.decEq", minArity := 2, kind := .rtCall .natEq #[0, 1] },
  { name := "Nat.decLe", minArity := 2, kind := .rtCall .natLe #[0, 1] },
  { name := "Nat.decLt", minArity := 2, kind := .rtCall .natLt #[0, 1] },
  { name := "Nat.div", minArity := 2, kind := .rtCall .natDiv #[0, 1] },
  { name := "Nat.land", minArity := 2, kind := .rtCall .natLand #[0, 1] },
  { name := "Nat.log2", minArity := 1, kind := .rtCall .natLog2 #[0] },
  { name := "Nat.lor", minArity := 2, kind := .rtCall .natLor #[0, 1] },
  { name := "Nat.mod", minArity := 2, kind := .rtCall .natMod #[0, 1] },
  { name := "Nat.mul", minArity := 2, kind := .rtCall .natMul #[0, 1] },
  { name := "Nat.pow", minArity := 2, kind := .rtCall .natPow #[0, 1] },
  { name := "Nat.shiftLeft", minArity := 2, kind := .rtCall .natShl #[0, 1] },
  { name := "Nat.shiftRight", minArity := 2, kind := .rtCall .natShr #[0, 1] },
  { name := "Nat.sub", minArity := 2, kind := .rtCall .natSub #[0, 1] },
  { name := "Nat.xor", minArity := 2, kind := .rtCall .natXor #[0, 1] },
  { name := "ST.Prim.Ref.get", minArity := 3, kind := .rtCall .stRefGet #[2] },
  { name := "ST.Prim.Ref.swap", minArity := 4, kind := .rtCall .stRefSwap #[2, 3] },
  { name := "ST.Prim.mkRef", minArity := 3, kind := .rtCall .stMkRef #[2] },
  { name := "String.Internal.append", minArity := 2, kind := .rtCall .strAppend #[0, 1] },
  { name := "String.Pos.Raw.atEnd", minArity := 2, kind := .special .strPosAtEnd },
  { name := "String.Pos.Raw.extract", minArity := 3, kind := .rtCall .strExtract #[0, 1, 2] },
  { name := "String.Pos.Raw.get", minArity := 2, kind := .rtCall .strDecodeChar #[0, 1] },
  { name := "String.Pos.Raw.next", minArity := 2, kind := .rtCall .strNext #[0, 1] },
  { name := "String.Pos.Raw.set", minArity := 3, kind := .rtCall .strSet #[0, 1, 2] },
  { name := "String.Pos.next", minArity := 2, kind := .rtCall .strNext #[0, 1] },
  { name := "String.Pos.set", minArity := 3, kind := .rtCall .strSet #[0, 1, 2] },
  { name := "String.Slice.Pattern.Internal.memcmpStr", minArity := 5, kind := .rtCall .strMemcmp #[0, 1, 2, 3, 4] },
  { name := "String.append", minArity := 2, kind := .rtCall .strAppend #[0, 1] },
  { name := "String.decEq", minArity := 2, kind := .rtCall .strEq #[0, 1] },
  { name := "String.decidableLT", minArity := 2, kind := .rtCall .strLt #[0, 1] },
  { name := "String.decodeChar", minArity := 2, kind := .rtCall .strDecodeChar #[0, 1] },
  { name := "String.extract", minArity := 3, kind := .rtCall .strExtract #[0, 1, 2] },
  { name := "String.getUTF8Byte", minArity := 2, kind := .special .strGetUtf8Byte },
  { name := "String.length", minArity := 1, kind := .fieldLoad 0 24 false true },
  { name := "String.ofByteArray", minArity := 1, kind := .rtCall .strOfByteArray #[0] },
  { name := "String.ofList", minArity := 1, kind := .rtCall .strOfList #[0] },
  { name := "String.push", minArity := 2, kind := .rtCall .strPush #[0, 1] },
  { name := "String.toList", minArity := 1, kind := .rtCall .strToList #[0] },
  { name := "String.toUTF8", minArity := 1, kind := .special .strToUtf8 },
  { name := "String.utf8ByteSize", minArity := 1, kind := .fieldLoad 0 8 true true },
  { name := "System.FilePath.metadata", minArity := 1, kind := .rtCall .ioMetadata #[0] },
  { name := "System.FilePath.readDir", minArity := 1, kind := .rtCall .ioReadDir #[0] },
  { name := "System.FilePath.symlinkMetadata", minArity := 1, kind := .rtCall .ioSymlinkMetadata #[0] },
  { name := "System.Platform.getIsWindows", minArity := 0, kind := .const 0 },
  { name := "System.Platform.getNumBits", minArity := 0, kind := .const 129 },
  { name := "Task.get", minArity := 2, kind := .rtCall .ioTaskGet #[1] },
  { name := "UInt16.decEq", minArity := 2, kind := .uintCmp .eq 64 },
  { name := "UInt16.decLe", minArity := 2, kind := .uintCmp .ule 64 },
  { name := "UInt16.decLt", minArity := 2, kind := .uintCmp .ult 64 },
  { name := "UInt16.ofNat", minArity := 1, kind := .uintOfNat 16 },
  { name := "UInt16.toNat", minArity := 1, kind := .uintToNat 16 },
  { name := "UInt32.add", minArity := 2, kind := .uintBin .add 32 },
  { name := "UInt32.decEq", minArity := 2, kind := .uintCmp .eq 32 },
  { name := "UInt32.decLe", minArity := 2, kind := .uintCmp .ule 32 },
  { name := "UInt32.decLt", minArity := 2, kind := .uintCmp .ult 32 },
  { name := "UInt32.div", minArity := 2, kind := .uintDiv 32 },
  { name := "UInt32.land", minArity := 2, kind := .uintBin .and 64 },
  { name := "UInt32.lor", minArity := 2, kind := .uintBin .or 64 },
  { name := "UInt32.mod", minArity := 2, kind := .uintMod 32 },
  { name := "UInt32.mul", minArity := 2, kind := .uintBin .mul 32 },
  { name := "UInt32.ofBitVec", minArity := 1, kind := .uintOfNat 32 },
  { name := "UInt32.ofNat", minArity := 1, kind := .uintOfNat 32 },
  { name := "UInt32.shiftLeft", minArity := 2, kind := .uintShift false 32 },
  { name := "UInt32.shiftRight", minArity := 2, kind := .uintShift true 32 },
  { name := "UInt32.sub", minArity := 2, kind := .uintBin .sub 32 },
  { name := "UInt32.toNat", minArity := 1, kind := .uintToNat 32 },
  { name := "UInt32.toUInt64", minArity := 1, kind := .uintMask 32 },
  { name := "UInt32.toUInt8", minArity := 1, kind := .uintMask 8 },
  { name := "UInt32.toUSize", minArity := 1, kind := .uintMask 32 },
  { name := "UInt32.xor", minArity := 2, kind := .uintBin .xor 64 },
  { name := "UInt64.add", minArity := 2, kind := .uintBin .add 64 },
  { name := "UInt64.decEq", minArity := 2, kind := .uintCmp .eq 64 },
  { name := "UInt64.decLe", minArity := 2, kind := .uintCmp .ule 64 },
  { name := "UInt64.decLt", minArity := 2, kind := .uintCmp .ult 64 },
  { name := "UInt64.div", minArity := 2, kind := .uintDiv 64 },
  { name := "UInt64.land", minArity := 2, kind := .uintBin .and 64 },
  { name := "UInt64.lor", minArity := 2, kind := .uintBin .or 64 },
  { name := "UInt64.mod", minArity := 2, kind := .uintMod 64 },
  { name := "UInt64.mul", minArity := 2, kind := .uintBin .mul 64 },
  { name := "UInt64.ofNat", minArity := 1, kind := .rtCall .uintOfNat #[0] },
  { name := "UInt64.repr", minArity := 1, kind := .rtCall .usizeRepr #[0] },
  { name := "UInt64.shiftLeft", minArity := 2, kind := .uintShift false 64 },
  { name := "UInt64.shiftRight", minArity := 2, kind := .uintShift true 64 },
  { name := "UInt64.sub", minArity := 2, kind := .uintBin .sub 64 },
  { name := "UInt64.toNat", minArity := 1, kind := .rtCall .uint64ToNat #[0] },
  { name := "UInt64.toUInt32", minArity := 1, kind := .uintMask 32 },
  { name := "UInt64.toUInt8", minArity := 1, kind := .uintMask 8 },
  { name := "UInt64.toUSize", minArity := 1, kind := .identity 0 },
  { name := "UInt64.xor", minArity := 2, kind := .uintBin .xor 64 },
  { name := "UInt8.add", minArity := 2, kind := .uintBin .add 8 },
  { name := "UInt8.decEq", minArity := 2, kind := .uintCmp .eq 8 },
  { name := "UInt8.decLe", minArity := 2, kind := .uintCmp .ule 8 },
  { name := "UInt8.decLt", minArity := 2, kind := .uintCmp .ult 8 },
  { name := "UInt8.div", minArity := 2, kind := .uintDiv 8 },
  { name := "UInt8.land", minArity := 2, kind := .uintBin .and 64 },
  { name := "UInt8.lor", minArity := 2, kind := .uintBin .or 64 },
  { name := "UInt8.mod", minArity := 2, kind := .uintMod 8 },
  { name := "UInt8.mul", minArity := 2, kind := .uintBin .mul 8 },
  { name := "UInt8.ofNat", minArity := 1, kind := .uintOfNat 8 },
  { name := "UInt8.ofNatTruncate", minArity := 1, kind := .uintOfNat 8 },
  { name := "UInt8.shiftLeft", minArity := 2, kind := .uintShift false 8 },
  { name := "UInt8.shiftRight", minArity := 2, kind := .uintShift true 8 },
  { name := "UInt8.sub", minArity := 2, kind := .uintBin .sub 8 },
  { name := "UInt8.toNat", minArity := 1, kind := .uintToNat 8 },
  { name := "UInt8.toUInt32", minArity := 1, kind := .uintMask 8 },
  { name := "UInt8.toUInt64", minArity := 1, kind := .uintMask 8 },
  { name := "UInt8.toUSize", minArity := 1, kind := .uintMask 8 },
  { name := "UInt8.xor", minArity := 2, kind := .uintBin .xor 64 },
  { name := "USize.add", minArity := 2, kind := .uintBin .add 64 },
  { name := "USize.decEq", minArity := 2, kind := .uintCmp .eq 64 },
  { name := "USize.decLe", minArity := 2, kind := .uintCmp .ule 64 },
  { name := "USize.decLt", minArity := 2, kind := .uintCmp .ult 64 },
  { name := "USize.div", minArity := 2, kind := .uintDiv 64 },
  { name := "USize.land", minArity := 2, kind := .uintBin .and 64 },
  { name := "USize.lor", minArity := 2, kind := .uintBin .or 64 },
  { name := "USize.mod", minArity := 2, kind := .uintMod 64 },
  { name := "USize.mul", minArity := 2, kind := .uintBin .mul 64 },
  { name := "USize.ofNat", minArity := 1, kind := .rtCall .uintOfNat #[0] },
  { name := "USize.ofNatLT", minArity := 1, kind := .rtCall .uintOfNat #[0] },
  { name := "USize.repr", minArity := 1, kind := .rtCall .usizeRepr #[0] },
  { name := "USize.shiftLeft", minArity := 2, kind := .uintShift false 64 },
  { name := "USize.shiftRight", minArity := 2, kind := .uintShift true 64 },
  { name := "USize.sub", minArity := 2, kind := .uintBin .sub 64 },
  { name := "USize.toNat", minArity := 1, kind := .rtCall .uint64ToNat #[0] },
  { name := "USize.toUInt32", minArity := 1, kind := .uintMask 32 },
  { name := "USize.toUInt64", minArity := 1, kind := .identity 0 },
  { name := "USize.toUInt8", minArity := 1, kind := .uintMask 8 },
  { name := "USize.xor", minArity := 2, kind := .uintBin .xor 64 },
  { name := "dbgSleep", minArity := 3, kind := .rtCall .dbgSleep #[1, 2] },
  { name := "panicCore", minArity := 3, kind := .rtCall .panicCore #[1, 2] },
  { name := "Array.propagateMark", minArity := 4, kind := .identity 3 },
  { name := "Array.replicate", minArity := 3, kind := .rtCall .mkArray #[1, 2] },
  { name := "Array.set", minArity := 4, kind := .special .arrFset },
  { name := "Array.set!", minArity := 4, kind := .rtCall .arrSetBang #[1, 2, 3] },
  { name := "Array.uset", minArity := 4, kind := .rtCall .arrUset #[1, 2, 3] },
  { name := "BaseIO.mapTask", minArity := 4, kind := .rtCall .mapTask #[2, 3] },
  { name := "Bool.toUInt64", minArity := 1, kind := .uintMask 8 },
  { name := "ByteArray.push", minArity := 2, kind := .rtCall .baPush #[0, 1] },
  { name := "Float.decLt", minArity := 2, kind := .special (.fop .flt64) },
  { name := "Float.div", minArity := 2, kind := .special (.fop .fdiv64) },
  { name := "Float.mul", minArity := 2, kind := .special (.fop .fmul64) },
  { name := "Float.sub", minArity := 2, kind := .special (.fop .fsub64) },
  { name := "Float.ofBits", minArity := 1, kind := .identity 0 },
  { name := "Float.ofModel", minArity := 1, kind := .identity 0 },
  { name := "UInt64.toFloat", minArity := 1, kind := .special .u64ToFloat },
  { name := "IO.Promise.new", minArity := 0, kind := .rtCall .promiseNew #[] },
  { name := "IO.Promise.resolve", minArity := 3, kind := .rtCall .promiseResolve #[1, 2] },
  { name := "IO.Promise.result?", minArity := 2, kind := .special (.incRet 1) },
  { name := "IO.getNumHeartbeats", minArity := 0, kind := .const 1 },
  { name := "IO.setNumHeartbeats", minArity := 1, kind := .const 1 },
  { name := "IO.getRandomBytes", minArity := 1, kind := .rtCall .randomBytes #[0] },
  { name := "IO.getTID", minArity := 0, kind := .special .getTid },
  { name := "IO.initializing", minArity := 0, kind := .special .initializing },
  { name := "IO.setStdin", minArity := 1, kind := .rtCall .setStdin #[0] },
  { name := "IO.setStdout", minArity := 1, kind := .rtCall .setStdout #[0] },
  { name := "IO.setStderr", minArity := 1, kind := .rtCall .setStderr #[0] },
  { name := "Lean.CompactedRegion.read", minArity := 3, kind := .rtCall .regionRead #[1, 2] },
  { name := "Lean.Expr.data", minArity := 1, kind := .special .exprData },
  { name := "Lean.Expr.mkData", minArity := 7, kind := .special .exprMkData },
  { name := "Lean.Expr.mkAppData", minArity := 2, kind := .special .exprMkAppData },
  { name := "Lean.Level.mkData", minArity := 4, kind := .special .levelMkData },
  { name := "Lean.Internal.isStage0", minArity := 0, kind := .const 0 },
  { name := "Lean.Name.beq", minArity := 2, kind := .rtCall .nameEq #[0, 1] },
  { name := "Lean.profileit", minArity := 5, kind := .special .profileit },
  { name := "Nat.gcd", minArity := 2, kind := .rtCall .natGcd #[0, 1] },
  { name := "Runtime.markPersistent", minArity := 2, kind := .special .markPersistent },
  { name := "ST.Prim.Ref.take", minArity := 3, kind := .special .refTake },
  { name := "ST.Prim.Ref.put", minArity := 4, kind := .special .refPut },
  { name := "String.Internal.atEnd", minArity := 2, kind := .special .strPosAtEnd },
  { name := "String.Internal.extract", minArity := 3, kind := .rtCall .strExtract #[0, 1, 2] },
  { name := "String.Internal.get", minArity := 2, kind := .rtCall .strDecodeChar #[0, 1] },
  { name := "String.Internal.length", minArity := 1, kind := .fieldLoad 0 24 false true },
  { name := "String.Internal.next", minArity := 2, kind := .rtCall .strNext #[0, 1] },
  { name := "String.Pos.Raw.isValid", minArity := 2, kind := .rtCall .strIsValidPos #[0, 1] },
  { name := "String.compare", minArity := 2, kind := .special .strCompare },
  { name := "String.hash", minArity := 1, kind := .rtCall .strHash #[0] },
  { name := "Task.bind", minArity := 4, kind := .rtCall .taskBind #[2, 3] },
  { name := "Task.map", minArity := 4, kind := .rtCall .taskMap #[2, 3] },
  { name := "Task.pure", minArity := 2, kind := .rtCall .taskPure #[1] },
  { name := "UInt16.shiftRight", minArity := 2, kind := .uintShift true 16 },
  { name := "UInt16.toUInt8", minArity := 1, kind := .uintMask 8 },
  { name := "UInt64.ofBitVec", minArity := 1, kind := .uintOfNat 64 },
  { name := "UInt64.ofNatLT", minArity := 1, kind := .uintOfNat 64 },
  { name := "Void.mk", minArity := 0, kind := .const 1 },
  { name := "_private.Init.System.Promise.0.IO.Option.getOrBlock!", minArity := 3, kind := .special .optGetOrBlock },
  { name := "mixHash", minArity := 2, kind := .special .mixHash },
  { name := "ptrAddrUnsafe", minArity := 2, kind := .identity 1 },
  { name := "Lean.Dynlib.Symbol.runAsInit", minArity := 0, kind := .special (.stub "Lean.Dynlib.Symbol.runAsInit") },
  { name := "Lean.Dynlib.get?", minArity := 0, kind := .special (.stub "Lean.Dynlib.get?") },
  { name := "Lean.Dynlib.load", minArity := 0, kind := .special (.stub "Lean.Dynlib.load") },
  { name := "Lean.Expr.dbgToString", minArity := 0, kind := .special (.stub "Lean.Expr.dbgToString") },
  { name := "Lean.Meta.getStructuralRecArgPos?", minArity := 0, kind := .special (.stub "Lean.Meta.getStructuralRecArgPos?") },
  { name := "Lean.Meta.isExprDefEqAux", minArity := 0, kind := .special (.stub "Lean.Meta.isExprDefEqAux") },
  { name := "Lean.Meta.isLevelDefEqAux", minArity := 0, kind := .special (.stub "Lean.Meta.isLevelDefEqAux") },
  { name := "Lean.Meta.synthPending", minArity := 0, kind := .special (.stub "Lean.Meta.synthPending") },
  { name := "Lean.instantiateExprMVarsImp", minArity := 0, kind := .special (.stub "Lean.instantiateExprMVarsImp") },
  { name := "Lean.instantiateLevelMVarsImp", minArity := 0, kind := .special (.stub "Lean.instantiateLevelMVarsImp") },
  { name := "Lean.runInit", minArity := 0, kind := .special (.stub "Lean.runInit") },
  { name := "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore", minArity := 0, kind := .special (.stub "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore") },
  { name := "_private.Lean.DocString.Links.0.Lean.getManualRoot", minArity := 0, kind := .special (.strConst "https://lean-lang.org/doc/reference/4.35.0/") },
  { name := "_private.Lean.Environment.0.Lean.Environment.evalConstCore", minArity := 0, kind := .special (.stub "_private.Lean.Environment.0.Lean.Environment.evalConstCore") },
]

def externMap : HMap String ExternDesc :=
  externTable.foldl (fun m d => m.insert d.name d) (HMap.withCap 512)

def lookupExtern (name : String) : Option ExternDesc :=
  externMap.get? name

def maskUint (v : VReg) (bits : Nat) : BldM VReg :=
  match bits with
  | 8 => ibinImm .and v 0xff
  | 16 => ibinImm .and v 0xffff
  | 32 => un .zeroExt32 v
  | _ => pure v

def emitAbortMsg (msg : String) : BldM Unit := do
  let bytes := msg.toUTF8
  let n := bytes.size
  let words := (n + 7) / 8
  let off ← allocStack (words * 8).toUInt32
  let buf ← stackAddr off
  for w in [0:words] do
    let mut v : UInt64 := 0
    for k in [0:8] do
      let i := w * 8 + k
      if i < n then v := v ||| ((bytes.get! i).toUInt64 <<< (8 * k).toUInt64)
    let c ← cU64 v
    store .i64 buf (w * 8) c
  let fd ← cI64 2
  let len ← cI64 n
  let _ ← syscall 1 #[fd, buf, len]
  let code ← cI64 134
  let _ ← syscall 231 #[code]

def emitNatFast (f : RtFn) (fid : UInt32) (a b : VReg) : BldM VReg := do
  let out ← allocI64
  let lSlow ← freshLbl
  let lDone ← freshLbl
  let both ← ibin .and a b
  brTestImm both 1 true lSlow
  match f with
  | .natAdd =>
    let t ← ibinImm .sub a 1
    let s ← ibin .add t b
    brCmp .ult s b lSlow
    mov out s
  | .natSub =>
    let one ← cI64 1
    mov out one
    brCmp .ult a b lDone
    let d ← ibin .sub a b
    let r ← ibinImm .or d 1
    mov out r
  | _ =>
    let r ← icmp (match f with | .natLt => .ult | .natLe => .ule | _ => .eq) a b
    mov out r
  jmp lDone
  label lSlow
  let r ← call fid #[a, b]
  mov out r
  label lDone
  pure out

def emitUintOfNat (rt : RtIds) (a : VReg) : BldM VReg := do
  let out ← allocI64
  let lSlow ← freshLbl
  let lDone ← freshLbl
  brTestImm a 1 true lSlow
  let s ← ibinImm .ushr a 1
  mov out s
  jmp lDone
  label lSlow
  let u ← call rt.uintOfNat #[a]
  mov out u
  label lDone
  pure out

def emitPosix (rt : RtIds) (op : PosixOp) (args : Array VReg) : BldM VReg := do
  match op with
  | .sys nr zeros narrow =>
    let mut cargs := args
    for _ in [0:zeros] do
      cargs := cargs.push (← cI64 0)
    let out ← allocI64
    let lblRetry ← freshLbl
    let lblDone ← freshLbl
    label lblRetry
    let rc ← syscall nr cargs
    brCmpImm .eq rc (-4) lblRetry
    mov out rc
    brCmpImm .ge rc 0 lblDone
    let bad ← cI64 (-1)
    mov out bad
    label lblDone
    if narrow then un .zeroExt32 out else pure out
  | .dynamic =>
    let nr := arrGetD args 0 VReg.none
    let out ← allocI64
    let lPlain ← freshLbl
    let lDone ← freshLbl
    if args.size > 4 then
      brCmpImm .ne nr 7 lPlain
      let r ← call rt.wait (args.extract 1 4)
      mov out r
      jmp lDone
    label lPlain
    let (st, len) ← pushArgs (args.extract 1 args.size)
    let r ← withDst (.syscall · nr st len)
    mov out r
    label lDone
    pure out
  | .signal =>
    let off ← allocStack 32
    let act ← stackAddr off
    let zero ← cI64 0
    store .i64 act 0 (arrGetD args 1 VReg.none)
    store .i64 act 8 zero
    store .i64 act 16 zero
    store .i64 act 24 zero
    let width ← cI64 8
    let sig ← un .zeroExt32 (arrGetD args 0 VReg.none)
    let _ ← syscall 13 #[sig, act, zero, width]
    cI64 0
  | .findByte =>
    let buf := arrGetD args 0 VReg.none
    let wanted ← ibinImm .and (arrGetD args 1 VReg.none) 0xff
    let left ← allocI64
    mov left (arrGetD args 2 VReg.none)
    let out ← allocI64
    let zero ← cI64 0
    mov out zero
    let lblLoop ← freshLbl
    let lblDone ← freshLbl
    label lblLoop
    brCmpImm .eq left 0 lblDone
    let next ← ibinImm .sub left 1
    mov left next
    let at_ ← ibin .add buf left
    let byte ← load .u8 at_ 0
    brCmp .ne byte wanted lblLoop
    mov out at_
    label lblDone
    pure out
  | .load kind => load kind (arrGetD args 0 VReg.none) 0
  | .store kind =>
    store kind (arrGetD args 0 VReg.none) 0 (arrGetD args 1 VReg.none)
    cI64 1

def emitExternCall (funName : String) (args : Array VReg) (rt : RtIds) :
    BldM (Except String VReg) := do
  match lookupExtern funName with
  | none => pure (.error s!"unsupported Lean extern: {funName}")
  | some desc =>
    if args.size < desc.minArity then
      pure (.error s!"extern {funName} missing arg {args.size}")
    else
      let r ← match desc.kind with
        | .rtCall f idxs =>
          if idxs.size == 2 && (f == .natAdd || f == .natSub || f == .natLt || f == .natLe || f == .natEq) then
            emitNatFast f (f.id rt) (arrGetD args (arrGetD idxs 0 0) VReg.none) (arrGetD args (arrGetD idxs 1 0) VReg.none)
          else
            let mut cargs : Array VReg := Array.mkEmpty idxs.size
            for k in [0:idxs.size] do
              cargs := cargs.push (arrGetD args (arrGetD idxs k 0) VReg.none)
            call (f.id rt) cargs
        | .posix op => emitPosix rt op (args.extract 0 desc.minArity)
        | .const v => cI64 v
        | .identity i => pure (arrGetD args i VReg.none)
        | .childPid =>
          let child := arrGetD args 1 VReg.none
          let pid ← load .u32 child 32
          let one ← cI64 1
          callVoid rt.dec #[child, one]
          pure pid
        | .uintOfNat bits =>
          let u ← emitUintOfNat rt (arrGetD args 0 VReg.none)
          maskUint u bits
        | .uintToNat bits =>
          let v ← maskUint (arrGetD args 0 VReg.none) bits
          let s ← ibinImm .shl v 1
          ibinImm .or s 1
        | .uintMask bits => maskUint (arrGetD args 0 VReg.none) bits
        | .uintBin op bits =>
          let s ← ibin op (arrGetD args 0 VReg.none) (arrGetD args 1 VReg.none)
          maskUint s bits
        | .uintDiv bits =>
          let x ← maskUint (arrGetD args 0 VReg.none) bits
          let y ← maskUint (arrGetD args 1 VReg.none) bits
          let out ← cI64 0
          let lblZ ← freshLbl
          brCmpImm .eq y 0 lblZ
          let q ← ibin .udiv x y
          mov out q
          label lblZ
          pure out
        | .uintMod bits =>
          let x ← maskUint (arrGetD args 0 VReg.none) bits
          let y ← maskUint (arrGetD args 1 VReg.none) bits
          let out ← allocI64
          mov out x
          let lblZ ← freshLbl
          brCmpImm .eq y 0 lblZ
          let m ← ibin .umod x y
          mov out m
          label lblZ
          pure out
        | .uintShift right bits =>
          let smask : Int := bits - 1
          if right then
            let x ← maskUint (arrGetD args 0 VReg.none) bits
            let sh ← ibinImm .and (arrGetD args 1 VReg.none) smask
            ibin .ushr x sh
          else
            let sh ← ibinImm .and (arrGetD args 1 VReg.none) smask
            let v ← ibin .shl (arrGetD args 0 VReg.none) sh
            maskUint v bits
        | .uintCmp op bits =>
          let x ← maskUint (arrGetD args 0 VReg.none) bits
          let y ← maskUint (arrGetD args 1 VReg.none) bits
          icmp op x y
        | .fieldLoad arg off sub1 boxNat =>
          let mut v ← load .i64 (arrGetD args arg VReg.none) off
          if sub1 then
            v ← ibinImm .sub v 1
          if boxNat then
            let sh ← ibinImm .shl v 1
            v ← ibinImm .or sh 1
          pure v
        | .special sp =>
          match sp with
          | .strGetUtf8Byte =>
            let pos ← ibinImm .ushr (arrGetD args 1 VReg.none) 1
            loadIdx .u8 (arrGetD args 0 VReg.none) pos 1 32
          | .strPosAtEnd =>
            let msz ← load .i64 (arrGetD args 0 VReg.none) 8
            let blen ← ibinImm .sub msz 1
            let pos ← emitNatClamp (arrGetD args 1 VReg.none)
            icmp .uge pos blen
          | .strToUtf8 =>
            let s := arrGetD args 0 VReg.none
            let msz ← load .i64 s 8
            let blen ← ibinImm .sub msz 1
            let sh ← ibinImm .shl blen 1
            let capN ← ibinImm .or sh 1
            let ba ← call rt.baEmpty #[capN]
            store .i64 ba 8 blen
            let i ← cI64 0
            let lblL ← freshLbl
            let lblD ← freshLbl
            label lblL
            brCmp .uge i blen lblD
            let bByte ← loadIdx .u8 s i 1 32
            storeIdx .u8 ba i 1 24 bByte
            let i1 ← ibinImm .add i 1
            mov i i1
            jmp lblL
            label lblD
            pure ba
          | .baUget => loadIdx .u8 (arrGetD args 0 VReg.none) (arrGetD args 1 VReg.none) 1 24
          | .baUgetWord => loadIdx .i64 (arrGetD args 0 VReg.none) (arrGetD args 1 VReg.none) 1 24
          | .baGet =>
            let idx ← emitUintOfNat rt (arrGetD args 1 VReg.none)
            loadIdx .u8 (arrGetD args 0 VReg.none) idx 1 24
          | .baGetBang =>
            let ba := arrGetD args 0 VReg.none
            let idx ← emitNatClamp (arrGetD args 1 VReg.none)
            let sz ← load .i64 ba 8
            let out ← cI64 0
            let lblOob ← freshLbl
            brCmp .uge idx sz lblOob
            let bByte ← loadIdx .u8 ba idx 1 24
            mov out bByte
            label lblOob
            pure out
          | .arrUget inc =>
            let el ← loadIdx .i64 (arrGetD args 1 VReg.none) (arrGetD args 2 VReg.none) 8 24
            if inc then emitInc rt el 1 true
            pure el
          | .arrGet inc =>
            let idx ← emitUintOfNat rt (arrGetD args 2 VReg.none)
            let el ← loadIdx .i64 (arrGetD args 1 VReg.none) idx 8 24
            if inc then emitInc rt el 1 true
            pure el
          | .arrGetBang inc =>
            let dflt := arrGetD args 1 VReg.none
            let arr := arrGetD args 2 VReg.none
            let rawIdx := arrGetD args 3 VReg.none
            let out ← allocI64
            mov out dflt
            let lblOob ← freshLbl
            brTestImm rawIdx 1 true lblOob
            let idx ← ibinImm .ushr rawIdx 1
            let sz ← load .i64 arr 8
            brCmp .uge idx sz lblOob
            let el ← loadIdx .i64 arr idx 8 24
            mov out el
            let lblHit ← freshLbl
            jmp lblHit
            label lblOob
            let noMsg ← cI64 1
            let _ ← call rt.panicCore #[dflt, noMsg]
            label lblHit
            if inc then emitIncInline rt out 1
            pure out
          | .arrFset =>
            let i ← ibinImm .ushr (arrGetD args 2 VReg.none) 1
            call rt.arrUset #[arrGetD args 1 VReg.none, i, arrGetD args 3 VReg.none]
          | .fop op => ibin op (arrGetD args 0 VReg.none) (arrGetD args 1 VReg.none)
          | .u64ToFloat =>
            let x := arrGetD args 0 VReg.none
            let out ← allocI64
            let lNeg ← freshLbl
            let lDone ← freshLbl
            brCmpImm .lt x 0 lNeg
            let c ← un .cvtI64F64 x
            mov out c
            jmp lDone
            label lNeg
            let h ← ibinImm .ushr x 1
            let lo ← ibinImm .and x 1
            let t ← ibin .or h lo
            let c2 ← un .cvtI64F64 t
            let s2 ← ibin .fadd64 c2 c2
            mov out s2
            label lDone
            pure out
          | .incRet i =>
            let v := arrGetD args i VReg.none
            emitIncInline rt v 1
            pure v
          | .getTid => syscall 186 #[]
          | .initializing =>
            let slot ← leaBss bssInitDone
            let f ← load .i64 slot 0
            icmpImm .eq f 0
          | .stub name =>
            emitAbortMsg s!"martel: unsupported extern {name}\n"
            cI64 1
          | .strConst v =>
            let bytes := v.toUTF8
            let n := bytes.size
            let words := (n + 8) / 8
            let total ← cI64 (32 + words * 8)
            let o ← call rt.alloc #[total]
            setHdr o 1 0 0 tagString
            let sz ← cI64 (n + 1)
            store .i64 o 8 sz
            store .i64 o 16 sz
            let ln ← cI64 v.length
            store .i64 o 24 ln
            for w in [0:words] do
              let mut x : UInt64 := 0
              for k in [0:8] do
                let i := w * 8 + k
                if i < n then x := x ||| ((bytes.get! i).toUInt64 <<< (8 * k).toUInt64)
              let c ← cU64 x
              store .i64 o (32 + w * 8) c
            pure o
          | .exprData =>
            let e := arrGetD args 0 VReg.none
            let n ← load .u8 e 6
            loadIdx .i64 e n 8 8
          | .exprMkData =>
            let range := arrGetD args 1 VReg.none
            let lBad ← freshLbl
            let lOk ← freshLbl
            brTestImm range 1 true lBad
            let r ← ibinImm .ushr range 1
            brCmpImm .ugt r 1048575 lBad
            let d ← un .zeroExt32 (arrGetD args 2 VReg.none)
            let lDep ← freshLbl
            brCmpImm .ule d 255 lDep
            let c255 ← cI64 255
            mov d c255
            label lDep
            let h ← un .zeroExt32 (arrGetD args 0 VReg.none)
            let ds ← ibinImm .shl d 32
            let acc1 ← ibin .or h ds
            let acc ← allocI64
            mov acc acc1
            for (k, sh) in [(3, 40), (4, 41), (5, 42), (6, 43)] do
              let b ← ibinImm .and (arrGetD args k VReg.none) 0xff
              let bs ← ibinImm .shl b sh
              let a2 ← ibin .add acc bs
              mov acc a2
            let rs ← ibinImm .shl r 44
            let a3 ← ibin .add acc rs
            mov acc a3
            jmp lOk
            label lBad
            emitAbortMsg "INTERNAL PANIC: too many bound variables\n"
            label lOk
            pure acc
          | .exprMkAppData =>
            let f := arrGetD args 0 VReg.none
            let a := arrGetD args 1 VReg.none
            let fs ← ibinImm .ushr f 32
            let df ← ibinImm .and fs 255
            let as_ ← ibinImm .ushr a 32
            let da ← ibinImm .and as_ 255
            let dm ← allocI64
            mov dm df
            let lM ← freshLbl
            brCmp .uge dm da lM
            mov dm da
            label lM
            let dm1 ← ibinImm .add dm 1
            let lCap ← freshLbl
            brCmpImm .ule dm1 255 lCap
            let c255 ← cI64 255
            mov dm1 c255
            label lCap
            let rf ← ibinImm .ushr f 44
            let ra ← ibinImm .ushr a 44
            let rm ← allocI64
            mov rm rf
            let lR ← freshLbl
            brCmp .uge rm ra lR
            mov rm ra
            label lR
            let hh ← emitMixHash f a
            let h32 ← un .zeroExt32 hh
            let fa ← ibin .or f a
            let msk ← cU64 0xF0000000000
            let fl ← ibin .and fa msk
            let x1 ← ibin .or fl h32
            let ds ← ibinImm .shl dm1 32
            let x2 ← ibin .or x1 ds
            let rs ← ibinImm .shl rm 44
            ibin .or x2 rs
          | .levelMkData =>
            let depth := arrGetD args 1 VReg.none
            let lBad ← freshLbl
            let lOk ← freshLbl
            brTestImm depth 1 true lBad
            let d ← ibinImm .ushr depth 1
            brCmpImm .ugt d 16777215 lBad
            let h ← un .zeroExt32 (arrGetD args 0 VReg.none)
            let hm ← ibinImm .and (arrGetD args 2 VReg.none) 0xff
            let hms ← ibinImm .shl hm 32
            let hp ← ibinImm .and (arrGetD args 3 VReg.none) 0xff
            let hps ← ibinImm .shl hp 33
            let dsh ← ibinImm .shl d 40
            let x1 ← ibin .add h hms
            let x2 ← ibin .add x1 hps
            let out ← ibin .add x2 dsh
            jmp lOk
            label lBad
            emitAbortMsg "INTERNAL PANIC: universe level depth is too big\n"
            label lOk
            pure out
          | .profileit =>
            let c1 ← cI64 1
            callVoid rt.dec #[arrGetD args 4 VReg.none, c1]
            let u ← cI64 1
            call (arrGetD rt.apply 0 0) #[arrGetD args 3 VReg.none, u]
          | .markPersistent =>
            let v := arrGetD args 1 VReg.none
            callVoid rt.markPersistent #[v]
            pure v
          | .refTake =>
            let u ← cI64 1
            call rt.stRefSwap #[arrGetD args 2 VReg.none, u]
          | .refPut =>
            let old ← call rt.stRefSwap #[arrGetD args 2 VReg.none, arrGetD args 3 VReg.none]
            let c1 ← cI64 1
            callVoid rt.dec #[old, c1]
            cI64 1
          | .strCompare =>
            let a := arrGetD args 0 VReg.none
            let b := arrGetD args 1 VReg.none
            let out ← cI64 0
            let lDone ← freshLbl
            let lt ← call rt.strLt #[a, b]
            brCmpImm .ne lt 0 lDone
            let eq ← call rt.strEq #[a, b]
            let c2 ← cI64 2
            let t ← ibin .sub c2 eq
            mov out t
            label lDone
            pure out
          | .optGetOrBlock =>
            let o := arrGetD args 2 VReg.none
            let lNone ← freshLbl
            let lDone ← freshLbl
            brTestImm o 1 false lNone
            let v ← load .i64 o 8
            emitIncInline rt v 1
            let c1 ← cI64 1
            callVoid rt.dec #[o, c1]
            jmp lDone
            label lNone
            emitAbortMsg "martel: IO.Option.getOrBlock! on none\n"
            label lDone
            pure v
          | .mixHash => emitMixHash (arrGetD args 0 VReg.none) (arrGetD args 1 VReg.none)
      pure (.ok r)

end Martel.LeanIr

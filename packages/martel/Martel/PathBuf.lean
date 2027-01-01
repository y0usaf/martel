import Martel.Builder

namespace Martel.LeanIr

open Martel.Ir Bld

def pathBytes : Nat := 4096

structure Room (size : Nat) where
  private mk ::
  private addr : VReg

def Room.At {size : Nat} (room : Room size) (v : VReg) : Prop := room.addr = v

def takeRoom (size : Nat) : BldM (Room size) := return ⟨← stackAddr (← allocStack size.toUInt32)⟩

def emitPathByte (buf : Room pathBytes) (at_ byte : VReg) (full : UInt32) : BldM Unit := do
  brCmpImm .uge at_ pathBytes full
  storeIdx .u8 buf.addr at_ 1 0 byte

def emitExec (argv_buf argv_ptr child_envp cmd_cstr path : VReg) : BldM VReg := do
  let rc ← syscall 59 #[path, argv_ptr, child_envp]
  let lbl_ran ← freshLbl
  brCmpImm .ne rc (-8) lbl_ran
  let sh_off ← allocStack 8
  let sh ← stackAddr sh_off
  let sh_text ← cI64 0x68732f6e69622f
  store .i64 sh 0 sh_text
  store .i64 argv_buf 0 sh
  store .i64 argv_buf 8 path
  let sh_rc ← syscall 59 #[sh, argv_buf, child_envp]
  mov rc sh_rc
  store .i64 argv_buf 8 cmd_cstr
  label lbl_ran
  pure rc

def emitPathExec (argv_buf argv_ptr child_envp cmd_cstr : VReg) (buf : Room pathBytes) : BldM VReg :=
  emitExec argv_buf argv_ptr child_envp cmd_cstr buf.addr

end Martel.LeanIr

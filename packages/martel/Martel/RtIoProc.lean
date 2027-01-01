import Martel.Builder

set_option maxRecDepth 4096

namespace Martel.LeanIr

open Martel.Ir Bld

def emitCstrEqPrefix (entry : VReg) (key : VReg) (klen : VReg) : BldM VReg := do
  let j ← cI64 0
  let lbl_l ← freshLbl
  let lbl_chk ← freshLbl
  let lbl_no ← freshLbl
  let lbl_done ← freshLbl
  let out ← cI64 0
  label lbl_l
  brCmp .uge j klen lbl_chk
  let ea ← loadIdx .u8 entry j 1 0
  let eb ← loadIdx .u8 key j 1 0
  brCmp .ne ea eb lbl_no
  let j1 ← ibinImm .add j 1
  mov j j1
  jmp lbl_l
  label lbl_chk
  let eqc ← loadIdx .u8 entry klen 1 0
  brCmpImm .ne eqc 61 lbl_no
  let c1 ← cI64 1
  mov out c1
  label lbl_no
  label lbl_done
  pure out

def emitSetSig (act : VReg) (sig : Int) (handler : Int) : BldM Unit := do
  let h ← cI64 handler
  let z ← cI64 0
  store .i64 act 0 h
  store .i64 act 8 z
  store .i64 act 16 z
  store .i64 act 24 z
  let s ← cI64 sig
  let c8 ← cI64 8
  let _ ← syscall 13 #[s, act, z, c8]

def emitSaveTtyPgrp (saved_ptr : VReg) : BldM VReg := do
  let ok ← cI64 0
  let z ← cI64 0
  let req ← cI64 0x540f
  let rc ← syscall 16 #[z, req, saved_ptr]
  let lbl_done ← freshLbl
  brCmpImm .ne rc 0 lbl_done
  let c1 ← cI64 1
  mov ok c1
  label lbl_done
  pure ok

def emitRestoreTtyPgrp (saved_ok : VReg) (saved_ptr : VReg) : BldM Unit := do
  let lbl_skip ← freshLbl
  brCmpImm .eq saved_ok 0 lbl_skip
  let z ← cI64 0
  let req ← cI64 0x5410
  let _ ← syscall 16 #[z, req, saved_ptr]
  label lbl_skip

def emitWriteStopStatus (status_path : VReg) (pid : VReg) : BldM Unit := do
  let buf_off ← allocStack 32
  let buf ← stackAddr buf_off
  let dig_off ← allocStack 32
  let dig ← stackAddr dig_off
  let rem ← allocI64
  mov rem pid
  let n ← cI64 0
  let c10 ← cI64 10
  let lbl_div ← freshLbl
  label lbl_div
  let d ← ibin .umod rem c10
  let q ← ibin .udiv rem c10
  let ch ← ibinImm .add d 48
  storeIdx .u8 dig n 1 0 ch
  let n1 ← ibinImm .add n 1
  mov n n1
  mov rem q
  brCmpImm .ne rem 0 lbl_div
  storeImm .u8 buf 0 83
  storeImm .u8 buf 1 32
  let j ← cI64 0
  let lbl_cp ← freshLbl
  let lbl_cpd ← freshLbl
  label lbl_cp
  brCmp .uge j n lbl_cpd
  let nm1 ← ibinImm .sub n 1
  let src_i ← ibin .sub nm1 j
  let by_ ← loadIdx .u8 dig src_i 1 0
  storeIdx .u8 buf j 1 2 by_
  let j1 ← ibinImm .add j 1
  mov j j1
  jmp lbl_cp
  label lbl_cpd
  let nl ← cI64 10
  storeIdx .u8 buf n 1 2 nl
  let total ← ibinImm .add n 3
  let dirfd ← cI64 (-100)
  let flags ← cI64 0x241
  let mode ← cI64 0x180
  let fd ← syscall 257 #[dirfd, status_path, flags, mode]
  let lbl_done ← freshLbl
  brCmpImm .lt fd 0 lbl_done
  let _ ← syscall 1 #[fd, buf, total]
  let _ ← syscall 3 #[fd]
  label lbl_done

def emitChildFail (execPipe : VReg) (pre : UInt32) (preLen : Nat) (what : VReg) (post : UInt32) : BldM Unit := do
    let w ← load .u32 execPipe 4
    let _ ← syscall 3 #[w]
    let fd ← cI64 2
    let p0 ← leaRodata pre
    let n0 ← cI64 preLen
    let _ ← syscall 1 #[fd, p0, n0]
    let p1 ← ibinImm .add what 32
    let sz ← load .i64 what 8
    let n1 ← ibinImm .sub sz 1
    let _ ← syscall 1 #[fd, p1, n1]
    let p2 ← leaRodata post
    let c2 ← load .u8 p2 0
    let n2 ← cI64 1
    let n3 ← allocI64
    mov n3 n2
    let lblNl ← freshLbl
    brCmpImm .eq c2 10 lblNl
    let two ← cI64 2
    mov n3 two
    label lblNl
    let _ ← syscall 1 #[fd, p2, n3]
    let c255 ← cI64 255
    let _ ← syscall 231 #[c255]

def pathBytes : Nat := 4096

def emitPathByte (buf at_ byte : VReg) (full : UInt32) : BldM Unit := do
  brCmpImm .uge at_ pathBytes full
  storeIdx .u8 buf at_ 1 0 byte

def buildProcessSpawn (rt : RtIds) (ro : RodataPool) : IrFunc × RodataPool :=
  Id.run do
  let mut ro := ro
  let (dev_null, ro') := ro.internCStr "/dev/null"
  ro := ro'
  let (path_env_key, ro') := ro.internCStr "PATH"
  ro := ro'
  let (def_path, ro') := ro.internCStr "/usr/local/bin:/usr/bin:/bin"
  ro := ro'
  let (chdir_msg, ro') := ro.internCStr "could not change directory to "
  ro := ro'
  let (exec_msg, ro') := ro.internCStr "could not execute external process '"
  ro := ro'
  let (exec_end, ro') := ro.internCStr "'\n"
  ro := ro'
  let (newline, ro') := ro.internCStr "\n"
  ro := ro'
  let f : IrFunc := mkFn .i64 do
      let sargs ← allocI64
      let stdio_cfg ← load .i64 sargs 8
      let cmd_str ← load .i64 sargs 16
      let args_arr ← load .i64 sargs 24
      let cwd_opt ← load .i64 sargs 32
      let env_arr ← load .i64 sargs 40
      let inherit_env ← load .u8 sargs 48
      let setsid_flag ← load .u8 sargs 49
      let in_mode ← load .u8 stdio_cfg 8
      let out_mode ← load .u8 stdio_cfg 9
      let err_mode ← load .u8 stdio_cfg 10
      let nargs ← load .i64 args_arr 8
      let argv_cnt ← ibinImm .add nargs 3
      let argv_bytes ← ibinImm .shl argv_cnt 3
      let argv_buf ← call rt.alloc #[argv_bytes]
      let argv_ptr ← ibinImm .add argv_buf 8
      let cmd_cstr ← ibinImm .add cmd_str 32
      store .i64 argv_ptr 0 cmd_cstr
      let ai ← cI64 0
      let lbl_al ← freshLbl
      let lbl_ad ← freshLbl
      label lbl_al
      brCmp .uge ai nargs lbl_ad
      let astr ← loadIdx .i64 args_arr ai 8 24
      let acstr ← ibinImm .add astr 32
      storeIdx .i64 argv_ptr ai 8 8 acstr
      let ai1 ← ibinImm .add ai 1
      mov ai ai1
      jmp lbl_al
      label lbl_ad
      let z ← cI64 0
      let np1 ← ibinImm .add nargs 1
      storeIdx .i64 argv_ptr np1 8 0 z
      let env_ov_n ← load .i64 env_arr 8
      let base_envp_slot ← leaBss bssEnvp
      let base_envp ← load .i64 base_envp_slot 0
      let base_cnt ← cI64 0
      let lbl_bc_skip ← freshLbl
      brCmpImm .eq inherit_env 0 lbl_bc_skip
      brCmpImm .eq base_envp 0 lbl_bc_skip
      let lbl_bcl ← freshLbl
      label lbl_bcl
      let be ← loadIdx .i64 base_envp base_cnt 8 0
      brCmpImm .eq be 0 lbl_bc_skip
      let bc1 ← ibinImm .add base_cnt 1
      mov base_cnt bc1
      jmp lbl_bcl
      label lbl_bc_skip
      let max_env ← ibin .add base_cnt env_ov_n
      let max_env1 ← ibinImm .add max_env 1
      let ptr_bytes ← ibinImm .shl max_env1 3
      let env_bytes ← allocI64
      mov env_bytes ptr_bytes
      let si ← cI64 0
      let lbl_size ← freshLbl
      let lbl_sized ← freshLbl
      label lbl_size
      brCmp .uge si env_ov_n lbl_sized
      let pair ← loadIdx .i64 env_arr si 8 24
      let kstr ← load .i64 pair 8
      let vopt ← load .i64 pair 16
      let kmsz ← load .i64 kstr 8
      let with_key ← ibin .add env_bytes kmsz
      mov env_bytes with_key
      let si1 ← ibinImm .add si 1
      mov si si1
      brTestImm vopt 1 false lbl_size
      let vstr ← load .i64 vopt 8
      let vmsz ← load .i64 vstr 8
      let with_val ← ibin .add env_bytes vmsz
      mov env_bytes with_val
      jmp lbl_size
      label lbl_sized
      let child_envp ← call rt.alloc #[env_bytes]
      let text ← ibin .add child_envp ptr_bytes
      let bi ← cI64 0
      let lbl_base ← freshLbl
      let lbl_based ← freshLbl
      label lbl_base
      brCmp .uge bi base_cnt lbl_based
      let bent ← loadIdx .i64 base_envp bi 8 0
      storeIdx .i64 child_envp bi 8 0 bent
      let bi1 ← ibinImm .add bi 1
      mov bi bi1
      jmp lbl_base
      label lbl_based
      storeIdx .i64 child_envp base_cnt 8 0 z
      let oi ← cI64 0
      let lbl_item ← freshLbl
      let lbl_items ← freshLbl
      let lbl_next ← freshLbl
      label lbl_item
      brCmp .uge oi env_ov_n lbl_items
      let pair ← loadIdx .i64 env_arr oi 8 24
      let oi1 ← ibinImm .add oi 1
      mov oi oi1
      let kstr ← load .i64 pair 8
      let vopt ← load .i64 pair 16
      let kp ← ibinImm .add kstr 32
      let klen ← cI64 0
      let lbl_key ← freshLbl
      let lbl_keyd ← freshLbl
      label lbl_key
      let kc ← loadIdx .u8 kp klen 1 0
      brCmpImm .eq kc 0 lbl_keyd
      brCmpImm .eq kc 61 lbl_item
      storeIdx .u8 text klen 1 0 kc
      let klen1 ← ibinImm .add klen 1
      mov klen klen1
      jmp lbl_key
      label lbl_keyd
      brCmpImm .eq klen 0 lbl_item
      let entry ← cI64 0
      brTestImm vopt 1 false lbl_next
      mov entry text
      let vstr ← load .i64 vopt 8
      let vp ← ibinImm .add vstr 32
      let c61 ← cI64 61
      storeIdx .u8 text klen 1 0 c61
      let dst ← lea text klen 1 1
      let vi ← cI64 0
      let lbl_val ← freshLbl
      label lbl_val
      let vc ← loadIdx .u8 vp vi 1 0
      storeIdx .u8 dst vi 1 0 vc
      let vi1 ← ibinImm .add vi 1
      mov vi vi1
      brCmpImm .ne vc 0 lbl_val
      let text1 ← ibin .add dst vi
      mov text text1
      label lbl_next
      let from_ ← cI64 0
      let to_ ← cI64 0
      let lbl_walk ← freshLbl
      let lbl_keep ← freshLbl
      let lbl_end ← freshLbl
      let lbl_term ← freshLbl
      label lbl_walk
      let ent ← loadIdx .i64 child_envp from_ 8 0
      brCmpImm .eq ent 0 lbl_end
      let from1 ← ibinImm .add from_ 1
      mov from_ from1
      let same ← emitCstrEqPrefix ent kp klen
      brCmpImm .eq same 0 lbl_keep
      brTestImm vopt 1 false lbl_walk
      brCmpImm .eq entry 0 lbl_keep
      mov ent entry
      mov entry z
      label lbl_keep
      storeIdx .i64 child_envp to_ 8 0 ent
      let to1 ← ibinImm .add to_ 1
      mov to_ to1
      jmp lbl_walk
      label lbl_end
      brCmpImm .eq entry 0 lbl_term
      storeIdx .i64 child_envp to_ 8 0 entry
      let to2 ← ibinImm .add to_ 1
      mov to_ to2
      label lbl_term
      storeIdx .i64 child_envp to_ 8 0 z
      jmp lbl_item
      label lbl_items
      let exec (path : VReg) : BldM VReg := do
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
      let pipes_off ← allocStack 32
      let in_p ← stackAddr pipes_off
      let out_p ← stackAddr (pipes_off + 8)
      let err_p ← stackAddr (pipes_off + 16)
      let exec_p ← stackAddr (pipes_off + 24)
      let neg1 ← cI64 (-1)
      store .u32 in_p 0 neg1
      store .u32 in_p 4 neg1
      store .u32 out_p 0 neg1
      store .u32 out_p 4 neg1
      store .u32 err_p 0 neg1
      store .u32 err_p 4 neg1
      let o_cloexec ← cI64 0x80000
      let _ ← syscall 293 #[exec_p, o_cloexec]
      let lbl_p1 ← freshLbl
      brCmpImm .ne in_mode 0 lbl_p1
      let _ ← syscall 293 #[in_p, o_cloexec]
      label lbl_p1
      let lbl_p2 ← freshLbl
      brCmpImm .ne out_mode 0 lbl_p2
      let _ ← syscall 293 #[out_p, o_cloexec]
      label lbl_p2
      let lbl_p3 ← freshLbl
      brCmpImm .ne err_mode 0 lbl_p3
      let _ ← syscall 293 #[err_p, o_cloexec]
      label lbl_p3
      let pid ← syscall 57 #[]
      let lbl_child ← freshLbl
      let lbl_fork_err ← freshLbl
      brCmpImm .eq pid 0 lbl_child
      callVoid rt.free #[child_envp]
      callVoid rt.free #[argv_buf]
      brCmpImm .lt pid 0 lbl_fork_err
      let ep_r ← load .u32 exec_p 0
      let ep_w ← load .u32 exec_p 4
      let _ ← syscall 3 #[ep_w]
      let lbl_ci ← freshLbl
      brCmpImm .ne in_mode 0 lbl_ci
      let ip_r ← load .u32 in_p 0
      let _ ← syscall 3 #[ip_r]
      label lbl_ci
      let lbl_co ← freshLbl
      brCmpImm .ne out_mode 0 lbl_co
      let op_w ← load .u32 out_p 4
      let _ ← syscall 3 #[op_w]
      label lbl_co
      let lbl_ce ← freshLbl
      brCmpImm .ne err_mode 0 lbl_ce
      let er_w ← load .u32 err_p 4
      let _ ← syscall 3 #[er_w]
      label lbl_ce
      let err_no_off ← allocStack 8
      let err_no_ptr ← stackAddr err_no_off
      let c4 ← cI64 4
      let _ ← syscall 0 #[ep_r, err_no_ptr, c4]
      let _ ← syscall 3 #[ep_r]
      let h_in ← cI64 1
      let lbl_hi ← freshLbl
      brCmpImm .ne in_mode 0 lbl_hi
      let ip_w2 ← load .u32 in_p 4
      let c1_hi ← cI64 1
      let ip_w2b ← call rt.allocHandle #[ip_w2, c1_hi]
      mov h_in ip_w2b
      label lbl_hi
      let h_out ← cI64 1
      let lbl_ho ← freshLbl
      brCmpImm .ne out_mode 0 lbl_ho
      let op_r2 ← load .u32 out_p 0
      let c1_ho ← cI64 1
      let op_r2b ← call rt.allocHandle #[op_r2, c1_ho]
      mov h_out op_r2b
      label lbl_ho
      let h_err ← cI64 1
      let lbl_he ← freshLbl
      brCmpImm .ne err_mode 0 lbl_he
      let er_r2 ← load .u32 err_p 0
      let c1_he ← cI64 1
      let er_r2b ← call rt.allocHandle #[er_r2, c1_he]
      mov h_err er_r2b
      label lbl_he
      let c0 ← cI64 0
      let c3 ← cI64 3
      let c40 ← cI64 48
      let child_obj ← call rt.allocCtor #[c0, c3, c40]
      store .i64 child_obj 8 h_in
      store .i64 child_obj 16 h_out
      store .i64 child_obj 24 h_err
      store .i64 child_obj 32 pid
      store .i64 child_obj 40 setsid_flag
      let ok ← call rt.ioMakeOk #[child_obj]
      let c1_sb ← cI64 1
      callVoid rt.dec #[sargs, c1_sb]
      ret ok
      label lbl_child
      let sp_act_off ← allocStack 32
      let sp_act ← stackAddr sp_act_off
      emitSetSig sp_act 13 0
      let cep_r ← load .u32 exec_p 0
      let _ ← syscall 3 #[cep_r]
      let lbl_no_sid ← freshLbl
      brCmpImm .eq setsid_flag 0 lbl_no_sid
      let _ ← syscall 112 #[]
      label lbl_no_sid
      let fd0 ← cI64 0
      let fd1 ← cI64 1
      let fd2 ← cI64 2
      let dirfd ← cI64 (-100)
      let dn_ptr ← leaRodata dev_null
      let lbl_in_done ← freshLbl
      let lbl_in_null ← freshLbl
      brCmpImm .eq in_mode 1 lbl_in_done
      brCmpImm .eq in_mode 2 lbl_in_null
      let cip_r ← load .u32 in_p 0
      let _ ← syscall 33 #[cip_r, fd0]
      jmp lbl_in_done
      label lbl_in_null
      let nfd0 ← syscall 257 #[dirfd, dn_ptr, z, z]
      let _ ← syscall 33 #[nfd0, fd0]
      let _ ← syscall 3 #[nfd0]
      label lbl_in_done
      let lbl_out_done ← freshLbl
      let lbl_out_null ← freshLbl
      brCmpImm .eq out_mode 1 lbl_out_done
      brCmpImm .eq out_mode 2 lbl_out_null
      let cop_w ← load .u32 out_p 4
      let _ ← syscall 33 #[cop_w, fd1]
      jmp lbl_out_done
      label lbl_out_null
      let c1w ← cI64 1
      let nfd1 ← syscall 257 #[dirfd, dn_ptr, c1w, z]
      let _ ← syscall 33 #[nfd1, fd1]
      let _ ← syscall 3 #[nfd1]
      label lbl_out_done
      let lbl_err_done ← freshLbl
      let lbl_err_null ← freshLbl
      brCmpImm .eq err_mode 1 lbl_err_done
      brCmpImm .eq err_mode 2 lbl_err_null
      let cer_w ← load .u32 err_p 4
      let _ ← syscall 33 #[cer_w, fd2]
      jmp lbl_err_done
      label lbl_err_null
      let c1e ← cI64 1
      let nfd2 ← syscall 257 #[dirfd, dn_ptr, c1e, z]
      let _ ← syscall 33 #[nfd2, fd2]
      let _ ← syscall 3 #[nfd2]
      label lbl_err_done
      let lbl_no_cwd ← freshLbl
      brTestImm cwd_opt 1 false lbl_no_cwd
      let cwd_s ← load .i64 cwd_opt 8
      let cwd_c ← ibinImm .add cwd_s 32
      let cwd_rc ← syscall 80 #[cwd_c]
      brCmpImm .eq cwd_rc 0 lbl_no_cwd
      emitChildFail exec_p chdir_msg 30 cwd_s newline
      label lbl_no_cwd
      let cmd_msz ← load .i64 cmd_str 8
      let cmd_len ← ibinImm .sub cmd_msz 1
      let has_slash ← cI64 0
      let si ← cI64 0
      let lbl_sl ← freshLbl
      let lbl_sd ← freshLbl
      label lbl_sl
      brCmp .uge si cmd_len lbl_sd
      let sc ← loadIdx .u8 cmd_cstr si 1 0
      let lbl_ns ← freshLbl
      brCmpImm .ne sc 47 lbl_ns
      let c1s ← cI64 1
      mov has_slash c1s
      jmp lbl_sd
      label lbl_ns
      let si1 ← ibinImm .add si 1
      mov si si1
      jmp lbl_sl
      label lbl_sd
      let last_eno ← cI64 2
      let lbl_path_search ← freshLbl
      let lbl_exec_fail ← freshLbl
      brCmpImm .eq has_slash 0 lbl_path_search
      let erc ← exec cmd_cstr
      let eno_d ← ibin .sub z erc
      mov last_eno eno_d
      jmp lbl_exec_fail
      label lbl_path_search
      let path_val ← leaRodata def_path
      let pk_ptr ← leaRodata path_env_key
      let pk_len ← cI64 4
      let pe_i ← cI64 0
      let lbl_pe ← freshLbl
      let lbl_ped ← freshLbl
      label lbl_pe
      let ent ← loadIdx .i64 child_envp pe_i 8 0
      brCmpImm .eq ent 0 lbl_ped
      let pm ← emitCstrEqPrefix ent pk_ptr pk_len
      let lbl_pno ← freshLbl
      brCmpImm .eq pm 0 lbl_pno
      let pv ← ibinImm .add ent 5
      mov path_val pv
      jmp lbl_ped
      label lbl_pno
      let pe_i1 ← ibinImm .add pe_i 1
      mov pe_i pe_i1
      jmp lbl_pe
      label lbl_ped
      let cand_off ← allocStack pathBytes.toUInt32
      let cand ← stackAddr cand_off
      let pp ← allocI64
      mov pp path_val
      let lbl_dir_loop ← freshLbl
      label lbl_dir_loop
      let lbl_keep_eno ← freshLbl
      let dlen ← cI64 0
      let lbl_scan ← freshLbl
      let lbl_scand ← freshLbl
      label lbl_scan
      let pc ← loadIdx .u8 pp dlen 1 0
      brCmpImm .eq pc 0 lbl_scand
      brCmpImm .eq pc 58 lbl_scand
      let lbl_long ← freshLbl
      emitPathByte cand dlen pc lbl_long
      label lbl_long
      let dl1 ← ibinImm .add dlen 1
      mov dlen dl1
      jmp lbl_scan
      label lbl_scand
      let woff ← allocI64
      mov woff dlen
      let lbl_noslash ← freshLbl
      brCmpImm .eq woff 0 lbl_noslash
      let c47 ← cI64 47
      emitPathByte cand woff c47 lbl_keep_eno
      let woff1 ← ibinImm .add woff 1
      mov woff woff1
      label lbl_noslash
      let ci ← cI64 0
      let lbl_cc ← freshLbl
      let lbl_ccd ← freshLbl
      label lbl_cc
      brCmp .uge ci cmd_len lbl_ccd
      let ch ← loadIdx .u8 cmd_cstr ci 1 0
      let dst_off ← ibin .add woff ci
      emitPathByte cand dst_off ch lbl_keep_eno
      let ci1 ← ibinImm .add ci 1
      mov ci ci1
      jmp lbl_cc
      label lbl_ccd
      let end_off ← ibin .add woff cmd_len
      emitPathByte cand end_off z lbl_keep_eno
      let erc2 ← exec cand
      let eno2 ← ibin .sub z erc2
      brCmpImm .ne eno2 13 lbl_keep_eno
      mov last_eno eno2
      label lbl_keep_eno
      let end_ch ← loadIdx .u8 pp dlen 1 0
      brCmpImm .eq end_ch 0 lbl_exec_fail
      let pp_next ← lea pp dlen 1 1
      mov pp pp_next
      jmp lbl_dir_loop
      label lbl_exec_fail
      emitChildFail exec_p exec_msg 36 cmd_str exec_end
      label lbl_fork_err
      let eno_f ← ibin .sub z pid
      let err_f ← call rt.ioErrnoErr #[eno_f, cmd_str]
      let c1_sc ← cI64 1
      callVoid rt.dec #[sargs, c1_sc]
      ret err_f
      pure #[(sargs, .i64)]
  return (f, ro)

def buildChildWait (rt : RtIds) : IrFunc := mkFn .i64 do
    let child ← allocI64
    let pid ← load .i64 child 32
    let st_off ← allocStack 8
    let st_ptr ← stackAddr st_off
    let z ← cI64 0
    let lbl_retry ← freshLbl
    label lbl_retry
    let rc ← syscall 61 #[pid, st_ptr, z, z]
    brCmpImm .eq rc (-4) lbl_retry
    let lbl_err ← freshLbl
    brCmpImm .lt rc 0 lbl_err
    let st ← load .u32 st_ptr 0
    let sig ← ibinImm .and st 0x7f
    let code ← allocI64
    let lbl_sig ← freshLbl
    let lbl_got ← freshLbl
    brCmpImm .ne sig 0 lbl_sig
    let ex0 ← ibinImm .ushr st 8
    let ex1 ← ibinImm .and ex0 0xff
    mov code ex1
    jmp lbl_got
    label lbl_sig
    let sc ← ibinImm .add sig 128
    mov code sc
    label lbl_got
    let sh ← ibinImm .shl code 1
    let boxed ← ibinImm .or sh 1
    let ok ← call rt.ioMakeOk #[boxed]
    ret ok
    label lbl_err
    let eno ← ibin .sub z rc
    let ep ← cI64 1
    let err ← call rt.ioErrnoErr #[eno, ep]
    ret err
    pure #[(child, .i64)]

def buildChildKill (rt : RtIds) : IrFunc := mkFn .i64 do
    let child ← allocI64
    let pid ← load .i64 child 32
    let setsid ← load .i64 child 40
    let z ← cI64 0
    let target ← allocI64
    mov target pid
    let lbl_one ← freshLbl
    brCmpImm .eq setsid 0 lbl_one
    let grp ← ibin .sub z pid
    mov target grp
    label lbl_one
    let sig9 ← cI64 9
    let rc ← syscall 62 #[target, sig9]
    let lbl_err ← freshLbl
    brCmpImm .lt rc 0 lbl_err
    let u ← cI64 1
    let ok ← call rt.ioMakeOk #[u]
    ret ok
    label lbl_err
    let eno ← ibin .sub z rc
    let ep ← cI64 1
    let err ← call rt.ioErrnoErr #[eno, ep]
    ret err
    pure #[(child, .i64)]

def buildChildTakeStdin (rt : RtIds) : IrFunc := mkFn .i64 do
    let child ← allocI64
    let h_in ← load .i64 child 8
    let h_out ← load .i64 child 16
    let h_err ← load .i64 child 24
    let pid ← load .i64 child 32
    let c0 ← cI64 0
    let c1 ← cI64 1
    let c2 ← cI64 2
    let c3 ← cI64 3
    let c24 ← cI64 24
    let setsid_flag ← load .i64 child 40
    let c40 ← cI64 48
    let shared ← call rt.isShared #[child]
    let lbl_owned ← freshLbl
    let lbl_moved ← freshLbl
    brCmpImm .eq shared 0 lbl_owned
    for h in #[h_in, h_out, h_err] do
      let lbl_skip ← freshLbl
      brTestImm h 1 false lbl_skip
      callVoid rt.inc #[h, c1]
      label lbl_skip
    callVoid rt.dec #[child, c1]
    jmp lbl_moved
    label lbl_owned
    callVoid rt.free #[child]
    label lbl_moved
    let child2 ← call rt.allocCtor #[c0, c3, c40]
    store .i64 child2 8 c1
    store .i64 child2 16 h_out
    store .i64 child2 24 h_err
    store .i64 child2 32 pid
    store .i64 child2 40 setsid_flag
    let pair ← call rt.allocCtor #[c0, c2, c24]
    store .i64 pair 8 h_in
    store .i64 pair 16 child2
    let ok ← call rt.ioMakeOk #[pair]
    ret ok
    pure #[(child, .i64)]

def buildTaskTrampoline (rt : RtIds) : IrFunc := mkFn .i64 do
    let task ← allocI64
    let clo ← load .i64 task 24
    let u ← cI64 1
    let res ← call (arrGetD rt.apply 0 0) #[clo, u]
    store .i64 task 16 res
    emit .fence
    let mt_addr ← leaBss bssMtFlag
    let m1 ← cI64 (-1)
    emit (.atomicAdd { base := mt_addr, index := VReg.none, disp := I32.ofInt 0, scale := 1 } m1)
    let c1 ← cI64 1
    emit (.atomicStore { base := task, index := VReg.none, disp := I32.ofInt 8, scale := 1 } c1)
    let faddr ← ibinImm .add task 8
    let op_wake ← cI64 129
    let all ← cI64 0x7fffffff
    let z ← cI64 0
    let _ ← syscall 202 #[faddr, op_wake, all, z, z, z]
    ret z
    pure #[(task, .i64)]

def buildAsTask (rt : RtIds) : IrFunc := mkFn .i64 do
    let clo ← allocI64
    let mt_addr ← leaBss bssMtFlag
    let c1 ← cI64 1
    emit (.atomicAdd { base := mt_addr, index := VReg.none, disp := I32.ofInt 0, scale := 1 } c1)
    let c48 ← cI64 48
    let task ← call rt.alloc #[c48]
    storeImm .u32 task 0 1
    storeImm .u16 task 4 48
    storeImm .u8 task 6 0
    storeImm .u8 task 7 tagTask.toNat
    let z ← cI64 0
    store .i64 task 8 z
    store .i64 task 16 z
    store .i64 task 24 clo
    let stk_sz ← cI64 taskStackBytes
    let stk ← allocI64
    emit (.mmapAnon stk stk_sz)
    store .i64 task 32 stk
    let stk_top ← ibin .add stk stk_sz
    let tramp ← leaFunc rt.ioTaskTrampoline
    let tid ← allocI64
    emit (.spawnThread tid tramp task stk_top)
    ret task
    pure #[(clo, .i64)]

def buildTaskGet (rt : RtIds) : IrFunc := mkFn .i64 do
    let task ← allocI64
    let faddr ← ibinImm .add task 8
    let op_wait ← cI64 128
    let z ← cI64 0
    let lbl_loop ← freshLbl
    let lbl_done ← freshLbl
    label lbl_loop
    let done ← allocI64
    emit (.atomicLoad done { base := task, index := VReg.none, disp := I32.ofInt 8, scale := 1 })
    brCmpImm .ne done 0 lbl_done
    let _ ← syscall 202 #[faddr, op_wait, z, z, z, z]
    jmp lbl_loop
    label lbl_done
    emit .fence
    let res ← load .i64 task 16
    let c1 ← cI64 1
    let lbl_noinc ← freshLbl
    brTestImm res 1 false lbl_noinc
    callVoid rt.inc #[res, c1]
    label lbl_noinc
    callVoid rt.dec #[task, c1]
    ret res
    pure #[(task, .i64)]

def buildTaskState : IrFunc := mkFn .i64 do
    let task ← allocI64
    let done ← allocI64
    emit (.atomicLoad done { base := task, index := VReg.none, disp := I32.ofInt 8, scale := 1 })
    let lbl_fin ← freshLbl
    brCmpImm .ne done 0 lbl_fin
    let r1 ← cI64 1
    ret r1
    label lbl_fin
    let r2 ← cI64 2
    ret r2
    pure #[(task, .i64)]

def buildFgRun : IrFunc := mkFn .unit do
    let argv ← allocI64
    let envp ← allocI64
    let status_path ← load .i64 argv 16
    let exe_path ← load .i64 argv 24
    let child_argv ← ibinImm .add argv 24
    let act_off ← allocStack 32
    let act ← stackAddr act_off
    let saved_off ← allocStack 8
    let saved_ptr ← stackAddr saved_off
    let pgrp_off ← allocStack 8
    let pgrp_ptr ← stackAddr pgrp_off
    let wst_off ← allocStack 8
    let wst_ptr ← stackAddr wst_off
    emitSetSig act 22 1
    emitSetSig act 21 1
    emitSetSig act 20 1
    let saved_ok ← emitSaveTtyPgrp saved_ptr
    let pid ← syscall 57 #[]
    let lbl_child ← freshLbl
    let lbl_fork_err ← freshLbl
    brCmpImm .lt pid 0 lbl_fork_err
    brCmpImm .eq pid 0 lbl_child
    store .u32 pgrp_ptr 0 pid
    let _ ← syscall 109 #[pid, pid]
    let z ← cI64 0
    let req_spgrp ← cI64 0x5410
    let _ ← syscall 16 #[z, req_spgrp, pgrp_ptr]
    let wuntraced ← cI64 2
    let lbl_wait ← freshLbl
    let lbl_wait_err ← freshLbl
    label lbl_wait
    let wrc ← syscall 61 #[pid, wst_ptr, wuntraced, z]
    brCmpImm .eq wrc (-4) lbl_wait
    brCmpImm .lt wrc 0 lbl_wait_err
    emitRestoreTtyPgrp saved_ok saved_ptr
    let st ← load .u32 wst_ptr 0
    let low8 ← ibinImm .and st 0xff
    let lbl_stopped ← freshLbl
    brCmpImm .eq low8 0x7f lbl_stopped
    let sig ← ibinImm .and st 0x7f
    let lbl_exited ← freshLbl
    brCmpImm .eq sig 0 lbl_exited
    let lbl_killed ← freshLbl
    brCmpImm .ne sig 2 lbl_killed
    emitWriteStopStatus status_path pid
    label lbl_killed
    let scode ← ibinImm .add sig 128
    let _ ← syscall 231 #[scode]
    label lbl_exited
    let shifted ← ibinImm .ushr st 8
    let ecode ← ibinImm .and shifted 0xff
    let _ ← syscall 231 #[ecode]
    label lbl_wait_err
    emitRestoreTtyPgrp saved_ok saved_ptr
    let c1 ← cI64 1
    let _ ← syscall 231 #[c1]
    label lbl_stopped
    emitWriteStopStatus status_path pid
    let c148 ← cI64 148
    let _ ← syscall 231 #[c148]
    label lbl_child
    let zc ← cI64 0
    let _ ← syscall 109 #[zc, zc]
    emitSetSig act 22 0
    emitSetSig act 21 0
    emitSetSig act 20 0
    emitSetSig act 2 0
    emitSetSig act 13 0
    let _ ← syscall 59 #[exe_path, child_argv, envp]
    let c127 ← cI64 127
    let _ ← syscall 231 #[c127]
    label lbl_fork_err
    let c126 ← cI64 126
    let _ ← syscall 231 #[c126]
    retVoid
    pure #[(argv, .i64), (envp, .i64)]

def buildFgCont : IrFunc := mkFn .unit do
    let status_path ← allocI64
    let pid_str ← allocI64
    let pid ← cI64 0
    let idx ← cI64 0
    let lbl_parse ← freshLbl
    let lbl_parsed ← freshLbl
    let lbl_bad ← freshLbl
    label lbl_parse
    let ch ← loadIdx .u8 pid_str idx 1 0
    brCmpImm .eq ch 0 lbl_parsed
    brCmpImm .ult ch 48 lbl_bad
    brCmpImm .uge ch 58 lbl_bad
    brCmpImm .uge idx 10 lbl_bad
    let dig ← ibinImm .sub ch 48
    let p10 ← ibinImm .mul pid 10
    let pnew ← ibin .add p10 dig
    mov pid pnew
    let idx1 ← ibinImm .add idx 1
    mov idx idx1
    jmp lbl_parse
    label lbl_parsed
    brCmpImm .eq pid 0 lbl_bad
    let act_off ← allocStack 32
    let act ← stackAddr act_off
    let saved_off ← allocStack 8
    let saved_ptr ← stackAddr saved_off
    let pgrp_off ← allocStack 8
    let pgrp_ptr ← stackAddr pgrp_off
    let wst_off ← allocStack 8
    let wst_ptr ← stackAddr wst_off
    let ts_off ← allocStack 16
    let ts_ptr ← stackAddr ts_off
    let pbuf_off ← allocStack 64
    let pbuf ← stackAddr pbuf_off
    let sbuf_off ← allocStack 512
    let sbuf ← stackAddr sbuf_off
    emitSetSig act 22 1
    emitSetSig act 21 1
    emitSetSig act 20 1
    let saved_ok ← emitSaveTtyPgrp saved_ptr
    store .u32 pgrp_ptr 0 pid
    let z ← cI64 0
    let req_spgrp ← cI64 0x5410
    let _ ← syscall 16 #[z, req_spgrp, pgrp_ptr]
    let neg_pid ← ibin .sub z pid
    let sigcont ← cI64 18
    let _ ← syscall 62 #[neg_pid, sigcont]
    let wuntraced ← cI64 2
    let lbl_wait ← freshLbl
    let lbl_poll ← freshLbl
    let lbl_done ← freshLbl
    label lbl_wait
    let wrc ← syscall 61 #[pid, wst_ptr, wuntraced, z]
    brCmpImm .eq wrc (-4) lbl_wait
    brCmpImm .eq wrc (-10) lbl_poll
    brCmpImm .lt wrc 0 lbl_done
    emitRestoreTtyPgrp saved_ok saved_ptr
    let st ← load .u32 wst_ptr 0
    let low8 ← ibinImm .and st 0xff
    let lbl_stopped_raw ← freshLbl
    brCmpImm .eq low8 0x7f lbl_stopped_raw
    let sig ← ibinImm .and st 0x7f
    let lbl_exited ← freshLbl
    brCmpImm .eq sig 0 lbl_exited
    let scode ← ibinImm .add sig 128
    let _ ← syscall 231 #[scode]
    label lbl_exited
    let shifted ← ibinImm .ushr st 8
    let ecode ← ibinImm .and shifted 0xff
    let _ ← syscall 231 #[ecode]
    label lbl_poll
    storeImm .u8 pbuf 0 47
    storeImm .u8 pbuf 1 112
    storeImm .u8 pbuf 2 114
    storeImm .u8 pbuf 3 111
    storeImm .u8 pbuf 4 99
    storeImm .u8 pbuf 5 47
    let pi ← cI64 0
    let lbl_pcp ← freshLbl
    let lbl_pcpd ← freshLbl
    label lbl_pcp
    brCmp .uge pi idx lbl_pcpd
    let pb ← loadIdx .u8 pid_str pi 1 0
    storeIdx .u8 pbuf pi 1 6 pb
    let pi1 ← ibinImm .add pi 1
    mov pi pi1
    jmp lbl_pcp
    label lbl_pcpd
    let sfx_off ← ibinImm .add idx 6
    let sfx_base ← ibin .add pbuf sfx_off
    storeImm .u8 sfx_base 0 47
    storeImm .u8 sfx_base 1 115
    storeImm .u8 sfx_base 2 116
    storeImm .u8 sfx_base 3 97
    storeImm .u8 sfx_base 4 116
    storeImm .u8 sfx_base 5 0
    let ns20m ← cI64 20000000
    store .i64 ts_ptr 0 z
    store .i64 ts_ptr 8 ns20m
    let saw_run ← cI64 0
    let stop_cnt ← cI64 0
    let dirfd ← cI64 (-100)
    let c511 ← cI64 511
    let lbl_ploop ← freshLbl
    let lbl_sleep ← freshLbl
    let lbl_stopped ← freshLbl
    label lbl_ploop
    let fd ← syscall 257 #[dirfd, pbuf, z, z]
    brCmpImm .lt fd 0 lbl_done
    let nread ← syscall 0 #[fd, sbuf, c511]
    let _ ← syscall 3 #[fd]
    brCmpImm .le nread 0 lbl_done
    let scan ← allocI64
    mov scan nread
    let lbl_scan ← freshLbl
    label lbl_scan
    brCmpImm .le scan 0 lbl_sleep
    let scan1 ← ibinImm .sub scan 1
    mov scan scan1
    let sc ← loadIdx .u8 sbuf scan 1 0
    brCmpImm .ne sc 41 lbl_scan
    let st_pos ← ibinImm .add scan 2
    brCmp .uge st_pos nread lbl_sleep
    let st_ch ← loadIdx .u8 sbuf st_pos 1 0
    brCmpImm .eq st_ch 90 lbl_done
    brCmpImm .eq st_ch 88 lbl_done
    let lbl_saw_stop ← freshLbl
    brCmpImm .eq st_ch 84 lbl_saw_stop
    brCmpImm .eq st_ch 116 lbl_saw_stop
    let c1r ← cI64 1
    mov saw_run c1r
    jmp lbl_sleep
    label lbl_saw_stop
    brCmpImm .ne saw_run 0 lbl_stopped
    let sc1 ← ibinImm .add stop_cnt 1
    mov stop_cnt sc1
    brCmpImm .uge stop_cnt 5 lbl_stopped
    label lbl_sleep
    let _ ← syscall 35 #[ts_ptr, z]
    jmp lbl_ploop
    label lbl_done
    emitRestoreTtyPgrp saved_ok saved_ptr
    let _ ← syscall 231 #[z]
    label lbl_stopped
    emitRestoreTtyPgrp saved_ok saved_ptr
    label lbl_stopped_raw
    emitWriteStopStatus status_path pid
    let c148 ← cI64 148
    let _ ← syscall 231 #[c148]
    label lbl_bad
    let c2 ← cI64 2
    let _ ← syscall 231 #[c2]
    retVoid
    pure #[(status_path, .i64), (pid_str, .i64)]

def buildWinchHandler : IrFunc := mkFn .unit do
    let p ← leaBss bssWinchFlag
    let one ← cI64 1
    emit (.atomicAdd { base := p, index := VReg.none, disp := I32.ofInt 0, scale := 1 } one)
    retVoid
    pure #[]

def buildRtSigreturn : IrFunc := mkFn .unit do
    let _ ← syscall 15 #[]
    retVoid
    pure #[]

def buildTtyTermCols (rt : RtIds) : IrFunc := mkFn .i64 do
    let w ← allocI64
    let ws_off ← allocStack 8
    let ws ← stackAddr ws_off
    let req ← cI64 0x5413
    let col ← cI64 0
    let fd ← cI64 1
    let lbl_try ← freshLbl
    let lbl_next ← freshLbl
    let lbl_try2 ← freshLbl
    let lbl_done ← freshLbl
    label lbl_try
    storeImm .i64 ws 0 0
    let rc ← syscall 16 #[fd, req, ws]
    brCmpImm .ne rc 0 lbl_next
    let c ← load .u16 ws 2
    brCmpImm .eq c 0 lbl_next
    mov col c
    jmp lbl_done
    label lbl_next
    brCmpImm .ne fd 1 lbl_try2
    let z0 ← cI64 0
    mov fd z0
    jmp lbl_try
    label lbl_try2
    brCmpImm .ne fd 0 lbl_done
    let c2 ← cI64 2
    mov fd c2
    jmp lbl_try
    label lbl_done
    let sh ← ibinImm .shl col 1
    let tagged ← ibinImm .or sh 1
    let ok ← call rt.ioMakeOk #[tagged]
    ret ok
    pure #[(w, .i64)]

def buildTtyPollWinch (rt : RtIds) : IrFunc := mkFn .i64 do
    let w ← allocI64
    let p ← leaBss bssWinchFlag
    let cur ← allocI64
    emit (.atomicLoad cur { base := p, index := VReg.none, disp := I32.ofInt 0, scale := 1 })
    let lbl_set ← freshLbl
    brCmpImm .ne cur 0 lbl_set
    let f ← cI64 1
    let rf ← call rt.ioMakeOk #[f]
    ret rf
    label lbl_set
    let z ← cI64 0
    let neg ← ibin .sub z cur
    emit (.atomicAdd { base := p, index := VReg.none, disp := I32.ofInt 0, scale := 1 } neg)
    let t ← cI64 3
    let rt_ok ← call rt.ioMakeOk #[t]
    ret rt_ok
    pure #[(w, .i64)]

def buildTtyReadByte (rt : RtIds) : IrFunc := mkFn .i64 do
    let w ← allocI64
    let buf_off ← allocStack 8
    let buf ← stackAddr buf_off
    let fd0 ← cI64 0
    let c1 ← cI64 1
    let p_winch ← leaBss bssWinchFlag
    let res_val ← cI64 256
    let lbl_retry ← freshLbl
    let lbl_eintr ← freshLbl
    let lbl_done ← freshLbl
    label lbl_retry
    let got ← syscall 0 #[fd0, buf, c1]
    brCmpImm .eq got (-4) lbl_eintr
    brCmpImm .le got 0 lbl_done
    let byte ← load .u8 buf 0
    mov res_val byte
    jmp lbl_done
    label lbl_eintr
    let wf ← allocI64
    emit (.atomicLoad wf { base := p_winch, index := VReg.none, disp := I32.ofInt 0, scale := 1 })
    brCmpImm .eq wf 0 lbl_retry
    let c257 ← cI64 257
    mov res_val c257
    label lbl_done
    let sh ← ibinImm .shl res_val 1
    let tagged ← ibinImm .or sh 1
    let ok ← call rt.ioMakeOk #[tagged]
    ret ok
    pure #[(w, .i64)]

end Martel.LeanIr

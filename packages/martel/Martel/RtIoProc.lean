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

def emitFreeSpawnBufs (rt : RtIds) (argv_ptr : VReg) (envp : VReg) (from_ : VReg) (to_ : VReg) : BldM Unit := do
  let i ← allocI64
  mov i from_
  let lbl_loop ← freshLbl
  let lbl_done ← freshLbl
  label lbl_loop
  brCmp .uge i to_ lbl_done
  let kv ← loadIdx .i64 envp i 8 0
  callVoid rt.free #[kv]
  let i1 ← ibinImm .add i 1
  mov i i1
  jmp lbl_loop
  label lbl_done
  callVoid rt.free #[envp]
  callVoid rt.free #[argv_ptr]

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

def buildProcessSpawn (rt : RtIds) (ro : RodataPool) : IrFunc × RodataPool :=
  Id.run do
  let mut ro := ro
  let (dev_null, ro') := ro.internCStr "/dev/null"
  ro := ro'
  let (path_env_key, ro') := ro.internCStr "PATH"
  ro := ro'
  let (def_path, ro') := ro.internCStr "/usr/local/bin:/usr/bin:/bin"
  ro := ro'
  let (ps, b) := (do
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
      let argv_cnt ← ibinImm .add nargs 2
      let argv_bytes ← ibinImm .shl argv_cnt 3
      let argv_ptr ← call rt.alloc #[argv_bytes]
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
      let env_bytes ← ibinImm .shl max_env1 3
      let child_envp ← call rt.alloc #[env_bytes]
      let out_ei ← cI64 0
      let bi ← cI64 0
      let lbl_ebl ← freshLbl
      let lbl_ebd ← freshLbl
      label lbl_ebl
      brCmp .uge bi base_cnt lbl_ebd
      let bent ← loadIdx .i64 base_envp bi 8 0
      let overridden ← cI64 0
      let oi ← cI64 0
      let lbl_ovl ← freshLbl
      let lbl_ovd ← freshLbl
      label lbl_ovl
      brCmp .uge oi env_ov_n lbl_ovd
      let pair ← loadIdx .i64 env_arr oi 8 24
      let kstr ← load .i64 pair 8
      let kmsz ← load .i64 kstr 8
      let klen ← ibinImm .sub kmsz 1
      let kptr ← ibinImm .add kstr 32
      let m ← emitCstrEqPrefix bent kptr klen
      let lbl_nom ← freshLbl
      brCmpImm .eq m 0 lbl_nom
      let c1m ← cI64 1
      mov overridden c1m
      jmp lbl_ovd
      label lbl_nom
      let oi1 ← ibinImm .add oi 1
      mov oi oi1
      jmp lbl_ovl
      label lbl_ovd
      let lbl_skip_be ← freshLbl
      brCmpImm .ne overridden 0 lbl_skip_be
      storeIdx .i64 child_envp out_ei 8 0 bent
      let oei1 ← ibinImm .add out_ei 1
      mov out_ei oei1
      label lbl_skip_be
      let bi1 ← ibinImm .add bi 1
      mov bi bi1
      jmp lbl_ebl
      label lbl_ebd
      let ov_start ← allocI64
      mov ov_start out_ei
      let oi2 ← cI64 0
      let lbl_addl ← freshLbl
      let lbl_addd ← freshLbl
      label lbl_addl
      brCmp .uge oi2 env_ov_n lbl_addd
      let pair ← loadIdx .i64 env_arr oi2 8 24
      let kstr ← load .i64 pair 8
      let vopt ← load .i64 pair 16
      let lbl_skip_add ← freshLbl
      brTestImm vopt 1 false lbl_skip_add
      let vstr ← load .i64 vopt 8
      let kmsz ← load .i64 kstr 8
      let klen ← ibinImm .sub kmsz 1
      let vmsz ← load .i64 vstr 8
      let vlen ← ibinImm .sub vmsz 1
      let kv_len0 ← ibin .add klen vlen
      let kv_len ← ibinImm .add kv_len0 2
      let kv_buf ← call rt.alloc #[kv_len]
      let kp ← ibinImm .add kstr 32
      let vp ← ibinImm .add vstr 32
      let ki ← cI64 0
      let lbl_kc ← freshLbl
      let lbl_kcd ← freshLbl
      label lbl_kc
      brCmp .uge ki klen lbl_kcd
      let bch ← loadIdx .u8 kp ki 1 0
      storeIdx .u8 kv_buf ki 1 0 bch
      let ki1 ← ibinImm .add ki 1
      mov ki ki1
      jmp lbl_kc
      label lbl_kcd
      let c61 ← cI64 61
      storeIdx .u8 kv_buf klen 1 0 c61
      let dst_v ← lea kv_buf klen 1 1
      let vi ← cI64 0
      let lbl_vc ← freshLbl
      let lbl_vcd ← freshLbl
      label lbl_vc
      brCmp .uge vi vlen lbl_vcd
      let vch ← loadIdx .u8 vp vi 1 0
      storeIdx .u8 dst_v vi 1 0 vch
      let vi1 ← ibinImm .add vi 1
      mov vi vi1
      jmp lbl_vc
      label lbl_vcd
      storeIdx .u8 dst_v vlen 1 0 z
      storeIdx .i64 child_envp out_ei 8 0 kv_buf
      let oei2 ← ibinImm .add out_ei 1
      mov out_ei oei2
      label lbl_skip_add
      let oi2n ← ibinImm .add oi2 1
      mov oi2 oi2n
      jmp lbl_addl
      label lbl_addd
      storeIdx .i64 child_envp out_ei 8 0 z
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
      emitFreeSpawnBufs rt argv_ptr child_envp ov_start out_ei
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
      let erd ← syscall 0 #[ep_r, err_no_ptr, c4]
      let _ ← syscall 3 #[ep_r]
      let lbl_exec_ok ← freshLbl
      brCmpImm .le erd 0 lbl_exec_ok
      let st_off ← allocStack 8
      let st_ptr ← stackAddr st_off
      let _ ← syscall 61 #[pid, st_ptr, z, z]
      let lbl_fi ← freshLbl
      brCmpImm .ne in_mode 0 lbl_fi
      let ip_w ← load .u32 in_p 4
      let _ ← syscall 3 #[ip_w]
      label lbl_fi
      let lbl_fo ← freshLbl
      brCmpImm .ne out_mode 0 lbl_fo
      let op_r ← load .u32 out_p 0
      let _ ← syscall 3 #[op_r]
      label lbl_fo
      let lbl_fe ← freshLbl
      brCmpImm .ne err_mode 0 lbl_fe
      let er_r ← load .u32 err_p 0
      let _ ← syscall 3 #[er_r]
      label lbl_fe
      let eno ← load .u32 err_no_ptr 0
      let err_res ← call rt.ioErrnoErr #[eno, cmd_str]
      let c1_sa ← cI64 1
      callVoid rt.dec #[sargs, c1_sa]
      ret err_res
      label lbl_exec_ok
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
      let c40 ← cI64 40
      let child_obj ← call rt.allocCtor #[c0, c3, c40]
      store .i64 child_obj 8 h_in
      store .i64 child_obj 16 h_out
      store .i64 child_obj 24 h_err
      store .i64 child_obj 32 pid
      let ok ← call rt.ioMakeOk #[child_obj]
      let c1_sb ← cI64 1
      callVoid rt.dec #[sargs, c1_sb]
      ret ok
      label lbl_child
      let sp_act_off ← allocStack 32
      let sp_act ← stackAddr sp_act_off
      emitSetSig sp_act 13 0
      let cep_r ← load .u32 exec_p 0
      let cep_w ← load .u32 exec_p 4
      let _ ← syscall 3 #[cep_r]
      let lbl_no_sid ← freshLbl
      brCmpImm .eq setsid_flag 0 lbl_no_sid
      let _ ← syscall 112 #[]
      label lbl_no_sid
      let lbl_no_cwd ← freshLbl
      brTestImm cwd_opt 1 false lbl_no_cwd
      let cwd_s ← load .i64 cwd_opt 8
      let cwd_c ← ibinImm .add cwd_s 32
      let _ ← syscall 80 #[cwd_c]
      label lbl_no_cwd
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
      let erc ← syscall 59 #[cmd_cstr, argv_ptr, child_envp]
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
      let cand_off ← allocStack 4096
      let cand ← stackAddr cand_off
      let pp ← allocI64
      mov pp path_val
      let lbl_dir_loop ← freshLbl
      label lbl_dir_loop
      let p0 ← load .u8 pp 0
      brCmpImm .eq p0 0 lbl_exec_fail
      let dlen ← cI64 0
      let lbl_scan ← freshLbl
      let lbl_scand ← freshLbl
      label lbl_scan
      let pc ← loadIdx .u8 pp dlen 1 0
      brCmpImm .eq pc 0 lbl_scand
      brCmpImm .eq pc 58 lbl_scand
      storeIdx .u8 cand dlen 1 0 pc
      let dl1 ← ibinImm .add dlen 1
      mov dlen dl1
      jmp lbl_scan
      label lbl_scand
      let woff ← allocI64
      mov woff dlen
      let lbl_noslash ← freshLbl
      brCmpImm .eq woff 0 lbl_noslash
      let c47 ← cI64 47
      storeIdx .u8 cand woff 1 0 c47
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
      storeIdx .u8 cand dst_off 1 0 ch
      let ci1 ← ibinImm .add ci 1
      mov ci ci1
      jmp lbl_cc
      label lbl_ccd
      let end_off ← ibin .add woff cmd_len
      storeIdx .u8 cand end_off 1 0 z
      let erc2 ← syscall 59 #[cand, argv_ptr, child_envp]
      let eno2 ← ibin .sub z erc2
      let lbl_keep_eno ← freshLbl
      brCmpImm .ne eno2 13 lbl_keep_eno
      mov last_eno eno2
      label lbl_keep_eno
      let end_ch ← loadIdx .u8 pp dlen 1 0
      brCmpImm .eq end_ch 0 lbl_exec_fail
      let pp_next ← lea pp dlen 1 1
      mov pp pp_next
      jmp lbl_dir_loop
      label lbl_exec_fail
      let ef_off ← allocStack 8
      let ef_ptr ← stackAddr ef_off
      store .u32 ef_ptr 0 last_eno
      let c4f ← cI64 4
      let _ ← syscall 1 #[cep_w, ef_ptr, c4f]
      let c127 ← cI64 127
      let _ ← syscall 60 #[c127]
      label lbl_fork_err
      let eno_f ← ibin .sub z pid
      let err_f ← call rt.ioErrnoErr #[eno_f, cmd_str]
      let c1_sc ← cI64 1
      callVoid rt.dec #[sargs, c1_sc]
      ret err_f
      pure (#[(sargs, .i64)] : Array (VReg × Ty))).run {}
  let f : IrFunc := { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }
  return (f, ro)

def buildChildWait (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(child, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildChildKill (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let child ← allocI64
    let pid ← load .i64 child 32
    let sig9 ← cI64 9
    let _ ← syscall 62 #[pid, sig9]
    let u ← cI64 1
    let ok ← call rt.ioMakeOk #[u]
    ret ok
    pure (#[(child, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildChildTakeStdin (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    let c40 ← cI64 40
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
    let pair ← call rt.allocCtor #[c0, c2, c24]
    store .i64 pair 8 h_in
    store .i64 pair 16 child2
    let ok ← call rt.ioMakeOk #[pair]
    ret ok
    pure (#[(child, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildTaskTrampoline (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(task, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildAsTask (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(clo, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildTaskGet (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(task, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildTaskState : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(task, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildFgRun : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(argv, .i64), (envp, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildFgCont : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(status_path, .i64), (pid_str, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildWinchHandler : IrFunc :=
  let (ps, b) := (do
    let p ← leaBss bssWinchFlag
    let one ← cI64 1
    emit (.atomicAdd { base := p, index := VReg.none, disp := I32.ofInt 0, scale := 1 } one)
    retVoid
    pure (#[] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildRtSigreturn : IrFunc :=
  let (ps, b) := (do
    let _ ← syscall 15 #[]
    retVoid
    pure (#[] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildTtyTermCols (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildTtyPollWinch (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildTtyReadByte (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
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
    pure (#[(w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

end Martel.LeanIr

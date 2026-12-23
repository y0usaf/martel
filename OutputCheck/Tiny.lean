import OutputCheck.Accept
import OutputCheck.Files

namespace OutputCheck

def tinyProg : Prog := progOf tinyFileAt tinySize [[112]]

def tinyEvents : List Event :=
  [.mmap 0 0x1000000 3 0x22 m64 0, .exit 0]

def tinyCpuRips : List Nat := [4210240, 4210244, 4210249, 4210254, 4203997, 4203998, 4203999, 4204003, 4204006, 4204010, 4204012, 4204014, 4204017, 4204020, 4204024, 4204028, 4204032, 4204039, 4204042, 4204049, 4204052, 4204054, 4204057, 4204060, 4204067, 4204074, 4204076, 4204077, 4204206, 4204207, 4204209, 4204210, 4204215, 4211026, 4211028, 4211032, 4211034, 4211038, 4211042, 4211046, 4195728, 4195729, 4195730, 4195732, 4195735, 4195738, 4195744, 4195751, 4195757, 4195764, 4195767, 4195770, 4195776, 4195780, 4195784, 4195787, 4195791, 4195798, 4195802, 4195805, 4195821, 4195828, 4195831, 4195834, 4195907, 4195910, 4195912, 4195913, 4195914, 4203936, 4203937, 4203938, 4203940, 4203943, 4203946, 4203949, 4203953, 4203956, 4203960, 4203963, 4194480, 4194481, 4194484, 4194486, 4194493, 4194495, 4194502, 4194505, 4194508, 4194510, 4194514, 4194518, 4194521, 4194525, 4194532, 4194536, 4194539, 4194556, 4194563, 4194566, 4194569, 4194611, 4194612, 4202832, 4202833, 4202834, 4202836, 4202838, 4202840, 4202842, 4202846, 4202850, 4202854, 4202858, 4202863, 4202870, 4202876, 4202883, 4202885, 4202888, 4202892, 4202895, 4202899, 4202902, 4202940, 4202947, 4202950, 4202953, 4202956, 4202959, 4202963, 4202966, 4203012, 4203019, 4203023, 4203026, 4203038, 4203045, 4203052, 4203057, 4203061, 4203066, 4203069, 4203073, 4203076, 4203092, 4203098, 4203101, 4210265, 4210268, 4210270, 4210272, 4210273, 4210275, 4210277, 4210279, 4210281, 4210284, 4210286, 4210287, 4210289, 4210296, 4210302, 4203106, 4203109, 4203112, 4203138, 4203142, 4203146, 4203150, 4203155, 4203158, 4203161, 4203165, 4203168, 4203192, 4203195, 4203199, 4203202, 4203206, 4203208, 4203210, 4203212, 4203214, 4203215, 4203216, 4203968, 4203971, 4203977, 4203982, 4203985, 4203989, 4203992, 4203994, 4203995, 4203996, 4204220, 4204223, 4204227, 4204230, 4204231, 4204082, 4204085, 4204088, 4204091, 4204093, 4204097, 4204100, 4204102, 4204106, 4204109, 4204111, 4204114, 4204117, 4204121, 4204122, 4204123, 4210259, 4210260, 4210262, 4210263]

def tinyOk (rd : Nat → Nat) : Bool :=
  headerOk rd tinySize && acceptsTrace (progOf rd tinySize [[112]]) 221 0 tinyEvents tinyCpuRips

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tiny_ok : tinyOk tinyFileAt = true := by decide

theorem tiny_header : headerOk tinyFileAt tinySize = true := (Bool.and_eq_true_iff.1 tiny_ok).1

theorem tiny_runs (w : World) (linux : w.Linux tinyProg) :
    (run w tinyProg 221 (start w tinyProg)).1.outcome = some 0 ∧
    (run w tinyProg 221 (start w tinyProg)).1.events = tinyEvents ∧
    (run w tinyProg 221 (start w tinyProg)).2 = tinyCpuRips :=
  acceptsTrace_sound (Bool.and_eq_true_iff.1 tiny_ok).2 w linux

theorem tiny_linux_possible : (exampleWorld tinyProg).Linux tinyProg :=
  example_linux tinyProg (by decide) (by decide) (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tiny_exit_number_changed_fails : tinyOk (poke 0x3e55 0x3d tinyFileAt) = false := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tiny_mmap_prot_changed_fails : tinyOk (poke 0x3e5f 0x01 tinyFileAt) = false := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tiny_mmap_flags_changed_fails : tinyOk (poke 0x3e62 0x21 tinyFileAt) = false := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tiny_start_call_target_changed_fails : tinyOk (poke 0x3e51 0x97 tinyFileAt) = false := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tiny_entry_address_changed_fails : tinyOk (poke 24 0x41 tinyFileAt) = false := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tiny_second_segment_type_changed_fails : tinyOk (poke 120 0 tinyFileAt) = false := by decide

end OutputCheck

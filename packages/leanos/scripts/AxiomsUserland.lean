import LeanOS.EmitUserland

#print axioms LeanOS.InitCodegen.initVersion_nonempty
#print axioms LeanOS.InitCodegen.svcReadyWaitMs_pos
#print axioms LeanOS.InitCodegen.svcPollMs_pos
#print axioms LeanOS.InitCodegen.svcPollMs_le_wait
#print axioms LeanOS.InitCodegen.maxServices_pos
#print axioms LeanOS.InitCodegen.emitLines_nonempty
#print axioms LeanOS.InitCodegen.emitInitC_nonempty
#print axioms LeanOS.InitCodegen.emitSvcC_nonempty
#print axioms LeanOS.SwitchCodegen.atomicSwapPath_distinct
#print axioms LeanOS.SwitchCodegen.previousSwapPath_distinct
#print axioms LeanOS.SwitchCodegen.etcGenSwap_distinct
#print axioms LeanOS.SwitchCodegen.etcMotdSwap_distinct
#print axioms LeanOS.SwitchCodegen.etcOsReleaseSwap_distinct
#print axioms LeanOS.SwitchCodegen.current_previous_distinct
#print axioms LeanOS.SwitchCodegen.switchReadyWaitMs_pos
#print axioms LeanOS.SwitchCodegen.switchStopWaitMs_pos
#print axioms LeanOS.SwitchCodegen.emitSwitchC_nonempty
#print axioms LeanOS.StatCodegen.maxWalkDepth_pos
#print axioms LeanOS.StatCodegen.statPathBufSize_ge_256
#print axioms LeanOS.StatCodegen.emitStatC_nonempty

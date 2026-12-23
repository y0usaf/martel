def reasons : String := "
unproven Martel.Ir.instBEqInst.beq | equality Lean derives field by field; the counting functions are compared with it, and `martel check` tests that a changed one is refused
unproven Martel.Ir.instBEqLoadKind.beq | equality Lean derives, used only by the one for instructions
unproven Martel.Ir.instBEqMemAddr.beq | equality Lean derives, used only by the one for instructions
unproven Martel.Ir.instBEqStoreKind.beq | equality Lean derives, used only by the one for instructions
"

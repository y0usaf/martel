def reasons : String := "
unproven Martel.Ir.instBEqInst.beq | equality Lean derives field by field; the model uses it to find a branch's label
unproven Martel.Ir.instBEqLoadKind.beq | equality Lean derives, used only by the one for instructions
unproven Martel.Ir.instBEqMemAddr.beq | equality Lean derives, used only by the one for instructions
unproven Martel.Ir.instBEqStoreKind.beq | equality Lean derives, used only by the one for instructions
unproven Martel.Semantics.Code.ops | part of the machine model, not code martel emits: the operations at each place, with the reference-count and object helpers written out
unproven Martel.Semantics.Code.placement | part of the machine model, not code martel emits: pairs a program with its register assignment
unproven Martel.Semantics.Effect.sparesStack | part of the machine model, not code martel emits: a kernel reply may not unmap the stack
unproven Martel.Semantics.Mach.body | part of the machine model, not code martel emits: one ordinary instruction, on real registers and stack slots
unproven Martel.Semantics.Mach.enter | part of the machine model, not code martel emits: control moves to a function's first operation
unproven Martel.Semantics.Mach.exec | part of the machine model, not code martel emits: what each push, pop, move, call and return does
unproven Martel.Semantics.Mach.finish | part of the machine model, not code martel emits: the registers an instruction may destroy
unproven Martel.Semantics.Mach.go | part of the machine model, not code martel emits: sets the place of the next operation
unproven Martel.Semantics.Mach.leaving | part of the machine model, not code martel emits: closes a function's stack data when it returns or tail-calls
unproven Martel.Semantics.Mach.lower | part of the machine model, not code martel emits: moves the stack pointer down, or reports that the stack ran out
unproven Martel.Semantics.Mach.push | part of the machine model, not code martel emits: one push
unproven Martel.Semantics.Mach.readV | part of the machine model, not code martel emits: reads a value from the register or slot it was given
unproven Martel.Semantics.Mach.reg | part of the machine model, not code martel emits: reads a register
unproven Martel.Semantics.Mach.resume | part of the machine model, not code martel emits: continues after a reply from the kernel
unproven Martel.Semantics.Mach.setReg | part of the machine model, not code martel emits: writes a register
unproven Martel.Semantics.Mach.slot | part of the machine model, not code martel emits: the address of a stack slot
unproven Martel.Semantics.Mach.sp | part of the machine model, not code martel emits: the stack pointer
unproven Martel.Semantics.Mach.step | part of the machine model, not code martel emits: one step
unproven Martel.Semantics.Mach.writeV | part of the machine model, not code martel emits: writes a value to the register or slot it was given
unproven Martel.Semantics.Memory.apart | part of the machine model, not code martel emits: whether unmapping a range leaves the stack alone
unproven Martel.Semantics.Memory.put | part of the machine model, not code martel emits: a store that may touch any part of the stack
unproven Martel.Semantics.Memory.putWords | part of the machine model, not code martel emits: several stores in a row
unproven Martel.Semantics.Memory.whole | part of the machine model, not code martel emits: memory with the whole stack readable
unproven Martel.Semantics.Op.emit | maps an operation to the existing encoder; that the bytes decode to the operation is a later piece and unproven
unproven Martel.Semantics.Result.reached | renames the cases of one result type to another
unproven Martel.Semantics.argumentLoads | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: arguments into registers
unproven Martel.Semantics.argumentOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: all arguments of a call
unproven Martel.Semantics.argumentRegisters | the six argument registers of the calling convention, in order
unproven Martel.Semantics.argumentsOf | the values a call passes, read from the argument table
unproven Martel.Semantics.assemble | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: a whole program
unproven Martel.Semantics.callable | the limits on a function the statement covers; a person must judge them, and all five built programs pass
unproven Martel.Semantics.checkProgram | runs the register checker on every function; allocation_preserves_behaviour, in another file, is about what it accepts
unproven Martel.Semantics.dropArguments | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: removing stack arguments after a call
unproven Martel.Semantics.enterAligned | part of the meaning a call is compared with: a function starts with fresh registers and all its arguments, or the step is undefined
unproven Martel.Semantics.entryOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: the start of a function
unproven Martel.Semantics.epilogueOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: restoring registers and the stack
unproven Martel.Semantics.growBy | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: making room on the stack
unproven Martel.Semantics.instReprCodePlace.repr | printing Lean derives, for error messages of the test program
unproven Martel.Semantics.instReprSpot.repr | printing Lean derives, for error messages of the test program
unproven Martel.Semantics.loadArguments | part of the machine model, not code martel emits: the launch puts main's arguments in registers
unproven Martel.Semantics.locOf | looks up the register or slot of a value
unproven Martel.Semantics.machine | part of the machine model, not code martel emits: the whole machine
unproven Martel.Semantics.meaning | part of the meaning a call is compared with: the whole run
unproven Martel.Semantics.meaningStep | part of the meaning a call is compared with: one step
unproven Martel.Semantics.moveOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: moves that happen at once
unproven Martel.Semantics.movesGo | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: moves that happen at once, one after another
unproven Martel.Semantics.orBadAddress | part of the machine model, not code martel emits: a failed memory access is an undefined step
unproven Martel.Semantics.outgoingBytes | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: the bytes stack arguments take
unproven Martel.Semantics.paramOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: moving parameters to where the function keeps them
unproven Martel.Semantics.paramPlaces | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: where each parameter arrives and is kept
unproven Martel.Semantics.prologueOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: saving registers and making the frame
unproven Martel.Semantics.rbp | the number of the frame pointer register
unproven Martel.Semantics.rcOps | the slow path of the reference-count helper as the model runs it; the real helper's fast path is left out and nothing proves the two agree
unproven Martel.Semantics.resultOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: storing a call's result, or returning it at once
unproven Martel.Semantics.returnOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: a return
unproven Martel.Semantics.returnsAtOnce | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: whether a result is returned by the next instruction
unproven Martel.Semantics.rsp | the number of the stack pointer register
unproven Martel.Semantics.savedAroundRc | the registers the reference-count helper saves, in order; nothing proves the real helper saves the same
unproven Martel.Semantics.siteOps | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: each call, return and constant
unproven Martel.Semantics.stackArguments | lists what martel should emit; EmittedByMartel says so and is unproven, `martel-semantics calls` compares it with the real bytes: arguments after the sixth
unproven Martel.SemanticsRun.machineOf | test program: the machine for a loaded program, with its operations looked up in a table
unproven Martel.SemanticsRun.runSystem | test program: steps a system up to a limit; a wrong run would show as a difference from the processor
unproven Martel.SemanticsRun.tabled | test program: the same operations kept in tables for speed; nothing proves the tables equal
"

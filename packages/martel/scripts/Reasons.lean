def reasons : String := "
unproven Martel.Ir.instBEqInst.beq | equality Lean derives field by field; the model finds a branch's label with it and the counting functions are compared with it; `martel check` tests that a changed one is refused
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
unproven Martel.Semantics.Mach.recount | part of the machine model, not code martel emits: changes the count in an object's header
unproven Martel.Semantics.Mach.reg | part of the machine model, not code martel emits: reads a register
unproven Martel.Semantics.Mach.resume | part of the machine model, not code martel emits: continues after a reply from the kernel
unproven Martel.Semantics.Mach.setReg | part of the machine model, not code martel emits: writes a register
unproven Martel.Semantics.Mach.skip | part of the machine model, not code martel emits: jumps over the next few operations
unproven Martel.Semantics.Mach.slot | part of the machine model, not code martel emits: the address of a stack slot
unproven Martel.Semantics.Mach.sp | part of the machine model, not code martel emits: the stack pointer
unproven Martel.Semantics.Mach.step | part of the machine model, not code martel emits: one step
unproven Martel.Semantics.Mach.writeV | part of the machine model, not code martel emits: writes a value to the register or slot it was given
unproven Martel.Semantics.Memory.apart | part of the machine model, not code martel emits: whether unmapping a range leaves the stack alone
unproven Martel.Semantics.Memory.put | part of the machine model, not code martel emits: a store that may touch any part of the stack
unproven Martel.Semantics.Memory.putWords | part of the machine model, not code martel emits: several stores in a row
unproven Martel.Semantics.Memory.whole | part of the machine model, not code martel emits: memory with the whole stack readable
unproven Martel.Semantics.Op.bytes | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the length of one operation, so a jump knows how far to go
unproven Martel.Semantics.Op.emit | maps an operation to the existing encoder; that the bytes decode to the operation is a later piece and unproven
unproven Martel.Semantics.Op.returns | part of the machine model, not code martel emits: which operations push a return address
unproven Martel.Semantics.Result.reached | renames the cases of one result type to another
unproven Martel.Semantics.allHeld | used only by the check of real linked files: whether every return address of a program leads back to its own place; bent_distinct proves that this gives Distinct
unproven Martel.Semantics.argumentLoads | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: arguments into registers
unproven Martel.Semantics.argumentOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: all arguments of a call
unproven Martel.Semantics.argumentRegisters | the six argument registers of the calling convention, in order
unproven Martel.Semantics.argumentsOf | the values a call passes, read from the argument table
unproven Martel.Semantics.assemble | collects the listed operations of a program; EmittedByMartel ties each function's start, each site and the helpers to martel's emitters one piece at a time and is proven, and does not cover how the pieces are ordered and linked
unproven Martel.Semantics.callable | the limits on a function the statement covers; a person must judge them, and all five built programs pass
unproven Martel.Semantics.checkProgram | runs the register checker on every function; allocation_preserves_behaviour, in another file, is about what it accepts
unproven Martel.Semantics.ctorOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the constructor helper, which unpacks three fields and jumps to the allocator
unproven Martel.Semantics.decFunctionStart | the start a program's own decrement function must have for Supported; `martel-semantics calls` finds it in the five built programs, and nothing proves the lowering always writes it
unproven Martel.Semantics.dropArguments | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: removing stack arguments after a call
unproven Martel.Semantics.emitBlocks | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: labelled blocks, one after another
unproven Martel.Semantics.emitOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: a list of operations, with the jumps between them
unproven Martel.Semantics.enterAligned | part of the meaning a call is compared with: a function starts with fresh registers and all its arguments, or the step is undefined
unproven Martel.Semantics.entryOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the start of a function
unproven Martel.Semantics.epilogueOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: restoring registers and the stack
unproven Martel.Semantics.growBy | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: making room on the stack
unproven Martel.Semantics.heldAt | used only by the check of real linked files: whether the return addresses of one block lead back to it; heldAt_get proves what it means
unproven Martel.Semantics.helperBlocks | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the helpers a program gets for the registers it uses
unproven Martel.Semantics.incFunction | the body a program's own increment function must have for Supported; `martel-semantics calls` finds it in the five built programs, and nothing proves the lowering always writes it
unproven Martel.Semantics.instReprCodePlace.repr | printing Lean derives, for error messages of the test program
unproven Martel.Semantics.instReprSpot.repr | printing Lean derives, for error messages of the test program
unproven Martel.Semantics.loadArguments | part of the machine model, not code martel emits: the launch puts main's arguments in registers
unproven Martel.Semantics.locOf | looks up the register or slot of a value
unproven Martel.Semantics.lockedCountFull | part of the meaning, not code martel emits: raising an object's count of 4,294,967,295 while threads may run is undefined, because there the helper and the increment function differ; full_count_helper_differs_from_function shows it
unproven Martel.Semantics.machine | part of the machine model, not code martel emits: the whole machine
unproven Martel.Semantics.martelHelpers | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the three kinds of helper, or none
unproven Martel.Semantics.meaning | part of the meaning a call is compared with: the whole run
unproven Martel.Semantics.meaningStep | part of the meaning a call is compared with: one step
unproven Martel.Semantics.moveOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: moves that happen at once
unproven Martel.Semantics.movesGo | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: moves that happen at once, one after another
unproven Martel.Semantics.orBadAddress | part of the machine model, not code martel emits: a failed memory access is an undefined step
unproven Martel.Semantics.outgoingBytes | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the bytes stack arguments take
unproven Martel.Semantics.paramOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: moving parameters to where the function keeps them
unproven Martel.Semantics.paramPlaces | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: where each parameter arrives and is kept
unproven Martel.Semantics.prologueOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: saving registers and making the frame
unproven Martel.Semantics.rbp | the number of the frame pointer register
unproven Martel.Semantics.rcOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: one register's reference-count helper, its fast path included; only a decrement goes on to the shared freeing call, an increment never calls
unproven Martel.Semantics.resultOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: storing a call's result, or returning it at once
unproven Martel.Semantics.returnOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: a return
unproven Martel.Semantics.returnsAtOnce | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: whether a result is returned by the next instruction
unproven Martel.Semantics.rsp | the number of the stack pointer register
unproven Martel.Semantics.savedAroundRc | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the registers saved around the shared freeing call, in order
unproven Martel.Semantics.siteOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: each call, return and constant
unproven Martel.Semantics.slowOps | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: the one shared block that frees an object, with its single call
unproven Martel.Semantics.stackArguments | lists what martel should emit; EmittedByMartel says so and is proven, `martel-semantics calls` compares it with the real bytes: arguments after the sixth
unproven Martel.SemanticsRun.machineOf | test program: the machine for a loaded program, with its operations looked up in a table
unproven Martel.SemanticsRun.runSystem | test program: steps a system up to a limit; a wrong run would show as a difference from the processor
unproven Martel.SemanticsRun.tabled | test program: the same operations kept in tables for speed; nothing proves the tables equal
unproven Martel.LeanIr.buildRename | runtime code martel emits; scripts/TrustTest.lean run with a martel that martel built exercises it
unproven Martel.LeanIr.buildChmod | runtime code martel emits; scripts/TrustTest.lean run with a martel that martel built exercises it
unproven Martel.Build.leanAt | only fills in a record from the parts of a Lean install
unproven Martel.Build.pinned | reads one line of the record made when martel was built; scripts/TrustTest.lean runs what depends on it
unproven Martel.Build.probeExporter | only reads; scripts/TrustTest.lean runs a build with a planted exporter
unproven Martel.Build.verifyLean | only reads and compares digests; no test changes a Lean install in place
unproven MartelDigest.word | packs eight bytes into one word
unproven MartelDigest.words | a 64-bit digest for spotting changed files, not a proof of sameness
unproven MartelDigest.ofBytes | a 64-bit digest for spotting changed files; scripts/TrustTest.lean checks that swaps are caught
unproven MartelDigest.ofFile | only reads a file and digests it
unproven MartelDigest.ofToolchain | only reads the files of a Lean install and digests them
unproven MartelDigest.toolchainFiles | the list of files of a Lean install that are digested
unproven MartelPins.text | text written when martel is built
unproven main of MartelPinTool | prints the record of the Lean and exporter martel is built with
unproven Martel.LeanIr.buildGiveBack | runtime code martel emits; the memory step of scripts/DiffTest.lean fills, checks and frees random blocks and measures what is given back
unproven Martel.LeanIr.buildSweep | runtime code martel emits; the memory step of scripts/DiffTest.lean fills, checks and frees random blocks and measures what is given back
unproven Martel.LeanIr.buildTakeUnits | runtime code martel emits; the memory step of scripts/DiffTest.lean fills, checks and frees random blocks and measures what is given back
unproven Martel.LeanIr.emitNewChunk | runtime code martel emits; the memory step of scripts/DiffTest.lean fills, checks and frees random blocks and measures what is given back
unproven Martel.LeanIr.emitPutBack | runtime code martel emits; the memory step of scripts/DiffTest.lean fills, checks and frees random blocks and measures what is given back
unproven Martel.LeanIr.emitPlace | runtime code martel emits; the memory step of scripts/DiffTest.lean fills, checks and frees random blocks and measures what is given back
unproven Martel.LeanIr.emitUnitOf | runtime code martel emits; the memory step of scripts/DiffTest.lean fills, checks and frees random blocks and measures what is given back
unproven Martel.LeanIr.buildWait | runtime code martel emits: poll, with a sweep once 20 ms pass without an event; the memory step of scripts/DiffTest.lean runs it
unproven Martel.LeanIr.emitSpanBits | emitSpanBits_computes in Martel/Semantics/Heap.lean proves which bits the emitted instructions give
unproven Martel.LeanIr.emitWholePages | emitWholePages_computes in Martel/Semantics/Heap.lean proves which bits the emitted instructions give
unproven Martel.LeanIr.emitSpare | emitSpare_computes and spare_isSet in Martel/Semantics/Heap.lean prove that only pages without a used unit are given back
unproven Martel.LeanIr.takeRoom | takeRoom_reserves in Martel/Semantics/Search.lean proves that it reserves at least the bytes its type names; the address is private to Martel/PathBuf.lean, so nothing else can write through it
unproven Martel.LeanIr.emitPathByte | path_bytes_stay_in_their_room in Martel/Semantics/Search.lean proves that its one store lands inside what takeRoom reserved. Only tests hold that the search puts the right bytes in the right order, and that its path ends with a zero byte
unproven Martel.LeanIr.emitExec | execve, then /bin/sh for a file without a #! line; scripts/cases/ScriptIO.lean and PathSearchIO.lean compare it with stock Lean
unproven Martel.LeanIr.emitPathExec | emitPathExec_writes_elsewhere in Martel/Semantics/Search.lean proves that its stores go to the argument list and to eight bytes of their own; that Linux only reads the path is trusted
unproven Martel.LeanIr.pathBytes | a number: the bytes of the longest path Linux takes, its end included
unproven Martel.LeanIr.bssChunks | where the runtime keeps its first chunk
unproven Martel.LeanIr.bssSearch | where the runtime keeps the place its next search starts
unproven Martel.LeanIr.bssUnitsUsed | where the runtime counts the units in use
unproven Martel.LeanIr.bssUnitsLeft | where the runtime counts down to its next sweep
unproven Martel.LeanIr.bssUnitsNew | where the runtime counts units taken since it last gave memory back
unproven Martel.LeanIr.unitBytes | a number: the bytes of one unit
unproven Martel.LeanIr.unitFree | a number: place of the free count in a unit
unproven Martel.LeanIr.unitBlocks | a number: place of the block count in a unit
unproven Martel.LeanIr.unitChunk | a number: place of the chunk's address in a unit
unproven Martel.LeanIr.smallMax | a number: the largest block that shares a unit
unproven Martel.LeanIr.smallClasses | a number: how many sizes share a unit
unproven Martel.LeanIr.spanMax | a number: the largest block kept in a chunk
unproven Martel.LeanIr.classes | a number: how many lists of free blocks there are
unproven Martel.LeanIr.largeCache | a number: the bytes of large blocks kept for reuse
unproven Martel.LeanIr.chunkWords | a number: 64 units per word of a chunk's table
unproven Martel.LeanIr.chunkBytes | a number: the bytes of a chunk
unproven Martel.LeanIr.chunkUsed | a number: place of the used bits in a chunk
unproven Martel.LeanIr.chunkTouched | a number: place of the touched bits in a chunk
unproven Martel.LeanIr.chunkHead | a number: the bits of the units a chunk's own table takes
unproven Martel.LeanIr.sweepLeast | a number: units handed out before a sweep is worth it
unproven Martel.LeanIr.sweepShift | a number: the share of the units in use that is handed out before the next sweep
unproven Martel.LeanIr.hugeLeast | a number: units in use before huge pages are asked for
unproven Martel.LeanIr.restLeast | a number: units taken before giving back is worth it
unproven Martel.LeanIr.restAfter | a number: milliseconds without an event that count as quiet
"

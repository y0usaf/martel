import Lean
import Martel.Frozen
import Martel.Semantics.Allocation

open Lean Martel.Frozen

def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

def usedBy : ConstantInfo → Array Name
  | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo i => i.type.getUsedConstants.push i.induct
  | .recInfo i => i.type.getUsedConstants ++ i.all.toArray ++ i.rules.toArray.flatMap (·.rhs.getUsedConstants)
  | .defnInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants
  | .thmInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants
  | .opaqueInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants
  | .axiomInfo i => i.type.getUsedConstants
  | .quotInfo i => i.type.getUsedConstants

def reach (next : Name → Array Name) (start : Name) (fuel : Nat) : Array Name := Id.run do
  let mut seen : NameSet := NameSet.empty.insert start
  let mut order : Array Name := #[start]
  for i in [0:fuel] do
    let some n := order[i]? | break
    for u in next n do
      unless seen.contains u do
        seen := seen.insert u
        order := order.push u
  return order

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let frozen := frozenFiles.map (·.module.toName)
  let fromRepo (m : Name) : Bool := !toolchainRoots.contains m.getRoot
  let start := frozenStatement.toName
  let some home := env.getModuleIdxFor? start | throwError "{start} not found"
  let consts := reach (fun n => ((env.find? n).map usedBy).getD #[]) start (env.constants.fold (fun n _ _ => n + 1) 0)
  for m in frozen do
    unless mods.contains m do throwError "frozen module {m} is not loaded"
  let mut listed : Array (Name × Name) := #[]
  for n in consts do
    let some i := env.getModuleIdxFor? n | throwError "{n} has no module"
    let m := mods[i.toNat]!
    if fromRepo m then
      listed := listed.push (m, n)
      unless frozen.contains m do logError m!"the statement reaches {n}, which is in the unfrozen module {m}"
  let importsOf (m : Name) : Array Name :=
    match env.getModuleIdx? m with
    | some i => (env.header.moduleData[i.toNat]!.imports.map (·.module)).filter fromRepo
    | none => #[]
  let loaded := reach importsOf mods[home.toNat]! mods.size
  for m in loaded do
    unless frozen.contains m do logError m!"the statement imports the unfrozen module {m}"
  if (← MonadLog.hasErrors) then return
  IO.println s!"{closureOk}: {listed.size} repo constants reached, all in {loaded.size} frozen files"
  for f in frozen do
    let names := (listed.filter (·.1 == f)).map (·.2.toString)
    IO.println s!"{f} ({names.size}): {" ".intercalate (names.qsort (· < ·)).toList}"

import Martel.BuildCache
import Martel.BuildGraph

namespace Martel.Frozen

open Martel.BuildCache Martel.BuildGraph

structure FrozenFile where
  module : String
  path : String
  sha256 : String
  deriving Inhabited

def frozenStatement : String := "Martel.Semantics.AllocationPreservesBehaviour"

def frozenFiles : Array FrozenFile := #[
  ⟨"Martel.Prim", "Martel/Prim.lean",
    "f886e40318db775a8b1cf4c8f0f9f3421a8fbe5d0e4d1da897e2f2a8fb0fc73b"⟩,
  ⟨"Martel.Ir", "Martel/Ir.lean",
    "926ac3e66e3119f172e68c6924dfeff41b3bed777cd5417f373c98d54aedaaa5"⟩,
  ⟨"Martel.RegAlloc", "Martel/RegAlloc.lean",
    "5f9c24235891f7e881918da115532d5f6c40bc064e78238fd6823b1df09b527d"⟩,
  ⟨"Martel.RegCheck", "Martel/RegCheck.lean",
    "7ceb40c69b8cb2d9b5182836891fe056ba9bf3b36a6c4e1f56f0d91da55b2025"⟩,
  ⟨"Martel.Semantics.Base", "Martel/Semantics/Base.lean",
    "1634a513c40612aa818c5c38e90af83de6a642a1b3060ee86b6b5e48ec103f68"⟩,
  ⟨"Martel.Semantics.Instr", "Martel/Semantics/Instr.lean",
    "eb96522db5f4a9005c275236d7c6122d6dd8a7462d95636b37528116424d3101"⟩,
  ⟨"Martel.Semantics.Files", "Martel/Semantics/Files.lean",
    "0bd212c4ccdc874615c97229246f931dcb1c23e1fe12d64a291621428c83a5fb"⟩,
  ⟨"Martel.Semantics.Allocation", "Martel/Semantics/Allocation.lean",
    "cce90ccd9bd5b640ca39f80cb8fb4a2eca629c0f33ed3c7be9f0fd8e242871e5"⟩
]

def closureOk : String := "frozen closure ok"

def checkFrozenFiles (pkgDir : String) : IO (Array String) := do
  let mut errs : Array String := #[]
  for f in frozenFiles do
    let full := joinPath pkgDir f.path
    if ← isFilePath full then
      let got := sha256Hex (← IO.FS.readBinFile full)
      if got != f.sha256 then
        errs := errs.push s!"{full}: frozen file changed: sha256 is {got}, Martel/Frozen.lean says {f.sha256}"
    else errs := errs.push s!"{full}: frozen file is missing"
  return errs

end Martel.Frozen

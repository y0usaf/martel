import Martel.Emit

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

theorem emitted_within_limits {funcs : Array IrFunc} {order : Array Nat} {nRt : Nat} {mainId : UInt32} {mainPlen : UInt8}
    {rc : Option RtStubs} {rodata : ByteArray} {bssLen mainStack : Nat} {names : Array String} {limits : SizeLimits}
    {out : ByteArray × Nat × Array FuncStat}
    (h : emitProgram funcs order nRt mainId mainPlen rc rodata bssLen mainStack names limits = .ok out) :
    small limits (onlyEmitted funcs order) = true ∧ countsAsUsual (onlyEmitted funcs order) rc = true ∧
    ∀ i (hi : i < (onlyEmitted funcs order).size) pc, pc < (onlyEmitted funcs order)[i].insts.size → ∀ target counts,
      argumentCounts rc (onlyEmitted funcs order)[i] pc = some (target, counts) →
        ∀ n ∈ counts, (arrGetD (onlyEmitted funcs order) target.toNat {}).params.size ≤ n := by
  unfold emitProgram at h
  dsimp only at h
  split at h
  · cases h
  · rename_i accepted; exact refusal_none accepted

end Martel.Semantics

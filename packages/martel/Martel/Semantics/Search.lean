import Martel.RtIoProc
import Martel.Semantics.Instr

namespace Martel.Semantics.Search

open Martel.Ir Martel.LeanIr Martel.Semantics

theorem emitPathByte_inside (b : IrBld) (buf at_ byte : VReg) (full : UInt32) (hb : buf.isNone = false) (ha : at_.isSome = true) :
    ∃ guard write, (emitPathByte buf at_ byte full b).2.insts.toList = b.insts.toList ++ [guard, write] ∧
      ∀ p m base args read start i w, read buf = .ok (.word start) → read at_ = .ok (.word i) → read byte = .ok (.word w) →
        (pathBytes ≤ i.toNat ∧ eval p m base args read guard = .ok (.goto full)) ∨
        (i.toNat < pathBytes ∧ eval p m base args read guard = .ok .next ∧
          eval p m base args read write = .ok (.store (start + i) 1 w)) := by
  refine ⟨.branchICmpImm .uge at_ (I32.ofInt pathBytes) full,
    .store .u8 { base := buf, index := at_, disp := I32.ofInt 0, scale := 1 } byte, ?_, ?_⟩
  · obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
    simp [emitPathByte, Bld.brCmpImm, Bld.storeIdx, Bld.emit, Bind.bind, StateT.bind]
  · intro p m base args read start i w h1 h2 h3
    have size : immWord (I32.ofInt pathBytes) = 4096 := by decide
    have zero : immWord (I32.ofInt 0) = 0 := by decide
    have le : (4096 : Word) ≤ i ↔ pathBytes ≤ i.toNat := UInt64.le_iff_toNat_le
    by_cases h : pathBytes ≤ i.toNat
    · exact .inl ⟨h, by simp [eval, readWord, h2, size, compare, branch, le, h, Bind.bind, Except.bind, pure, Except.pure]⟩
    · exact .inr ⟨by omega, by simp [eval, readWord, h2, size, compare, branch, le, h, Bind.bind, Except.bind, pure, Except.pure],
        by simp [eval, effectiveAddress, scaledIndex, scaleFactor, readWord, hb, ha, h1, h2, h3, zero, StoreKind.bytes, Bind.bind, Except.bind, pure, Except.pure]⟩

end Martel.Semantics.Search

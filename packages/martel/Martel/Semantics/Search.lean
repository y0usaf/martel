import Martel.PathBuf
import Martel.Semantics.Instr

namespace Martel.Semantics.Search

open Martel Martel.Ir Martel.LeanIr Martel.Semantics

theorem rounded (x : UInt32) : x.toNat ≤ (x &&& u32Not 7).toNat + 7 := by
  have parts : (x &&& u32Not 7) + (x &&& 7) = x := by
    apply UInt32.toBitVec_inj.mp
    have m : (u32Not 7).toBitVec = ~~~(7 : UInt32).toBitVec := by decide
    rw [UInt32.toBitVec_add, UInt32.toBitVec_and, UInt32.toBitVec_and, m]
    generalize (7 : UInt32).toBitVec = k
    rw [BitVec.add_eq_or_of_and_eq_zero] <;> ext i hi <;> simp <;> cases x.toBitVec[i] <;> cases k[i] <;> simp
  have small : (x &&& 7).toNat ≤ 7 := by rw [UInt32.toNat_and]; exact Nat.and_le_right
  have := congrArg UInt32.toNat parts
  rw [UInt32.toNat_add] at this
  omega

theorem takeRoom_reserves (b : IrBld) (size : Nat) (fits : b.stackBytes.toNat + size + 7 < 4294967296) :
    ∃ r off, (takeRoom size b).1.At r ∧ (takeRoom size b).2.insts.toList = b.insts.toList ++ [.stackAddr r off] ∧
      b.stackBytes.toNat ≤ off.toNat ∧ off.toNat + size ≤ (takeRoom size b).2.stackBytes.toNat := by
  obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
  refine ⟨⟨vc.size.toUInt32⟩, sb, rfl, ?_, Nat.le_refl _, ?_⟩
  · simp [takeRoom, Bld.stackAddr, Bld.allocStack, Bld.withDst, Bld.allocI64, Bld.alloc, Bld.emit, Bind.bind, StateT.bind, pure, StateT.pure]
  · show sb.toNat + size ≤ (sb + ((size.toUInt32 + 7) &&& (u32Not 7))).toNat
    have up := rounded (size.toUInt32 + 7)
    have small : size.toUInt32.toNat = size := by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']; simp only at fits; omega
    have seven : (size.toUInt32 + 7).toNat = size + 7 := by rw [UInt32.toNat_add, small]; simp only at fits; exact Nat.mod_eq_of_lt (show size + 7 < 4294967296 by omega)
    have less : ((size.toUInt32 + 7) &&& u32Not 7).toNat ≤ size + 7 := by rw [UInt32.toNat_and, seven]; exact Nat.and_le_left
    simp only at fits
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem path_bytes_stay_in_their_room (b₀ b : IrBld) (at_ byte : VReg) (full : UInt32) (ha : at_.isSome = true)
    (fits : b₀.stackBytes.toNat + pathBytes + 7 < 4294967296) :
    ∃ r off guard write, (takeRoom pathBytes b₀).2.insts.toList = b₀.insts.toList ++ [.stackAddr r off] ∧
      (emitPathByte (takeRoom pathBytes b₀).1 at_ byte full b).2.insts.toList = b.insts.toList ++ [guard, write] ∧
      ∀ p m base args read i w, r.isNone = false → base + (takeRoom pathBytes b₀).2.stackBytes.toNat < 18446744073709551616 →
        eval p m base args read (.stackAddr r off) = .ok (.write r (.word (base + off.toNat).toUInt64)) ∧
        (read r = .ok (.word (base + off.toNat).toUInt64) → read at_ = .ok (.word i) → read byte = .ok (.word w) →
          eval p m base args read guard = .ok (.goto full) ∨
          eval p m base args read guard = .ok .next ∧ ∃ a, eval p m base args read write = .ok (.store a 1 w) ∧
            base + b₀.stackBytes.toNat ≤ a.toNat ∧ a.toNat < base + (takeRoom pathBytes b₀).2.stackBytes.toNat) := by
  obtain ⟨r, off, at_r, made, low, high⟩ := takeRoom_reserves b₀ pathBytes fits
  refine ⟨r, off, .branchICmpImm .uge at_ (I32.ofInt pathBytes) full,
    .store .u8 { base := r, index := at_, disp := I32.ofInt 0, scale := 1 } byte, made, ?_, ?_⟩
  · obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
    simp only [Room.At] at at_r
    simp [emitPathByte, at_r, Bld.brCmpImm, Bld.storeIdx, Bld.emit, Bind.bind, StateT.bind]
  · intro p m base args read i w hb top
    refine ⟨rfl, fun h1 h2 h3 => ?_⟩
    have size : immWord (I32.ofInt pathBytes) = 4096 := by decide
    have zero : immWord (I32.ofInt 0) = 0 := by decide
    have le : (4096 : Word) ≤ i ↔ pathBytes ≤ i.toNat := UInt64.le_iff_toNat_le
    by_cases h : pathBytes ≤ i.toNat
    · exact .inl (by simp [eval, readWord, h2, size, compare, branch, le, h, Bind.bind, Except.bind, pure, Except.pure])
    · refine .inr ⟨by simp [eval, readWord, h2, size, compare, branch, le, h, Bind.bind, Except.bind, pure, Except.pure],
        (base + off.toNat).toUInt64 + i, by simp [eval, effectiveAddress, scaledIndex, scaleFactor, readWord, hb, ha, h1, h2, h3, zero, StoreKind.bytes, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
      have sum : ((base + off.toNat).toUInt64 + i).toNat = base + off.toNat + i.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
      omega

theorem emitPathExec_writes_elsewhere (b : IrBld) (argv_buf argv_ptr envp cmd : VReg) (buf : Room pathBytes) :
    ∃ sh, .stackAddr sh b.stackBytes ∈ (emitPathExec argv_buf argv_ptr envp cmd buf b).2.insts.toList ∧
      ∀ i ∈ (emitPathExec argv_buf argv_ptr envp cmd buf b).2.insts.toList, i ∈ b.insts.toList ∨ match i with
        | .store _ to _ => to.base = argv_buf ∨ to.base = sh
        | .label _ | .mov .. | .constI64 .. | .branchICmpImm .. | .stackAddr .. | .syscall .. => True
        | _ => False := by
  obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
  refine ⟨⟨((vc.push .gpr).push .gpr).size.toUInt32⟩, ?_⟩
  simp +contextual [emitPathExec, emitExec, Bld.syscall, Bld.pushArgs, Bld.freshLbl, Bld.label, Bld.brCmpImm, Bld.allocStack,
    Bld.stackAddr, Bld.cI64, Bld.store, Bld.mov, Bld.withDst, Bld.allocI64, Bld.alloc, Bld.emit, Bind.bind, StateT.bind, pure,
    StateT.pure, Ty.regClass, or_imp]

end Martel.Semantics.Search

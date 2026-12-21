-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Cycle

/-! Address computations in ordinary user mode: their checks pass in the lower half. -/

@[expose] public section
namespace X86.User
open Sem
open Segmentation (longModeBase canonical canonicalRange canonicalBase untag)
variable {size : Nat} {h : UserConfig} {r : Regs} {env : Env} {seg : Seg} {offset la : U64}
  {kind : AccessKind}

/-! ## From offsets to linear addresses -/

theorem canonical_high {a : U64} (high : 2 ^ 64 - 2 ^ 47 ≤ a.toNat) : canonical r a = true := by
  have low : (~~~a).toNat < 2 ^ 47 := by
    unfold Bits.toNat at *
    rw [BitVec.toNat_not]
    omega
  have flipped := canonical_low (r := r) low
  rwa [canonical, canonicalAt, BitVec.not_not, Bool.or_comm] at flipped

theorem toNat_add {k : Nat} (low : la.toNat + k < 2 ^ 47) :
    (la + Bits.ofNat 64 k).toNat = la.toNat + k := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem last_low (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
    (la + Bits.ofNat 64 (size - 1)).toNat < 2 ^ 47 := by
  rw [toNat_add (by omega)]
  omega

theorem canonicalRange_low (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
    canonicalRange r la size = true := by
  rw [canonicalRange, canonical_low (by omega), canonical_low (last_low low some)]
  rfl

theorem sext_low (low : la.toNat < 2 ^ 47) : Bits.sext 64 (la.slice 0 63) = la := by
  have sign : BitVec.msb (BitVec.setWidth 63 la) = false := by
    rw [BitVec.msb_setWidth]
    exact Nat.testBit_lt_two_pow (Nat.lt_trans low (by omega))
  rw [Bits.sext, Bits.slice, Bits.zext, BitVec.ushiftRight_zero,
    BitVec.signExtend_eq_setWidth_of_msb_false sign]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  unfold Bits.toNat at low
  omega

theorem clearTop_low (low : la.toNat < 2 ^ 47) : la.setBit 63 false = la := by
  have top : la >>> 63 = 0#64 :=
    BitVec.eq_of_toNat_eq (Nat.shiftRight_eq_zero _ _ (Nat.lt_trans low (by omega)))
  rw [Bits.setBit, Bits.splice, Bits.slice, top]
  exact BitVec.xor_zero

theorem Ordinary.untag (o : Ordinary h r) (low : la.toNat < 2 ^ 47) : untag r la = la := by
  have ⟨tags, upper⟩ := Bool.or_eq_false_iff.1 o.system.noPointerMasking
  have ⟨wide, narrow⟩ := Bool.or_eq_false_iff.1 tags
  have start : r.tagStart la = 63 := by
    rw [Regs.tagStart, msb_low low, wide, narrow]
    rfl
  rw [Segmentation.untag, upper, start, sext_low low, msb_low low, clearTop_low low]
  rfl

theorem Ordinary.checkedData (o : Ordinary h r) (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
    Segmentation.checkedData r seg la size = .ret la := by
  have last := last_low low some

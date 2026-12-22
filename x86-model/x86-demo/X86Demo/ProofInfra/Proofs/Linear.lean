






















    (la + Bits.ofNat 64 (size - 1)).toNat < 2 ^ 47 := by
    (la + Bits.ofNat 64 k).toNat = la.toNat + k := by
    (span : Span la size) :
    (span : Span la size) : linearAddress seg offset size kind env r = .ret (la, r) := by
    (span : Span la size) : Sem.linearAligned seg offset size kind env r = .ret (la, r) :=
    attempt m env r = .ret (.inr a, r) := by
    BitVec.eq_of_toNat_eq (Nat.shiftRight_eq_zero _ _ (Nat.lt_trans low (by omega)))
    BitVec.signExtend_eq_setWidth_of_msb_false sign]
    canonicalRange r la size = true := by
    exact Nat.testBit_lt_two_pow (Nat.lt_trans low (by omega))
    Names r seg la size la :=
    o.checkedData span.low span.some, Segmentation.checked, canonicalRange_low span.low span.some]
    o.untag last, canonicalRange_low low some, canonical_low last, ordered]
    omega
    omega
    rfl
    rw [Bits.ule, leb_iff, toNat_add (by omega)]
    rw [BitVec.msb_setWidth]
    rw [BitVec.toNat_not]
    rw [Regs.tagStart, msb_low low, wide, narrow]
    Segmentation.checkedData r seg la size = .ret la := by
    Segmentation.linear r seg offset size kind = .ret la := by
    Segmentation.start r seg offset = longModeBase r seg + offset := by
    Sem.checkAlignment la size env r = .ret ((), r) := by
    unbased ▸ canonicalBase_zero⟩
    unfold Bits.toNat at *
  base : canonicalBase r (longModeBase r seg) = true
  bind_done (attempt_done (o.linear names span)) (bind_done o.checkAlignment rfl)
  exact bind_done (when_done (o.checkSeparation seg kind first last)) rfl
  exact BitVec.xor_zero
  exact ite_self _
  have first := msb_low (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right span.some) span.low)
  have flipped := canonical_low (r := r) low
  have last := last_low low some
  have last := msb_low (last_low span.low span.some)
  have low : (~~~a).toNat < 2 ^ 47 := by
  have ordered : la.ule (la + Bits.ofNat 64 (size - 1)) = true := by
  have sign : BitVec.msb (BitVec.setWidth 63 la) = false := by
  have start : r.tagStart la = 63 := by
  have top : la >>> 63 = 0#64 :=
  have ⟨_, upper⟩ := Bool.or_eq_false_iff.1 o.system.noPointerMasking
  have ⟨tags, upper⟩ := Bool.or_eq_false_iff.1 o.system.noPointerMasking
  have ⟨wide, narrow⟩ := Bool.or_eq_false_iff.1 tags
  iterate 2 refine bind_done (when_false (Bool.and_false _)) ?_
  linear : longModeBase r seg + offset = la
  low : la.toNat + size ≤ 2 ^ 47
  offset : canonicalRange r offset size = true
  omega
  omega
  omega
  refine bind_done (when_false (by rw [first, Bool.and_false])) ?_
  refine bind_done rfl (when_false ?_)
  refine bind_done rfl ?_
  refine bind_done rfl ?_
  refine bind_done rfl ?_
  refine BitVec.eq_of_toNat_eq ?_
  rfl
  rfl
  rfl
  rfl
  rfl
  rfl
  rw [Bits.setBit, Bits.splice, Bits.slice, top]
  rw [Bits.sext, Bits.slice, Bits.zext, BitVec.ushiftRight_zero,
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  rw [canonicalRange, canonical_low (by omega), canonical_low (last_low low some)]
  rw [checksAlignment, o.user.noAlignment, Bool.and_false]
  rw [done]
  rw [Segmentation.start, o.width, wrap64, o.long]
  rw [Segmentation.untag, upper, start, sext_low low, msb_low low, clearTop_low low]
  rw [toNat_add (by omega)]
  rwa [canonical, canonicalAt, BitVec.not_not, Bool.or_comm] at flipped
  simp only [o.segment names span, names.offset, names.base]
  simp only [Segmentation.checkedData, Segmentation.checked, o.untag (la := la) (by omega),
  simp only [Segmentation.linear, o.mode, Segmentation.flat, o.start, names.linear, upper,
  some : 0 < size
  split
  unfold Bits.toNat at *
  unfold Bits.toNat at low
  unfold canonicalBase
  {kind : AccessKind}
  · exact canonical_low (by decide)
  · rfl
  ⟨unbased ▸ BitVec.zero_add la, canonicalRange_low span.low span.some,
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## From offsets to linear addresses -/
/-! Address computations in ordinary user mode: their checks pass in the lower half. -/
/-- Some bytes in the lower half. -/
/-- The bytes at this offset in the segment are those at `la`. -/
@[expose] public section
end X86.User
module
namespace X86.User
open Segmentation (longModeBase canonical canonicalRange canonicalBase untag)
open Sem
public import X86Demo.ProofInfra.Proofs.Cycle
structure Names (r : Regs) (seg : Seg) (offset : U64) (size : Nat) (la : U64) : Prop where
structure Span (la : U64) (size : Nat) : Prop where
theorem attempt_done {α : Type} {m : Sem α} {a} (done : m env r = .ret (a, r)) :
theorem canonical_high {a : U64} (high : 2 ^ 64 - 2 ^ 47 ≤ a.toNat) : canonical r a = true := by
theorem canonicalBase_zero : canonicalBase r 0#64 = true := by
theorem canonicalRange_low (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
theorem clearTop_low (low : la.toNat < 2 ^ 47) : la.setBit 63 false = la := by
theorem last_low (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
theorem Names.flat (unbased : longModeBase r seg = 0#64) (span : Span la size) :
theorem Ordinary.checkAlignment (o : Ordinary h r) :
theorem Ordinary.checkedData (o : Ordinary h r) (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
theorem Ordinary.linear (o : Ordinary h r) (names : Names r seg offset size la)
theorem Ordinary.linearAligned (o : Ordinary h r) (names : Names r seg offset size la)
theorem Ordinary.segment (o : Ordinary h r) (names : Names r seg offset size la)
theorem Ordinary.start (o : Ordinary h r) :
theorem Ordinary.untag (o : Ordinary h r) (low : la.toNat < 2 ^ 47) : untag r la = la := by
theorem sext_low (low : la.toNat < 2 ^ 47) : Bits.sext 64 (la.slice 0 63) = la := by
theorem toNat_add {k : Nat} (low : la.toNat + k < 2 ^ 47) :
variable {size : Nat} {h : UserConfig} {r : Regs} {env : Env} {seg : Seg} {offset la : U64}

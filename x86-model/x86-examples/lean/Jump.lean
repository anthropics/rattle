-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module
public import X86.Arith.Scalar
open X86 Insn BitVec

/-- The condition of `jb` holds of the flags of `a - b` exactly when `a` is below `b`. -/
public theorem jb_after_cmp (a b : BitVec 64) (f : Flags) :
    Cond.below.holds (subFlags a b (a - b) f) = a.ult b := by
  have : a - b = a + ~~~b + (ofBool true).setWidth 64 := by
    rw [BitVec.sub_eq_add_neg, neg_eq_not_add, BitVec.add_assoc]; rfl

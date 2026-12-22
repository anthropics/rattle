





    (stored : ∀ p ∈ q.pieces top, read.Contains p.1 p.2) :
    aligned := by rw [rsp]; exact Nat.mul_mod_left _ _
    argBlockFirst := by rw [rsp]; unfold Args.rsp argBlock at *; omega
    execfn := by simpa [Auxv.Maps, Bits.ofNat, fullAuxv] using fun a b h => (keys a b h).2.2.2 }⟩
    holdsArgBlock := by rw [rsp]; exact stored.1
    holdsExtras := stored.2.1
    holdsStrings := stored.2.2.1
    Initial read (.ofNat 64 (q.rsp top)) q.path q.args q.env (q.fullAuxv top) := by
    Nat.mod_eq_of_lt (by unfold Args.rsp; omega)
    noZeroByte := fun s h => by simpa using noZero s h
    noZeroKey := by simpa [fullAuxv] using fun a b h => (keys a b h).1
    platform := by simpa [Auxv.Maps, Bits.ofNat, fullAuxv] using fun a b h => (keys a b h).2.1
    random := by simpa [Auxv.Maps, Bits.ofNat, fullAuxv] using fun a b h => (keys a b h).2.2.1
    stringsLast := by unfold Args.rsp at room; omega
  exact ⟨q.layout top, {
  have extras : (q.layout top).randomAndPlatform.length = 23 := rfl
  have random : (q.layout top).randomAddr = (q.layout top).stringsAddr / 16 * 16 - 23 := rfl
  have rsp : (Bits.ofNat 64 (q.rsp top)).toNat = q.rsp top :=
  have strings : (q.layout top).stringsAddr ≤ top - 8 := Nat.sub_le _ _
  obtain ⟨⟨⟨noZero, keys⟩, room⟩, small⟩ := valid
  simp at keys
  simp only [Args.valid, Bool.and_eq_true, List.all_eq_true, ltb_iff] at valid
  simp only [pieces, List.forall_mem_cons] at stored
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Memory that holds the pieces of a valid request is an `Initial` stack. -/
@[expose] public section
attribute [local simp] AT_NULL AT_PLATFORM AT_RANDOM AT_EXECFN
end X86.User.Linux.Stack.Args
module
namespace X86.User.Linux.Stack.Args
public import X86User.Exec.Stack
theorem initial {read : ByteView} (valid : q.valid top = true)
variable (q : Args) (top : Nat)

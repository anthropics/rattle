-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.VmxValid

/-! Intel does not document how a VMCS is stored. Here each field has a word of its own. -/
namespace X86.Boot
open Insn
variable {kept : Nat → Bits 64} {v w : Vmcs} {fs : List Nat}

def pack (kept : Nat → Bits 64) (v : Vmcs) : List Nat → Nat
  | [] => 0
  | f :: fs => (v.get f &&& kept f).toNat + 2 ^ 64 * pack kept v fs

def unpack (kept : Nat → Bits 64) : List Nat → Nat → List (Nat × Bits 64)
  | [], _ => []
  | f :: fs, x => (f, BitVec.ofNat 64 x &&& kept f) :: unpack kept fs (x / 2 ^ 64)

def stored (fs : List Nat) (f : Nat) : Bits 64 :=
  if f ∈ fs then bitsBelow (Vmcs.width f) else 0#64

def layout (capability : Nat → Bits 64) (fs : List Nat) : VmxSupport where
  capability
  kept := stored fs
  undocumented _ := false
  write v _ := BitVec.ofNat _ (pack (stored fs) v fs)
  read image :=
    let held := unpack (stored fs) fs image.toNat
    ⟨held, image != BitVec.ofNat _ (pack (stored fs) ⟨held, false⟩ fs)⟩

theorem pack_lt : pack kept v fs < 2 ^ (64 * fs.length) := by
  induction fs with
  | nil => simp [pack]
  | cons f fs ih =>
    have : (v.get f &&& kept f).toNat < 2 ^ 64 := BitVec.isLt _
    rw [pack, List.length_cons, Nat.mul_succ, Nat.pow_add]
    omega

theorem pack_congr (h : ∀ f ∈ fs, v.get f &&& kept f = w.get f &&& kept f) :
    pack kept v fs = pack kept w fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [pack, pack, h f (.head _), ih fun g m => h g (.tail _ m)]

theorem get_unpack (f b) : Vmcs.get ⟨unpack kept fs (pack kept v fs), b⟩ f =
    if f ∈ fs then v.get f &&& kept f else 0#64 := by
  induction fs with
  | nil => rfl

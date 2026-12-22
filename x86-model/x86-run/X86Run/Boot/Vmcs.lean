












      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, pack]; unfold Bits.toNat at *; omega)
      simp [get_unpack, m, BitVec.and_assoc]]
      v.get f &&& stored fs f &&& stored fs f
    (layout capability fs).Reads (layout capability fs) := by
    (listed : ∀ f ∈ fs, (f, true) ∈ c.listedFields) : c.ValidVmx := by
    by_cases same : f = g
    by_cases same : f = g
    exact bne_self_eq_false _
    have : (layout capability fs).regionBytes = 4096 := page
    have : (v.get f &&& kept f).toNat < 2 ^ 64 := BitVec.isLt _
    have low : BitVec.ofNat 64 (pack kept v (g :: fs)) = v.get g &&& kept g :=
    have lt : (v.get g &&& kept g).toNat < 2 ^ 64 := BitVec.isLt _
    have rest : pack kept v (g :: fs) / 2 ^ 64 = pack kept v fs := by rw [pack]; omega
    if f ∈ fs then v.get f &&& kept f else 0#64 := by
    let held := unpack (stored fs) fs image.toNat
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le pack_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
    pack kept v fs = pack kept w fs := by
    rw [pack, List.length_cons, Nat.mul_succ, Nat.pow_add]
    rw [this, pack_congr (v := ⟨unpack .., false⟩) (w := v) fun f m => by
    rw [unpack, rest, low]
    rw [written, get_unpack]
    simp [VmxSupport.inRegion, this, Bits.zext, Bits.slice]
    simp only [layout] at this ⊢
    split <;> simp [stored, BitVec.and_assoc, *]
    · simp [unpack, Vmcs.get, Bits.subsetOf, same, BitVec.and_assoc]
    · simp [Vmcs.get, same, BitVec.and_assoc]
    · simpa [unpack, Vmcs.get, List.lookup, beq_false_of_ne same] using ih _
    · simpa [Vmcs.get, List.lookup, beq_false_of_ne same, same] using ih
    ⟨held, image != BitVec.ofNat _ (pack (stored fs) ⟨held, false⟩ fs)⟩
  capability
  have whole (image) : (layout capability fs).inRegion image = image := by
  have written (v old) : ((layout capability fs).write v old).toNat = pack (stored fs) v fs :=
  if f ∈ fs then bitsBelow (Vmcs.width f) else 0#64
  induction fs generalizing x with
  induction fs with
  induction fs with
  induction fs with
  kept := stored fs
  read image :=
  refine ⟨coherent, fun f h => listed f ?_, ?_, ?_⟩ <;> rw [same] at *
  refine ⟨rfl, fun v old => ?_, fun v old f => ?_⟩ <;> rw [whole]
  undocumented _ := false
  write v _ := BitVec.ofNat _ (pack (stored fs) v fs)
  | [] => 0
  | [], _ => []
  | cons f fs ih =>
  | cons f fs ih => rw [pack, pack, h f (.head _), ih fun g m => h g (.tail _ m)]
  | cons g fs ih =>
  | cons g fs ih =>
  | f :: fs => (v.get f &&& kept f).toNat + 2 ^ 64 * pack kept v fs
  | f :: fs, x => (f, BitVec.ofNat 64 x &&& kept f) :: unpack kept fs (x / 2 ^ 64)
  | nil => rfl
  | nil => rfl
  | nil => simp [pack]
  | nil => simp [unpack, Vmcs.get, Bits.subsetOf]
  · exact Decidable.byContradiction fun no => by simp [VmxSupport.hasField, layout, stored, no] at h
  · exact fun _ _ => unpack_kept ..
  · exact fun image h => ⟨_, image, congrArg _ (by simpa [layout] using h)⟩
  · have := written v old
  · show Vmcs.get ⟨unpack _ _ ((layout capability fs).write v old).toNat, _⟩ f =
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Intel does not document how a VMCS is stored. Here each field has a word of its own. -/
def layout (capability : Nat → Bits 64) (fs : List Nat) : VmxSupport where
def pack (kept : Nat → Bits 64) (v : Vmcs) : List Nat → Nat
def stored (fs : List Nat) (f : Nat) : Bits 64 :=
def unpack (kept : Nat → Bits 64) : List Nat → Nat → List (Nat × Bits 64)
end X86.Boot
import X86.Chip.VmxValid
namespace X86.Boot
open Insn
set_option exponentiation.threshold 32704 in
theorem get_unpack (f b) : Vmcs.get ⟨unpack kept fs (pack kept v fs), b⟩ f =
theorem layout_reads (page : (capability VmxMsr.basic).field 32 13 = 4096) (few : fs.length ≤ 511) :
theorem layout_valid {c : CpuModel} (same : c.vmx = layout capability fs) (coherent : c.vmxCoherent)
theorem pack_congr (h : ∀ f ∈ fs, v.get f &&& kept f = w.get f &&& kept f) :
theorem pack_lt : pack kept v fs < 2 ^ (64 * fs.length) := by
theorem unpack_kept (f x b) : Bits.subsetOf (Vmcs.get ⟨unpack kept fs x, b⟩ f) (kept f) := by
variable {capability : Nat → Bits 64}
variable {kept : Nat → Bits 64} {v w : Vmcs} {fs : List Nat}

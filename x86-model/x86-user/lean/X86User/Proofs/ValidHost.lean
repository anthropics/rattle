-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Exec.PlainHost
public import X86User.Proofs.Tactic
public import X86User.Theorems

/-! `plainHost` is valid. -/

@[expose] public section
namespace X86.User

theorem plain_beyond {e id leaf subleaf} (reg) (beyond : (plainCpu e id).lastLeaf leaf < leaf) :
    (plainLeaves e id leaf subleaf).get reg = 0#32 := by
  have other (x) (within : ¬(plainCpu .manual 0).lastLeaf x < x)
      (same : (plainCpu e id).lastLeaf x = (plainCpu .manual 0).lastLeaf x) : (leaf == x) = false :=
    beq_false_of_ne fun eq => within (same ▸ eq ▸ beyond)
  rw [plainLeaves, other 0 (by decide) rfl, other 1 (by decide) rfl, other 7 (by decide) rfl,
    other 0xB (by decide) rfl, other 0xD (by decide) rfl, other 0x80000000 (by decide) rfl,
    other 0x80000001 (by decide) rfl, other 0x80000008 (by decide) rfl]
  cases reg <;> rfl

theorem plain_config {c e} (few : c < 2 ^ 32) : (plainHost c e).config.Valid e := by
  have fixed (id) : (plainCpu e id).physBits = 52 ∧ (plainCpu e id).saveAreaFits = true ∧
      (plainCpu e id).apicId = Bits.ofNat 32 id := by
    refine ⟨?_, ?_, ?_⟩ <;> rcases e with _ | family <;> (try cases family) <;> kernel_rfl
  have wide (id) := (fixed id).1
  have saves (id) := (fixed id).2.1
  have ids (id) := (fixed id).2.2
  refine ⟨⟨fun _ _ _ => by cases e <;> exact id, fun _ _ n _ _ h => congrArg (·.getD 0#n) h,

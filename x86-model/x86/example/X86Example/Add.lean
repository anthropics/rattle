





      t.gpr.get .rax = r.gpr.get .rax + r.gpr.get .rcx :=
    ∃ t, add.dispatch ⟨c, r⟩ { r with rip := r.rip + 3 } = .ret ((), t) ∧
  .arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rax) (.reg (.low .rcx)))) .set)
  decide +kernel
  encodeDecodes _ _ _ add_encodes
  ⟨_, rfl, rfl⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! One instruction: its meaning, and its bytes. -/
/-- `add rax, rcx` -/
/-- `add` runs from registers `r`, with RIP already past its three bytes. -/
def add : Instr :=
import X86
open X86
theorem add_decodes : decodeBytes (Encode.baseline .long64 []) [0x48, 0x01, 0xC8] = some add :=
theorem add_encodes : encode (Encode.baseline .long64 []) add = some [0x48, 0x01, 0xC8] := by
theorem add_rax (c : CpuModel) (r : Regs) :

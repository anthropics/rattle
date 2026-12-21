-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.UserConfig

/-! One setting of the kernel's registers for user code. -/

@[expose] public section
namespace X86.User

/-- `root` is the frame of the top page table. PAT entry 0 is write-back.
CR4: PAE OSFXSR OSXMMEXCPT. EFER: SCE LME LMA NXE. -/
def UserConfig.systemRegs (h : UserConfig) (root : Nat) : SystemRegs :=
  { ldtr := .empty (.null ring0), tr := ⟨.empty (.null ring0), .b32⟩
    gdtr := ⟨Bits.ofNat 64 (idtBase + pageBytes), 0x37#16⟩

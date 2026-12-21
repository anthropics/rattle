




      la57 := h.la57 }
      osxsave := h.osxsave, tsd := !h.rdtsc, fsgsbase := h.fsgsbase, pke := h.xcr0.pkru
    cet := .initial, fred := .initial, uintr := .initial, virt := .initial }
    cr0 := userCr0, cr2 := 0#64
    cr3 := ⟨0#12, .ofNat 40 root, false, false⟩
    cr4 := { Cr4.ofBits 0x620#64 with
    cr8 := 0#4, xcr0 := h.xcr0
    efer := .known 0xD01#64, debug := { Debug.initial with debugCtl.bld := h.busLockDetect }
    gdtr := ⟨Bits.ofNat 64 (idtBase + pageBytes), 0x37#16⟩
    idtr := ⟨Bits.ofNat 64 idtBase, 0xFFF#16⟩, cpl := ring3
    pkrs := 0#32, pasid := 0#64, userMsrCtl := 0#64
    star := .ofBits 0#64, lstar := .allOnes 64, cstar := 0#64, fmask := 0#64, kernelGsBase := 0#64
    sysenter := ⟨.null ring0, 0#64, 0#64, 0#16⟩, tscAux := 0#32, tscAdjust := 0#64, pat := 6#64
    xss := 0#64, xfd := h.xfdValue false, xfdErr := 0#64
  { ldtr := .empty (.null ring0), tr := ⟨.empty (.null ring0), .b32⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! One setting of the kernel's registers for user code. -/
/-- `root` is the frame of the top page table. PAT entry 0 is write-back.
@[expose] public section
CR4: PAE OSFXSR OSXMMEXCPT. EFER: SCE LME LMA NXE. -/
def UserConfig.systemRegs (h : UserConfig) (root : Nat) : SystemRegs :=
end X86.User
module
namespace X86.User
public import X86User.Machine.UserConfig

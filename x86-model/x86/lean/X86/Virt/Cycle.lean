-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Cycle
public import X86.Virt.Svm.GuestInsn
public import X86.Virt.Vmx.GuestInsn
public import X86.Virt.Vmx.Insn
public import X86.Virt.Vmx.Root

/-! The instruction cycle of guests and their hosts, and what a guest does at each entry point. -/

@[expose] public section
namespace X86
open Sem

/-- While GIF is clear, no breakpoint is enabled until the instruction starts to run. Under a
hypervisor the flag may be a virtual one, which does not do that. -/
def Virt.muteBreakpoints : Sem Unit := do
  let mute : Sem Unit := do
    persist (setDue .no)
    modifyRegs fun r => { r with debug.dr7 := .ofBits 0#64 }
  when (← regs).mutesBreakpoints do if (← cpu).has .hypervisor then maybe mute else mute

def Virt.onHost (i : Instr) : Sem Unit :=
  match i with
  | .vmx op => op.exec
  | .svm op => op.exec
  | _ => do if (← regs).virt.isBare then onSvmHost i else VmxRoot.dispatch i

/-- The meaning of an instruction where the processor does not run plainly. -/
def Virt.run (i : Instr) : Sem Unit := do

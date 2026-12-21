





      checkFixed everyBit (f (← regs).cr0).toBits .cr0
      checkFixed everyBit v cr
      checkTracing index
      direct.changeCr0 f v
      direct.writeCr cr v
      direct.writeMsr index v }
    changeCr0 := fun f v => do
    writeCr := fun cr v => do
    writeMsr := fun index v => do
  match i with
  { direct with
  | .confidential .tdcall => ud
  | .privileged k => k.runWith access
  | _ => i.dispatch
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Instructions that are restricted in VMX root operation. SDM 3C 26.8. -/
@[expose] public section
def access : SystemAccess :=
def dispatch (i : Instr) : Sem Unit :=
end VmxRoot
end X86
module
namespace VmxRoot
namespace X86
open Insn Sem
open Insn.SystemAccess
public import X86.Virt.Vmx.Msr

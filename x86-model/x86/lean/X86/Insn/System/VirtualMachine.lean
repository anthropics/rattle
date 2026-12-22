













      checkHiddenSvm
      udWithoutVm
    op.requireDefined
    requireCpl0
    requireCpl0
    requireCpl0
    requireCpl0
    requireCpl0
    requireDefined (.vmxon pointer)
    requireDefined .enclv
    requireDefined .vmcall
    udIf (!(← regs).cr4.vmxe)
    udIn8086Mode
    when (!op.alwaysEnabled (← cpu) && !(← regs).efer.svme) do
    when ((← cpu).has .hypervisor) hypercall
    when ((← regs).cpl != ring0) (maybe ud)
  if (← regs).virt.isBare then op.requireOutside else op.requireInRoot
  let r ← regs
  match op with
  op.require
  op.require
  stuck .system
  ud
  udIf (r.in8086Mode || r.efer.lma != r.in64BitMode)
  when (!op.offered (← cpu)) (if r.virt.inGuest then udUnlessHidden else udWithoutVm)
  when ((← cpu).has .hypervisor) (stuck .instruction)
  | .enclv => c.has .sgx
  | .enclv => do
  | .invept _ _ => c.vmx.allows .ept && c.vmx.eptVpid.bit EptCapability.invept
  | .invvpid _ _ => c.vmx.allows .enableVpid && c.vmx.eptVpid.bit EptCapability.invvpid
  | .seamcall => c.vmx.allows .seamWidth
  | .stgi => do stuckUnless (← regs).virt.gif
  | .stgi | .skinit => c.has .svmLock || c.has .skinit
  | .vmcall => do
  | .vmcall | .vmfunc => hypercall
  | .vmfunc => hypercall
  | .vmfunc | .seamops | .seamret => false
  | .vmmcall => hypercall
  | .vmxon pointer => do
  | _ => false
  | _ => stuck .system
  | _ => true
  | _ => udWithoutVm
  | op => do
  | op => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! When the instructions for virtual machines may run. `Virt` says what they do then. -/
/-- A call to a hypervisor below the modelled machine is not modelled. -/
/-- Holds in a guest too, except for VMCALL and VMFUNC. -/
/-- Runs even if EFER.SVME is clear. APM 3 STGI and SKINIT. -/
/-- STGI changes nothing while the global interrupt flag is set. -/
@[expose] public section
def hypercall : Sem Unit := do
def SvmOp.alwaysEnabled (c : CpuModel) : SvmOp → Bool
def SvmOp.require : SvmOp → Sem Unit
def SvmOp.run (op : SvmOp) : Sem Unit := do
def VmxOp.offered (c : CpuModel) : VmxOp → Bool
def VmxOp.require (op : VmxOp) : Sem Unit := do
def VmxOp.requireDefined (op : VmxOp) : Sem Unit := do
def VmxOp.requireInRoot : VmxOp → Sem Unit
def VmxOp.requireOutside : VmxOp → Sem Unit
def VmxOp.run (op : VmxOp) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Msr.VmxSupport
public import X86.Syntax.Instr

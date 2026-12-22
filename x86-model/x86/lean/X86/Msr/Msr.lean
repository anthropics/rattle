











     (FredMsr.ofIndex index).map fred, (PagingMsr.ofIndex index).map paging,
     (SyscallMsr.ofIndex index).map syscall, (MiscMsr.ofIndex index).map misc,
     (TscMsr.ofIndex index).map tsc, (DebugMsr.ofIndex index).map debug,
     (UintrMsr.ofIndex index).map uintr, (XsaveMsr.ofIndex index).map xsave]
     ApicMsr.inRange index, pure ()⟩
    [(ApicMsr.ofIndex index).map apic, (CetMsr.ofIndex index).map cet,
    ⟨platformExists index, fun _ => PlatformMsr.read index, PlatformMsr.write index,
  (named.findSome? fun x => x).getD (platform index)
  /-- Described in `PlatformMsr`. -/
  else !ApicMsr.reserved c index && !c.lacksMsr index
  gpIf (!msr.spec.implemented (← cpu))
  if c.describesVmx index then c.has .vmx && c.vmx.hasCapability index.toNat
  let named :=
  mayGpIf (!msr.spec.implemented (← cpu).asReported)
  msr.checkPresent
  msr.checkPresent
  msr.spec.read (← regs)
  msr.spec.write v
  when msr.spec.needsX2Mode do gpIf (!(← ask .readApic).x2Mode)
  | apic (reg : ApicMsr)
  | apic reg => reg.spec
  | cet (reg : CetMsr)
  | cet reg => reg.spec
  | debug (reg : DebugMsr)
  | debug reg => reg.spec
  | fred (reg : FredMsr)
  | fred reg => reg.spec
  | misc (reg : MiscMsr)
  | misc reg => reg.spec
  | paging (reg : PagingMsr)
  | paging reg => reg.spec
  | platform (index : Bits 32)
  | platform index =>
  | syscall (reg : SyscallMsr)
  | syscall reg => reg.spec
  | tsc (reg : TscMsr)
  | tsc reg => reg.spec
  | uintr (reg : UintrMsr)
  | uintr reg => reg.spec
  | xsave (reg : XsaveMsr)
  | xsave reg => reg.spec
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Model-specific registers (MSRs) are numbered system registers, accessed by RDMSR and WRMSR.
@[expose] public section
A write serializes only where both manuals promise it.
def checkPresent (msr : Msr) : Sem Unit := do
def ofIndex (index : Bits 32) : Msr :=
def platformExists (index : Bits 32) (c : CpuModel) : Bool :=
def read (msr : Msr) : Sem (Bits 64) := do
def spec : Msr → MsrSpec
def write (msr : Msr) (v : Bits 64) : Sem Unit := do
end Msr
end X86.Insn
inductive Msr
module
namespace Msr
namespace X86.Insn
open Sem
public import X86.Msr.ApicMsr
public import X86.Msr.CetMsr
public import X86.Msr.DebugMsr
public import X86.Msr.FredMsr
public import X86.Msr.MiscMsr
public import X86.Msr.PagingMsr
public import X86.Msr.PlatformMsr
public import X86.Msr.SyscallMsr
public import X86.Msr.TscMsr
public import X86.Msr.UintrMsr
public import X86.Msr.XsaveMsr
SDM 3A 11.3 and 4 2.1, APM 2 7.6.4 and Appendix A. -/

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.ApicMsr
public import X86.Msr.CetMsr
public import X86.Msr.TscMsr
public import X86.Msr.DebugMsr
public import X86.Msr.SyscallMsr
public import X86.Msr.MiscMsr
public import X86.Msr.FredMsr
public import X86.Msr.PagingMsr
public import X86.Msr.PlatformMsr
public import X86.Msr.UintrMsr
public import X86.Msr.XsaveMsr

/-! Model-specific registers (MSRs) are numbered system registers, accessed by RDMSR and WRMSR.
A write serializes only where both manuals promise it.
SDM 3A 11.3 and 4 2.1, APM 2 7.6.4 and Appendix A. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive Msr
  | apic (reg : ApicMsr)
  | cet (reg : CetMsr)
  | tsc (reg : TscMsr)
  | debug (reg : DebugMsr)
  | syscall (reg : SyscallMsr)
  | misc (reg : MiscMsr)
  | fred (reg : FredMsr)
  | paging (reg : PagingMsr)
  | uintr (reg : UintrMsr)
  | xsave (reg : XsaveMsr)
  /-- Described in `PlatformMsr`. -/
  | platform (index : Bits 32)

namespace Msr

def ofIndex (index : Bits 32) : Msr :=
  let named :=

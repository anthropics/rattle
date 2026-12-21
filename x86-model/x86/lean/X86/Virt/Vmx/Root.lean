-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.Msr

/-! Instructions that are restricted in VMX root operation. SDM 3C 26.8. -/

@[expose] public section
namespace X86
open Insn Sem
namespace VmxRoot
open Insn.SystemAccess

def access : SystemAccess :=
  { direct with
    writeCr := fun cr v => do

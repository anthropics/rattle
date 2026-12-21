-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Sem.Access

/-! What RDMSR and WRMSR need to know about one register. -/

@[expose] public section
namespace X86.Insn
open Sem

structure MsrSpec where

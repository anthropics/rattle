-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.VmxSupport

/-! What an Intel host holds when a run starts in VMX root operation. SDM 3C 27.1 and 27.11. -/

@[expose] public section
namespace X86

/-- The lease, with all its bytes seen as `memory` holds them. -/
def Lease.seeing (x : Lease) (memory : Contents) : Lease :=
  { x with seen := (List.range' x.start x.size).map fun a => (a, memory.get a) }

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86.State.VmxExit

/-! What a processor holds in VMX operation. SDM 3C 27. -/

@[expose] public section
namespace X86

structure VmxRoot where
  region : PAddr
  current : Option PAddr
  /-- The structures held on the chip until VMCLEAR. -/
  active : List (PAddr × Vmcs)
  /-- Each of them as its last exit left it. VMRESUME may skip checks of fields unchanged since. -/
  left : List (PAddr × Vmcs)

/-- When a loop of PAUSE instructions began, and when it last paused. -/
structure PauseLoop where
  (first last : Nat)

/-- When a deep wait began, and when the preemption timer was then due. -/
structure DeepWait where
  (since due : Nat)

/-- When the present instruction may time out, when a chain of exceptions is sure to, how long
the chain is, and how many exceptions and restarts there have been since the time started. -/
structure Timeout where
  (earliest latest chained retries : Nat)


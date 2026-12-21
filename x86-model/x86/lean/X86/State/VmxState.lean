









  (earliest latest chained retries : Nat)
  (first last : Nat)
  (lockExit mtfExit stepTrap breakTrap : Bool)
  (since due : Nat)
  /-- A hypervisor lets interrupts and NMIs pass open windows, and NMIs exit even if blocked. -/
  /-- A string instruction reached the APIC-access page, and does one element next. -/
  /-- A virtual interrupt is recognized. -/
  /-- Also owed: exits for a bus lock and for the monitor trap flag, and traps for a step and for
  /-- An exit that follows the last instruction. -/
  /-- Each of them as its last exit left it. VMRESUME may skip checks of fields unchanged since. -/
  /-- STI and MOV SS also delay the events that exit. -/
  /-- The breakpoint and bus-lock bits that the entry loaded, for the next debug exception. -/
  /-- The event that the entry injects is still to come. -/
  /-- The register of the virtual APIC that was written, until the write takes effect. -/
  /-- The structures held on the chip until VMCLEAR. -/
  /-- The virtual PPR. The page need not show it before the exit. -/
  a breakpoint. -/
  active : List (PAddr × Vmcs)
  address : PAddr
  apicWrite : Option Nat
  current : Option PAddr
  deepWait : Option DeepWait
  delaysExits : Bool
  exitsEarly : Bool
  injecting : Bool
  left : List (PAddr × Vmcs)
  noted : Bits 64
  oneElement : Bool
  pauses : Option PauseLoop
  priority : Bits 8
  recognized : Bool
  region : PAddr
  root : VmxRoot
  timeout : Option Timeout
  trapExit : Option VmxExit
  vmcs : Vmcs
  { t with chained := t.chained + 1, retries := t.retries + 1 }
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What a processor holds in VMX operation. SDM 3C 27. -/
/-- When a deep wait began, and when the preemption timer was then due. -/
/-- When a loop of PAUSE instructions began, and when it last paused. -/
/-- When the present instruction may time out, when a chain of exceptions is sure to, how long
@[expose] public section
def Timeout.retried (t : Timeout) : Timeout :=
end X86
module
namespace X86
public import X86.Base.Address
public import X86.State.VmxExit
structure DeepWait where
structure PauseLoop where
structure Timeout where
structure VmxGuest where
structure VmxRoot where
the chain is, and how many exceptions and restarts there have been since the time started. -/

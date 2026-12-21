






  /-- A register of the virtual interrupt controller is about to be written. -/
  /-- An instruction faults: where it ends, and whether it would have read the place that the
  /-- The delivery of a user interrupt starts. -/
  /-- The registers that the old task would save. -/
  deriving DecidableEq
  errorCode : Option (Bits 64)
  host's tables refuse it to write. -/
  leaving : Regs
  source : TaskSource
  target : Selector
  | delivered
  | delivering (e : Interrupt) (returnTo : Bits 64)
  | exit (x : VmExit)
  | lockedBus
  | refused (next : Bits 64) (readsFirst : Option Bool)
  | taskSwitch (x : TaskRequest)
  | userInterrupt
  | writesApic (offset : Nat)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Points inside an instruction or a delivery at which a guest may exit. -/
/-- What a guest tells its host, which may take over. -/
@[expose] public section
end X86
inductive GuestNotice
inductive TaskSource | call | iret | jump | gate
module
namespace X86
public import X86.State.Interrupt
structure TaskRequest where

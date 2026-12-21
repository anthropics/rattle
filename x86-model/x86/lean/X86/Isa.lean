






    (Virt.asGuest (·.run (Virt.cycleWithin subset)) entry).run cpu (r.before entry)
    Delivery.afterHiddenExit
    Delivery.afterHiddenExit
    Delivery.afterRaise e
    if (← regs).notifiedBy e then UserDelivery.notify stopped else Delivery.run e
    UserDelivery.run
    yieldToInit e
  else (entry.run (Virt.cycleWithin subset)).run cpu (r.before entry)
  else if r.virt.inGuest then
  if r.runsPlainly then (entry.run (cycleWithin subset)).run cpu r
  | .accepted (.deliver e) stopped => do
  | .accepted (.diverted _) _ => stuck .system
  | .accepted (.sipi page) _ => Startup.sipi page
  | .accepted .ignoredInit _ => stop .shutdown
  | .accepted .init _ => Startup.init
  | .accepted .user _ => do
  | .exception e => do
  | .instruction => cycle
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The x86 instruction set: what a processor does at each entry point. The type `Isa` is in
/-- Every modelled instruction. -/
/-- Stuck on encodings outside `subset`. Guests and their hosts use the cycle of `Virt/Cycle`. -/
@[expose] public section
`Machine/Processor`. -/
def EntryPoint.run (cycle : Sem Unit) : EntryPoint → Sem Unit
def isaWithin (subset : InstrSet) : Isa := fun cpu r entry =>
def x86Isa : Isa := isaWithin fun _ _ _ => true
end X86
module
namespace X86
open Sem
public import X86.Cycle
public import X86.Delivery.Startup
public import X86.Delivery.UserDelivery
public import X86.Delivery.Yield
public import X86.Machine.Processor
public import X86.Virt.Cycle

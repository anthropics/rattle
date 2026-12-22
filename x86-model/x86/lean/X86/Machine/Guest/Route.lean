







  match r.virt.mode with
  match r.virt.mode with
  match r.virt.mode with
  match r.virt.mode with
  | .bare => Route.deliver.unless !r.virt.gif
  | .svmGuest g => (g.route r x).unless (g.owesEvent || !r.virt.gif)
  | .svmGuest g => g.interruptFlag r
  | .vmxAborted => .block
  | .vmxGuest g => g.deepWait.isSome
  | .vmxGuest g => g.notifies vector
  | .vmxGuest g => g.route r timer x
  | .vmxRoot _ => Route.deliver.unless (x == .init)
  | _ => false
  | _ => false
  | _ => r.systemFlags.ie
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Where an event that arrives between instructions goes. SDM 3C 26.8, APM 2 15.17. -/
/-- A guest waits in a state so deep that the preemption timer may stand still. -/
/-- The flag that holds back external interrupts. -/
/-- The vector notifies this guest of posted interrupts. -/
@[expose] public section
def Regs.interruptFlag (r : Regs) : Bool :=
def Regs.postedBy (r : Regs) (vector : Bits 8) : Bool :=
def Regs.route (r : Regs) (timer : PreemptionTimer) (x : Arrival) : Route :=
def Regs.waitsDeeply (r : Regs) : Bool :=
end X86
module
namespace X86
public import X86.Machine.Guest.SvmRoute
public import X86.Machine.Guest.VmxRoute

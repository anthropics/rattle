




















        (r.nmiBlocked && !g.vmcs.has .virtualNmis)))
      (g.unlessEarly r timer (g.beforeInterrupt r timer || g.exitDelayed r .interruptExiting))
      (g.unlessEarly r timer (g.beforeNmi r timer || g.exitDelayed r .nmiExiting ||
    (Route.divertIf (g.vmcs.has .interruptExiting)).unless
    (Route.divertIf (g.vmcs.has .nmiExiting)).unless
  g.awaitsInterruptWindow && r.systemFlags.ie && r.interruptShadow == .none
  g.injecting || g.oneElement || g.apicWrite.isSome || g.trapExit.isSome || g.lockExit
  g.vmcs.has .postedInterrupts && Bits.zext 64 vector == g.vmcs.get Vmcs.notificationVector
  if g.exitsEarly then g.beforeTimer r || g.timerDue timer else waits
  | .init => Route.divert.unless (g.beforeInit || g.exitsWait r)
  | .interrupt | .doorbell =>
  | .nmi =>
  | .owed => Route.divert.unless !(g.beforeTimer r || g.takesInterruptWindow r)
  | .preemption => .divert
  | .sipi => Route.divert.unless g.beforeInit
  | .user => Route.deliver.unless (g.beforeInterrupt r timer)
  | .virtualNmi => Route.divert.unless !g.nmiWindowOpen r
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Routes -/
/-! Something more urgent than the named event is due. SDM 3C 28.2. -/
/-! Which events wait, reach the guest or exit. SDM 3C 28.2, 28.4.1 and 29.7. -/
/-- Expired, unless a deep wait may have stopped it. -/
/-- SDM 3C 32.6. -/
/-- With virtual NMIs, `nmiBlocked` is the virtual blocking. -/
@[expose] public section
def awaitsInterruptWindow : Bool := g.vmcs.has .interruptWindow || g.recognized
def awaitsNmiWindow : Bool := g.vmcs.has .nmiWindow && !r.nmiBlocked
def beforeInit : Bool :=
def beforeInterrupt : Bool := g.beforeNmi r timer || g.takesInterruptWindow r
def beforeNmi : Bool := g.beforeTimer r || g.timerDue timer || g.nmiWindowOpen r
def beforeTimer : Bool := g.beforeInit || g.mtfExit || g.trapDue r
def exitDelayed (c : VmxControl) : Bool := g.vmcs.has c && g.exitsWait r
def exitsWait : Bool := g.delaysExits && r.interruptShadow != .none
def nmiWindowOpen : Bool := g.awaitsNmiWindow r && r.interruptShadow == .none
def notifies (vector : Bits 8) : Bool :=
def route : Arrival → Route
def takesInterruptWindow : Bool :=
def timerDue : Bool := timer == .expired && g.deepWait.isNone
def trapDue : Bool := (r.trapDue || g.stepTrap || g.breakTrap) && r.interruptShadow != .movSs
def unlessEarly (waits : Bool) : Bool :=
end VmxGuest
end X86
module
namespace VmxGuest
namespace X86
public import X86.Machine.Guest.Arrival
public import X86.State.Mode
public import X86.State.VmxControl
variable (g : VmxGuest) (r : Regs) (timer : PreemptionTimer)

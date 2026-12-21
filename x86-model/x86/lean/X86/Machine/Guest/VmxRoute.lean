-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Guest.Arrival
public import X86.State.VmxControl
public import X86.State.Mode

/-! Which events wait, reach the guest or exit. SDM 3C 28.2, 28.4.1 and 29.7. -/

@[expose] public section
namespace X86
namespace VmxGuest
variable (g : VmxGuest) (r : Regs) (timer : PreemptionTimer)

def trapDue : Bool := (r.trapDue || g.stepTrap || g.breakTrap) && r.interruptShadow != .movSs

/-- With virtual NMIs, `nmiBlocked` is the virtual blocking. -/
def awaitsNmiWindow : Bool := g.vmcs.has .nmiWindow && !r.nmiBlocked

def nmiWindowOpen : Bool := g.awaitsNmiWindow r && r.interruptShadow == .none

def awaitsInterruptWindow : Bool := g.vmcs.has .interruptWindow || g.recognized

def takesInterruptWindow : Bool :=
  g.awaitsInterruptWindow && r.systemFlags.ie && r.interruptShadow == .none

/-- Expired, unless a deep wait may have stopped it. -/
def timerDue : Bool := timer == .expired && g.deepWait.isNone

/-! Something more urgent than the named event is due. SDM 3C 28.2. -/

def beforeInit : Bool :=
  g.injecting || g.oneElement || g.apicWrite.isSome || g.trapExit.isSome || g.lockExit

def beforeTimer : Bool := g.beforeInit || g.mtfExit || g.trapDue r

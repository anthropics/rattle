-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Profile
public import X86.State.Apic
public import X86.State.Interrupt
public import X86.Machine.Guest.Route
public import X86.Machine.ApicRules

/-! Which interrupts a processor may take between two instructions. CR8 holds back vectors whose
priority class is at most its value, and a debug trap goes first. `route` holds back or diverts them
for virtual machines.
SDM 3A 7.8, 9.4, 13.8.3 and 13.9, APM 2 8.5.2 and 16.6. -/

@[expose] public section
namespace X86

def Regs.takes (r : Regs) (a : Apic) (x : Arrival) : Bool := r.route a.preemptionTimer x == .deliver

def Regs.takesInterrupts (r : Regs) (a : Apic) : Bool :=
  r.interruptFlag && r.interruptShadow == .none && !r.trapDue && r.takes a .interrupt

/-- NMIs wait after a load of SS, and after STI except with FRED or in a guest. -/
def Regs.delaysNmi (r : Regs) : Bool :=
  r.interruptShadow == .movSs || (r.interruptShadow == .sti && !r.cr4.fred && !r.virt.inGuest)

def Regs.takesNmi (r : Regs) (a : Apic) : Bool :=
  !r.nmiBlocked && !r.delaysNmi && !r.trapDue && r.takes a .nmi

def Regs.takesUser (r : Regs) (a : Apic) : Bool :=
  r.cr4.uintr && r.uintr.uif && r.inUserMode && r.in64BitMode &&
    r.interruptShadow != .movSs && !r.trapDue && r.takes a .user

def Regs.masks (r : Regs) (vector : Bits 8) : Bool := Bits.ule (priorityClass vector) r.cr8

/-- The event is pending. Those that the controller does not hold always count. -/
def Regs.arrived (r : Regs) (a : Apic) : Arrival → Bool
  | .init => a.initPending
  | .sipi => a.sipiVector.isSome
  | .nmi => a.nmiPending
  | .interrupt =>
    a.extIntPending.isSome || (a.raced && a.deliverable.all r.masks) ||
      a.deliverable.any fun v => !r.masks v && !r.postedBy v
  | .preemption => a.preemptionTimer == .expired
  | .doorbell =>
    if r.virt.inVmxGuest then a.deliverable.any fun v => !r.masks v && r.postedBy v else a.doorbell
  | .user | .virtualNmi | .owed => true

/-- The event is there, and guest mode decides what it does. -/

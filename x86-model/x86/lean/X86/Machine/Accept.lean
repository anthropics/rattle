













      (offered : (a.irr &&& a.offered).bit vector.toNat) :
      (pending : a.initPending) : Accept p r a .ignoredInit { a with initPending := false }
      (raced : a.raced) :
      (ready : r.takesInterrupts a) (highest : a.deliverable = some top)
      (ready : r.takesInterrupts a) (highest : a.deliverable = some vector)
      (ready : r.takesInterrupts a) (pending : a.extIntPending = some vector) :
      (received : a.sipiVector = some page) (initialized : a.initPending = false) :
      (unmasked : r.masks top = false) (sameClass : priorityClass vector == priorityClass top)
      (unmasked : r.masks vector = false) :
      a.deliverable.any fun v => !r.masks v && !r.postedBy v
      Accept p r a (.deliver (.external a.spuriousVector)) { a with priorityRaced := false }
      Accept p r a (.deliver (.external vector)) (a.dispatch vector)
      Accept p r a (.deliver (.external vector)) (a.dispatch vector)
      Accept p r a (.deliver (.external vector)) { a with extIntPending := none }
      Accept p r a (.deliver (.nmi a.nmiSources)) a.afterNmi
      Accept p r a (.sipi page) a
      Accept p r a .init a.afterInit
    a.extIntPending.isSome || (a.raced && a.deliverable.all r.masks) ||
    if r.virt.inVmxGuest then a.deliverable.any fun v => !r.masks v && r.postedBy v else a.doorbell
    r.interruptShadow != .movSs && !r.trapDue && r.takes a .user
  !r.nmiBlocked && !r.delaysNmi && !r.trapDue && r.takes a .nmi
  /-- A new priority masked an interrupt that was already signalled, or INIT dropped it. -/
  /-- A vector of the same class that was offered earlier goes first. -/
  /-- Call the handler for user interrupts. -/
  /-- Drop an INIT and stay in a shutdown entered inside an NMI handler. SDM 3A 7.15. -/
  /-- From an external controller (ExtINT). CR8 does not apply. -/
  /-- Let guest mode handle the event. -/
  /-- Reset the processor. -/
  /-- Start a waiting processor at a page of low memory. -/
  r.cr4.uintr && r.uintr.uif && r.inUserMode && r.in64BitMode &&
  r.interruptFlag && r.interruptShadow == .none && !r.trapDue && r.takes a .interrupt
  r.interruptShadow == .movSs || (r.interruptShadow == .sti && !r.cr4.fred && !r.virt.inGuest)
  r.route a.preemptionTimer x == .divert && r.arrived a x
  | .doorbell =>
  | .init => a.initPending
  | .interrupt =>
  | .nmi => a.nmiPending
  | .preemption => a.preemptionTimer == .expired
  | .sipi => a.sipiVector.isSome
  | .user | .virtualNmi | .owed => true
  | deliver (e : Interrupt)
  | diverted (x : Arrival)
  | diverted (x : Arrival) (diverts : r.diverts a x) : Accept p r a (.diverted x) a
  | earlier (top vector : Bits 8) (allowed : p.allows .earlierVectorFirst)
  | external (vector : Bits 8)
  | extInt (vector : Bits 8)
  | ignoredInit
  | ignoredInit (ready : r.takes a .init) (bare : r.virt.isBare) (inside : r.nmiBlocked)
  | init
  | init (ready : r.takes a .init) (pending : a.initPending) :
  | nmi (ready : r.takesNmi a) (pending : a.nmiPending) :
  | sipi (page : Bits 8)
  | sipi (page : Bits 8) (ready : r.takes a .sipi)
  | spurious (ready : r.takesInterrupts a) (masked : a.deliverable.all r.masks)
  | user
  | user (ready : r.takesUser a) (pending : r.uintr.pending) : Accept p r a .user a
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Which interrupts a processor may take between two instructions. CR8 holds back vectors whose
/-- NMIs wait after a load of SS, and after STI except with FRED or in a guest. -/
/-- The event is pending. Those that the controller does not hold always count. -/
/-- The event is there, and guest mode decides what it does. -/
/-- What a processor may take, with its controller afterwards. -/
@[expose] public section
def Regs.arrived (r : Regs) (a : Apic) : Arrival → Bool
def Regs.delaysNmi (r : Regs) : Bool :=
def Regs.diverts (r : Regs) (a : Apic) (x : Arrival) : Bool :=
def Regs.masks (r : Regs) (vector : Bits 8) : Bool := Bits.ule (priorityClass vector) r.cr8
def Regs.takes (r : Regs) (a : Apic) (x : Arrival) : Bool := r.route a.preemptionTimer x == .deliver
def Regs.takesInterrupts (r : Regs) (a : Apic) : Bool :=
def Regs.takesNmi (r : Regs) (a : Apic) : Bool :=
def Regs.takesUser (r : Regs) (a : Apic) : Bool :=
end X86
for virtual machines.
inductive Accept (p : Profile) (r : Regs) (a : Apic) : Accepted → Apic → Prop
inductive Accepted
module
namespace X86
priority class is at most its value, and a debug trap goes first. `route` holds back or diverts them
public import X86.Config.Profile
public import X86.Machine.ApicRules
public import X86.Machine.Guest.Route
public import X86.State.Apic
public import X86.State.Interrupt
SDM 3A 7.8, 9.4, 13.8.3 and 13.9, APM 2 8.5.2 and 16.6. -/

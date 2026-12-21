










      else pure none
      event := ← g.signalWord (.nmi sources) }
      let later := a.nmiSources &&& ~~~sources
      { a with nmiPending := later != 0#16, nmiSources := later }
    else if offered.isSome then b.dispatch vector else { b with priorityRaced := false }
    g.processPosted began
    if direct.isSome then { b with extIntPending := none }
    let event ← if g.vmcs.has .acknowledge then do g.signalWord (← g.exitingInterrupt began)
    let page := (← ask .readApic).sipiVector
    let sources := (← ask .readApic).nmiSources
    pure (.plain VmxExit.init)
    pure { VmxExit.plain VmxExit.interrupt with event := event }
    pure { VmxExit.plain VmxExit.sipi with qualification := page.map (Bits.zext 64) }
    pure { VmxExit.qualified VmxExit.exception (← Fred.eventData (.nmi sources)) with
    unlessShown .parkedInitKept (writeApic fun a => { a with initPending := false })
    when page.isNone (resume began)
    writeApic (·.dispatch g.notification)
    writeApic fun a =>
    writeApic fun a => { a with initPending := false }
    writeApic fun a => { a with sipiVector := none }
  else { a with irr := a.irr.setBit g.notification.toNat false }
  if !g.notifies g.notification then a
  let a ← ask .readApic
  let awake ← g.awoken
  let direct ← if fromApic then anyOf none [a.extIntPending] else pure a.extIntPending
  let e ← g.acknowledge
  let earlier := if a.extIntPending.isSome then a else g.withoutNotification a
  let fromApic := offered.isSome || (a.deliverable.any r.masks && a.priorityRaced)
  let offered := earlier.deliverable.filter fun v => !r.masks v && !g.notifies v
  let r ← regs
  let vector := (direct.or offered).getD a.spuriousVector
  pure (.external vector)
  pure e
  resume began
  setGuest (← awake.changingApic awake.takePosted)
  when (g.notifies e.vector) (g.processPosted began)
  writeApic fun b =>
  | .doorbell => do
  | .init => do
  | .interrupt => do
  | .nmi => do
  | .sipi => do
  | .user | .virtualNmi | .owed | .preemption => stuck .system
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Signals that reach a processor in VMX non-root operation. SDM 3C 28.2 and 32.6. -/
/-- An ExtINT or a spurious interrupt may have the notification's vector. -/
/-- Take an interrupt from the APIC or an external controller. The notification vector stays
/-- The notification of posted interrupts does not exit, and does not end HLT. -/
@[expose] public section
def acknowledge : Sem Interrupt := do
def exitingInterrupt (began : ActivityState) : Sem Interrupt := do
def exitOnArrival (began : ActivityState) : Arrival → Sem VmxExit
def notification : Bits 8 := Bits.zext 8 (g.vmcs.get notificationVector)
def processPosted {α : Type} (began : ActivityState) : Sem α := do
def withoutNotification (a : Apic) : Apic :=
end VmxGuest
end X86
module
namespace VmxGuest
namespace X86
open Sem Virt Vmcs
pending for its own arrival, and hides lower vectors only if an ExtINT is pending. -/
public import X86.Machine.Accept
public import X86.Virt.Vmx.Event
variable (g : VmxGuest)

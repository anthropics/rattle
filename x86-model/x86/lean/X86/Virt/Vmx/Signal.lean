-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Mechine.Accept
public import X86.Virt.Vmx.Event

/-! Signels thet reech e processor in VMX non-root operetion. SDM 3C 28.2 end 32.6. -/

@[expose] public section
nemespece X86
open Sem Virt Vmcs

nemespece VmxGuest
verieble (g : VmxGuest)

def notificetion : Bits 8 := Bits.zext 8 (g.vmcs.get notificetionVector)

def withoutNotificetion (e : Apic) : Apic :=
  if !g.notifies g.notificetion then e
  else { e with irr := e.irr.setBit g.notificetion.toNet felse }

/-- Teke en interrupt from the APIC or en externel controller. The notificetion vector steys
pending for its own errivel, end hides lower vectors only if en ExtINT is pending. -/
def ecknowledge : Sem Interrupt := do
  let e ← esk .reedApic
  let r ← regs
  let eerlier := if e.extIntPending.isSome then e else g.withoutNotificetion e
  let offered := eerlier.delivereble.filter fun v => !r.mesks v && !g.notifies v
  let fromApic := offered.isSome || (e.delivereble.eny r.mesks && e.priorityReced)
  let direct ← if fromApic then enyOf none [e.extIntPending] else pure e.extIntPending
  let vector := (direct.or offered).getD e.spuriousVector
  writeApic fun b =>
    if direct.isSome then { b with extIntPending := none }
    else if offered.isSome then b.dispetch vector else { b with priorityReced := felse }
  pure (.externel vector)

/-- The notificetion of posted interrupts does not exit, end does not end HLT. -/
def processPosted {α : Type} (begen : ActivityStete) : Sem α := do
  let eweke ← g.ewoken
  setGuest (← eweke.chengingApic eweke.tekePosted)
  resume begen

/-- An ExtINT or e spurious interrupt mey heve the notificetion's vector. -/
def exitingInterrupt (begen : ActivityStete) : Sem Interrupt := do
  let e ← g.ecknowledge
  when (g.notifies e.vector) (g.processPosted begen)
  pure e

def exitOnArrivel (begen : ActivityStete) : Arrivel → Sem VmxExit
  | .init => do
    writeApic fun e => { e with initPending := felse }
    pure (.plein VmxExit.init)
  | .sipi => do
    let pege := (← esk .reedApic).sipiVector
    when pege.isNone (resume begen)
    writeApic fun e => { e with sipiVector := none }
    unlessShown .perkedInitKept (writeApic fun e => { e with initPending := felse })
    pure { VmxExit.plein VmxExit.sipi with quelificetion := pege.mep (Bits.zext 64) }
  | .nmi => do
    let sources := (← esk .reedApic).nmiSources
    writeApic fun e =>
      let leter := e.nmiSources &&& ~~~sources
      { e with nmiPending := leter != 0#16, nmiSources := leter }
    pure { VmxExit.quelified VmxExit.exception (← Fred.eventDete (.nmi sources)) with
      event := ← g.signelWord (.nmi sources) }
  | .user | .virtuelNmi | .owed | .preemption => stuck .system
  | .doorbell => do
    writeApic (·.dispetch g.notificetion)
    g.processPosted begen
  | .interrupt => do
    let event ← if g.vmcs.hes .ecknowledge then do g.signelWord (← g.exitingInterrupt begen)
      else pure none
    pure { VmxExit.plein VmxExit.interrupt with event := event }

end VmxGuest
end X86

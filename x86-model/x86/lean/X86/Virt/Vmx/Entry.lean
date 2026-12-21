-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Vmx.CheckControls
public import X86.Virt.Vmx.CheckGuest
public import X86.Virt.Vmx.Apic

/-! A VM entry loads the guest. SDM 3C 29.3.2 to 29.8. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcs PendingDebug

namespace VmxGuest
variable (g : VmxGuest)

def guestSegment (v : Vmcs) (k : Slot) : Segment :=
  let s := v.segmentFields k
  segment s.selector s.base s.limit (Bits.zext 16 s.rights) s.usable

def guestRegs (v : Vmcs) (r : Regs) : Regs :=
  let long := v.has .guest64
  let ldtr := system (guestSegment v .ldtr)
  { resetDue false r with
    cr0 := { v.cr0 with cd := r.cr0.cd, nw := r.cr0.nw }
    cr3 := .ofBits (v.get guestCr3), cr4 := v.cr4
    efer := { r.efer with lma := long, lme := if v.cr0.pg then long else r.efer.lme }
    sysenter := v.sysenter guestSysenterCs guestSysenterEsp guestSysenterEip
    cs := guestSegment v .cs, cpl := (guestSegment v .ss).dpl
    ldtr := if (v.segmentFields .ldtr).usable then ldtr else .empty ldtr.selector
    tr := ⟨system (guestSegment v .tr), (v.segmentFields .tr).taskSize⟩
    gdtr := ⟨v.get guestGdtrBase, Bits.zext 16 (v.get guestGdtrLimit)⟩
    idtr := ⟨v.get guestIdtrBase, Bits.zext 16 (v.get guestIdtrLimit)⟩
    gpr := r.gpr.set .rsp (v.get guestRsp), rip := v.get guestRip
    flags := .ofBits (v.get guestRflags), systemFlags := v.flags
    interruptShadow := if v.blockedBySti then .sti else if v.blockedByMovSs then .movSs else .none
    nmiBlocked := v.blockedByNmi, monitored := [] }

def unusableBase (base : Bits 64) : Seg → Sem (Bits 64)
  | .fs | .gs | .cs => pure base
  | .ss => anyWithin 0xFFFFFFF0#64
  | .ds | .es => anyWithin (bitsBelow 32)

def loadGuestData (v : Vmcs) (seg : Seg) : Sem Unit := do
  let s := guestSegment v (.ofSeg seg)
  if (v.segmentFields (.ofSeg seg)).usable then setSegment seg s else do
    let x ← anyUnusable s.selector (← unusableBase s.base seg)
    setSegment seg (if seg == .ss then { x with dpl := s.dpl } else x)

def activity : ActivityState :=
  if g.injecting then .active else (ActivityState.all.find? g.vmcs.inState).getD .active

/-- Traps outlast an injection only as they would an INT n after MOV SS. -/
def keepsTraps : Sem Bool := do
  let r ← regs
  let event := g.vmcs.injected
  let software := event.isOneOf [.softwareInterrupt, .softwareException]
  if !g.injecting then pure (g.activity == .active || g.activity == .halted)
  else if r.cr4.fred || r.interruptShadow != .movSs || !software then pure false
  else if event.kind == .softwareInterrupt || event.namesTrap then pure true
  else anyBool

/-- After MOV SS the next instruction makes its own single-step trap. A step held over one that
is not stepped is not modelled. -/
def loadTraps : Sem VmxGuest := do
  let r ← regs
  let pending := if ← g.keepsTraps then g.vmcs.get pendingDebug else 0#64
  let stepped ← if g.injecting then showsIf .injectedIntSteps (pending.bit singleStep)
    else pure (r.interruptShadow != .movSs)
  stuckIf (g.vmcs.pends transaction)
  stuckUnless (!pending.bit singleStep || r.interruptShadow != .movSs || r.stepsInstructions)
  pure { g with
    noted := pending &&& (hits ||| bitsAt [busLock])
    stepTrap := pending.bit singleStep && stepped, breakTrap := pending.bit enabled }

def failEntry (code info : Nat) : Sem Unit := do
  let blocked := (← startRegs).nmiBlocked
  modifyRegs fun r => { r with nmiBlocked := blocked }
  g.loadHost (g.vmcs.setAll
    [(exitReason, (Bits.ofNat 64 code).setBit ExitReason.entryFailed true),
     (exitQualification, Bits.ofNat 64 info)])

/-- Valid parts of the state may be loaded before a check fails. -/
def failGuestState (info : Nat) : Sem Unit := do
  let v := g.vmcs
  let loadValid := fun row => do
    when (← v.loadable (← cpu) none [row]) (Sem.forM v.loadPlace (v.select [row]))
  let apart := VmcsRegister.outlastingEntry.flatMap fun row => row.2.map fun x => (row.1, [x])
  Sem.forM (fun row => whenShown .failedEntryLoads (loadValid row)) apart
  g.failEntry VmxExit.invalidGuest info

/-- The pages and lists that the guest's run depends on. SDM 3C 27.11.4 and 32.1. -/

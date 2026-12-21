






























             efer.lma := v.has .guest64 }
        v.injectsMonitorTrap]),
      [guestSysenterEsp, guestSysenterEip, guestGdtrBase, guestIdtrBase].all (v.canonical c),
      cs.wellFormed]),
      if long && v.cs.long then v.evenAbove c guestRip else v.fits 32 guestRip,
      v.fits 16 guestGdtrLimit, v.fits 16 guestIdtrLimit,
      v.get guestRflags &&& ~~~0x3F7FD5#64 == 2#64]),
     [cs.isWritableData || cs.isNonconformingCode || cs.isConformingCode, !cs.isSystem,
     [urgent || v.injects [.external] || v.injectsException VectorOf.debug ||
     [v.controlRegsValid c v.checkedInCr0 guestCr0 guestCr3 guestCr4,
     ⟨EntryFailure.general, v.eferAccepted left⟩,
     ⟨EntryFailure.general, v.eventsAccepted c left⟩,
     ⟨EntryFailure.general, v.loadable c left VmcsRegister.loadedAtEntry⟩,
     ⟨EntryFailure.general, v.ripFitsPaging⟩,
     ⟨EntryFailure.general, v.segmentsAccepted c left⟩,
     ⟨EntryFailure.link, v.linkValid c g.address⟩,
     ⟨EntryFailure.nmiAfterSti, pure !(v.injects [.nmi] && v.blockedBySti)⟩,
     ⟨EntryFailure.pdptes, v.pdptesValid⟩]
    [x == bitsAt [enabled, transaction], c.reports .rtm || hidden, !v.blockedByMovSs])]
    [⟨EntryFailure.general, pure (v.registerRules c).hold⟩,
    else if skipped then pure []
    else if v.has .ept then pure (guestPdptes.map v.get)
    else parAll ((List.range 4).map fun k => loadPhysical 64 (Walk.topTable guest + 8 * k))
    else v.protectedRules
    if !guest.usesPae then pure []
    if s.granular then s.limit.field 0 12 == 0xFFF else s.limit.field 20 12 == 0
    if v.flags.vm then [(true, Seg.all.map fun s => (v.segmentFields (.ofSeg s)).like8086)]
    { r with cr0 := v.cr0, cr3 := .ofBits (v.get guestCr3), cr4 := v.cr4
   (!long, [!v.cr4.pcide, !v.cr4.fred]),
   (!v.cr0.pe, [ss.dpl == 0]),
   (!v.has .unrestricted, [ss.rpl == cs.rpl, ss.dpl == ss.rpl]),
   (!v.inState .active, [!v.blockedBySti, !v.blockedByMovSs]),
   (cs.isConformingCode, [cs.dpl ≤ᵇ ss.dpl]),
   (cs.isNonconformingCode, [cs.dpl == ss.dpl]),
   (cs.isWritableData, [v.has .unrestricted, cs.dpl == 0, ss.dpl == 0]),
   (ldtr.usable, [ldtr.isLocalTable])] ++
   (long, [v.cr0.pg, v.cr4.pae]),
   (s.usable && !v.has .unrestricted && s.type ≤ᵇ 11, [s.rpl ≤ᵇ s.dpl])]
   (ss.usable, [ss.isWritableData || ss.isWritableDown, !ss.isSystem, ss.wellFormed]),
   (v.blockedByMovSs, [!v.injects [.external, .nmi], !v.leftEnclave]),
   (v.blockedByNmi, [!(v.has .virtualNmis && v.injects [.nmi])]),
   (v.blockedBySti || v.blockedByMovSs || v.inState .halted, [v.pends singleStep == steps]),
   (v.blockedBySti, [!v.blockedByMovSs, v.flags.ie, !v.injects [.external]]),
   (v.cr0.pg, [v.cr0.pe]),
   (v.cr4.fred && ss.dpl != 0, [ss.dpl == 3, v.flags.iopl == ring0, !v.blockedBySti])] ++
   (v.cr4.fred && ss.dpl == 0, [cs.long]),
   (v.flags.vm, [!long, v.cr0.pe]),
   (v.has .guest64 && cs.long, [!cs.big]),
   (v.has .loadGuestCet, [v.evenAbove c guestSsp])]
   (v.injects [.external], [v.flags.ie]),
   (v.inState .halted && injecting,
   (v.inState .halted, [v.ss.dpl == 0]),
   (v.inState .shutdown && injecting, [urgent]),
   (v.inState .waitForSipi, [!injecting])]
   (v.leftEnclave, [c.reports .sgxPresent || hidden])]
   (v.pends transaction,
  (true, v.fits 32 (guestBase .cs) :: [guestBase .fs, guestBase .gs].map (v.canonical c)) ::
  [(s.usable, [s.accessed, s.readable, !s.isSystem, s.wellFormed]),
  [(true,
  [(true,
  [(true, [Bits.subsetOf x (always ||| c.bitsFor [(busLock, .busLockDetect)])]),
  [(true, [c.vmx.hasActivity (v.get activityState).toNat]),
  [(true, [tr.usable, tr.isBusyTask32 || (tr.isBusyTask16 && !v.has .guest64)]),
  [(true, [v.fits 5 interruptibility, !v.blockedBySmi]),
  [(v.has .loadGuestEfer, [efer.lma == v.has .guest64, !v.cr0.pg || efer.lme == efer.lma])]
  [ldtr, tr].map fun s => (s.usable, [!s.isLocal, c.canonical s.base, s.isSystem, s.wellFormed])
  [Slot.es, .ds, .fs, .gs].flatMap fun k => v.dataRules (v.segmentFields k)
  [Slot.es, .ss, .ds].map fun k => ((v.segmentFields k).usable, [v.fits 32 (guestBase k)])
  else anyBoolIf (left.any fun w => v.agrees fields w && (rules v).noWorseThan (rules w))
  else if !c.aligned 12 link || link.toNat == current then pure false
  else pure ((← loadPhysical 32 link.toNat) == Bits.ofBool 1 (v.has .shadowing) ++ c.vmx.revision)
  if (rules v).hold then pure true
  if link == everyBit then pure true
  let always := hits ||| bitsAt [enabled, singleStep, transaction]
  let c ← cpu
  let c ← cpu
  let control := if v.has .loadDebug then DebugCtl.ofBits (v.get guestDebugCtl) else host
  let cs := v.cs
  let efer := Efer.known (v.get guestEfer)
  let failure ← EntryCheck.anyFailure
  let fits := Segmentation.canonical guest ((v.get guestRip).sshiftRight 1)
  let guest :=
  let guest := { (← regs) with cr4 := v.cr4 }
  let hidden ← anyBoolIf (c.has .hypervisor && (v.leftEnclave || v.pends transaction))
  let host := (← regs).debug.debugCtl
  let injecting := v.injected.valid
  let last := g.root.left.lookup g.address
  let ldtr := v.segmentFields .ldtr
  let left := last.filter (!·.lostGuest)
  let link := v.get linkPointer
  let long := v.has .guest64
  let r := (← regs).paging
  let skipped ← anyBoolIf (r.usesPae && r.cr3.toBits == v.get guestCr3)
  let ss := v.ss
  let steps := v.flags.tf && !control.btf
  let top ←
  let tr := v.segmentFields .tr
  let urgent := v.injects [.nmi] || v.injectsException VectorOf.machineCheck
  let v := g.vmcs
  let x := v.get pendingDebug
  misusedIf (failure.isSome && last.any Vmcs.lostGuest)
  pure (!top.any fun e => PageEntry.present e && PageEntry.hasReservedBit e c guest .paePdpt)
  pure (fits || (← showsIf .guestRipWide !fits))
  pure failure
  s.present && Bits.subsetOf s.rights Vmcs.definedRights &&
  Slot.all.flatMap fun k => [guestSelector k, guestBase k, guestLimit k, guestRights k]
  stuckUnless (failure.isSome || v.usesOnly c VmxControl.modelled)
  v.accepts left [activityState, interruptibility, pendingDebug] (·.eventRules c host hidden)
  v.accepts left [entryControls, guestEfer, guestCr0, guestCr3] (·.eferRules)
  v.accepts left segmentNumbers (·.segmentRules c)
  v.activityRules c ++ v.blockingRules c hidden ++ v.pendingDebugRules c host hidden
  v.systemSegmentRules c ++ v.baseRules c ++
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Checks on the guest's state. SDM 3C 29.3.1 and 29.8. -/
/-- A hypervisor may hide enclaves and transactions. -/
/-- Entries that the host already uses need not be checked. -/
/-- Present, with no reserved bit and a limit that fits the granularity. -/
/-- Rules that already failed at the exit may be skipped while their `fields` are unchanged. -/
/-- The bits above the widest address are equal, which is less than canonical. -/
/-- The DEBUGCTL that counts is the `host`'s, unless the entry loads the field. -/
/-- The exit qualification of a check that fails. After an exit that lost the guest no check is
@[expose] public section
def accepts (left : Option Vmcs) (fields : List Nat) (rules : Vmcs → EntryRules) : Sem Bool :=
def activityRules : EntryRules :=
def baseRules : EntryRules :=
def blockingRules (hidden : Bool) : EntryRules :=
def dataRules (s : SegmentFields) : EntryRules :=
def eferAccepted (left : Option Vmcs) : Sem Bool :=
def eferRules : EntryRules :=
def evenAbove (field : Nat) : Bool := c.canonical ((v.get field).sshiftRight 1)
def eventRules (host : DebugCtl) (hidden : Bool) : EntryRules :=
def eventsAccepted (left : Option Vmcs) : Sem Bool := do
def like8086 : Bool := s.base == s.selector <<< 4 && s.limit == 0xFFFF#64 && s.rights == 0xF3#64
def linkValid (current : PAddr) : Sem Bool := do
def pdptesValid : Sem Bool := do
def pendingDebugRules (host : DebugCtl) (hidden : Bool) : EntryRules :=
def protectedRules : EntryRules :=
def registerRules : EntryRules :=
def ripFitsPaging : Sem Bool := do
def segmentNumbers : List Nat :=
def segmentRules : EntryRules :=
def segmentsAccepted (left : Option Vmcs) : Sem Bool :=
def systemSegmentRules : EntryRules :=
def VmxGuest.guestFailure (g : VmxGuest) : Sem (Option Nat) := do
def wellFormed : Bool :=
end SegmentFields
end Vmcs
end X86
module
namespace SegmentFields
namespace Vmcs
namespace X86
open Insn Sem Virt PendingDebug
public import X86.Virt.Vmx.Check
skipped, and a failure is misuse. -/
variable (s : SegmentFields)
variable (v : Vmcs) (c : CpuModel)

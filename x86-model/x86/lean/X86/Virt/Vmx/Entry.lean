





















      (.ipiVirtualization, [sized pidPointerTable (8 * (v.get lastPidPointer).toNat + 8)])]
      exitsEarly := prompt && (← cpu).has .hypervisor }
      root := ← g.withShadowVmcs, vmcs := { v with launched := true }, delaysExits := !prompt
     (.eptpSwitching, [eptpList]), (.shadowing, [vmreadBitmap, vmwriteBitmap])])
     (.pml, [(pmlAddress, pageBytes)]), (.eptViolationVe, [(veInformation, pageBytes)]),
     (.postedInterrupts, [(postedDescriptor, 64)])]
     (exitQualification, Bits.ofNat 64 info)])
    (v.select pages).map (sized · pageBytes) ++
    (← v.msrEntries entryMsrLoad entryMsrLoadCount).zipIdx
    1 <ᵇ (g.structures.filter fun y => max start y.1 <ᵇ min (start + x.2) (y.1 + y.2)).length
    [(.ioBitmaps, [ioBitmapA, ioBitmapB]), (.useMsrBitmaps, [msrBitmaps]),
    [(.tprShadow, [(virtualApic, pageBytes)]), (.apicAccesses, [(apicAccess, pageBytes)]),
    [(exitReason, (Bits.ofNat 64 code).setBit ExitReason.entryFailed true),
    breakTrap := false, recognized := false, priority := 0#8, apicWrite := none
    cr0 := { v.cr0 with cd := r.cr0.cd, nw := r.cr0.nw }
    cr3 := .ofBits (v.get guestCr3), cr4 := v.cr4
    cs := guestSegment v .cs, cpl := (guestSegment v .ss).dpl
    efer := { r.efer with lma := long, lme := if v.cr0.pg then long else r.efer.lme }
    else pure (r.interruptShadow != .movSs)
    flags := .ofBits (v.get guestRflags), systemFlags := v.flags
    gdtr := ⟨v.get guestGdtrBase, Bits.zext 16 (v.get guestGdtrLimit)⟩
    gpr := r.gpr.set .rsp (v.get guestRsp), rip := v.get guestRip
    idtr := ⟨v.get guestIdtrBase, Bits.zext 16 (v.get guestIdtrLimit)⟩
    injecting := v.injected.valid && !v.injectsMonitorTrap
    interruptShadow := if v.blockedBySti then .sti else if v.blockedByMovSs then .movSs else .none
    ldtr := if (v.segmentFields .ldtr).usable then ldtr else .empty ldtr.selector
    let start := (g.vmcs.get x.1).toNat
    let x ← anyUnusable s.selector (← unusableBase s.base seg)
    msrLists.map (fun x => sized x.1 (16 * (v.get x.2).toNat)) ++
    nmiBlocked := v.blockedByNmi, monitored := [] }
    noted := pending &&& (hits ||| bitsAt [busLock])
    oneElement := false, pauses := none, deepWait := none, timeout := none }
    setSegment seg (if seg == .ss then { x with dpl := s.dpl } else x)
    sharesMisses := ← showsIf .apicPageMissed (v.has .apicAccesses) }
    stepTrap := pending.bit singleStep && stepped, breakTrap := pending.bit enabled }
    sysenter := v.sysenter guestSysenterCs guestSysenterEsp guestSysenterEip
    tr := ⟨system (guestSegment v .tr), (v.segmentFields .tr).taskSize⟩
    trapExit := none, lockExit := false, mtfExit := v.injectsMonitorTrap, stepTrap := false
    v.select [(.postedInterrupts, [sized postedDescriptor 64]),
    when (← v.loadable (← cpu) none [row]) (Sem.forM v.loadPlace (v.select [row]))
    { (← next.loadTraps) with
  (g.root.region :: v.shadowVmcs.toList ++ g.root.active.map (·.1)).map (·, pageBytes) ++
  alone.any fun x =>
  checkShortRoot (← regs).paging
  else anyBool
  else if event.kind == .softwareInterrupt || event.namesTrap then pure true
  else if r.cr4.fred || r.interruptShadow != .movSs || !software then pure false
  enterSpace { v.space (← startRegs) (← cpu).vmx.eptVpid with
  g.failEntry VmxExit.invalidGuest info
  g.leaseStructures
  g.loadHost (g.vmcs.setAll
  g.setGuest
  if !g.injecting then pure (g.activity == .active || g.activity == .halted)
  if (v.segmentFields (.ofSeg seg)).usable then setSegment seg s else do
  if g.injecting then .active else (ActivityState.all.find? g.vmcs.inState).getD .active
  leaveLongModeUnless (v.has .guest64)
  let acts := g.delivers || (g.vmcs.has .apicAccesses && g.activity != .waitForSipi)
  let alone : List (Nat × Nat) := g.vmcs.select
  let apart := VmcsRegister.outlastingEntry.flatMap fun row => row.2.map fun x => (row.1, [x])
  let blocked := (← startRegs).nmiBlocked
  let entries ← Sem.mapM (fun x => v.msrEntries x.1 x.2) msrLists
  let event := g.vmcs.injected
  let idle := [VmxControl.enableInvpcid, .enableVpid].any fun c => (v.get c.field).bit c.bit
  let ldtr := system (guestSegment v .ldtr)
  let loadValid := fun row => do
  let long := v.has .guest64
  let next ← g.changingApic (if acts then g.virtualizeTpr else pure g)
  let next ← if v.has .tprShadow then g.loadApic else pure g
  let pending := if ← g.keepsTraps then g.vmcs.get pendingDebug else 0#64
  let prompt ← showsBare .exitsIgnoreInterruptShadow
  let quiet := !v.injected.valid && v.get pendingDebug == 0#64 && v.inState .active
  let r ← regs
  let r ← regs
  let s := guestSegment v (.ofSeg seg)
  let s := v.segmentFields k
  let sized := fun field size => ((v.get field).toNat, size)
  let software := event.isOneOf [.softwareInterrupt, .softwareException]
  let stepped ← if g.injecting then showsIf .injectedIntSteps (pending.bit singleStep)
  let timer ← g.startTimer
  let v := g.vmcs
  let v := g.vmcs
  let v := g.vmcs
  let v := g.vmcs
  match g.vmcs.shadowVmcs with
  maybe clearUpperRsp
  misusedIf g.aliased
  modifyRegs (guestRegs v)
  modifyRegs fun r => { r with nmiBlocked := blocked }
  pure next
  pure { g with
  resume g.activity
  segment s.selector s.base s.limit (Bits.zext 16 s.rights) s.usable
  Sem.forM (fun f => lease (v.get f).toNat pageBytes) (v.select
  Sem.forM (fun row => whenShown .failedEntryLoads (loadValid row)) apart
  Sem.forM (fun x => onFault (v.loadGuestMsr x.1) fun _ => g.failEntry VmxExit.msrLoading (x.2 + 1))
  Sem.forM (lease · 16) (← anyOf [] (entries.flatten.map ([·])))
  Sem.forM (loadGuestData v) [.es, .ss, .ds, .fs, .gs]
  Sem.forM g.failGuestState (← g.guestFailure).toList
  Sem.forM v.loadPlace (v.select VmcsRegister.loadedAtEntry)
  setGuest
  stuckIf (g.vmcs.pends transaction)
  stuckIf (← showsIf .inactiveControlsAct (idle && !v.has .secondary))
  stuckUnless (!pending.bit singleStep || r.interruptShadow != .movSs || r.stepsInstructions)
  stuckUnless (next.trapExit.isNone || g.activity != .shutdown)
  stuckUnless (quiet || !v.leftEnclave)
  stuckUnless (v.cs.usable && !(v.cs.isWritableData && v.cs.long && v.has .guest64))
  stuckUnless (v.settingsAllowed (← cpu) && v.eferRules.hold)
  when (!(← regs).in64BitMode) narrowStack
  when (v.has .pml) (openLog (v.get pmlAddress) (v.get pmlIndex))
  whenShown .exitLosesUpperHalves (forgetUpperHalf .rsp)
  whenShownIf .failedEntryLoads g.delivers do (← g.virtualizePpr).savePpr
  writeApic fun a => { a with sipiVector := none, preemptionTimer := timer }
  { resetDue false r with
  { root := x, address := a, vmcs := v, delaysExits := true, exitsEarly := false, noted := 0#64
  | .ds | .es => anyWithin (bitsBelow 32)
  | .fs | .gs | .cs => pure base
  | .ss => anyWithin 0xFFFFFFF0#64
  | none => pure g.root
  | some a => do return g.root.hold a (← g.root.activated a)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A VM entry loads the guest. SDM 3C 29.3.2 to 29.8. -/
/-- After MOV SS the next instruction makes its own single-step trap. A step held over one that
/-- An exit for the TPR threshold that waits for the end of a shutdown is not modelled.
/-- Each structure in use, with its size. -/
/-- Not modelled: controls or EFER that went unchecked, a CS that is unusable or 64-bit data, and
/-- The entry makes a shadow VMCS active. SDM 3C 27.1. -/
/-- The pages and lists that the guest's run depends on. SDM 3C 27.11.4 and 32.1. -/
/-- Traps outlast an injection only as they would an INT n after MOV SS. -/
/-- Valid parts of the state may be loaded before a check fails. -/
/-- What changes as the guest runs, and the APIC-access page, overlap another structure.
@[expose] public section
def activity : ActivityState :=
def aliased : Bool :=
def enter : Sem Unit := do
def failEntry (code info : Nat) : Sem Unit := do
def failGuestState (info : Nat) : Sem Unit := do
def guestRegs (v : Vmcs) (r : Regs) : Regs :=
def guestSegment (v : Vmcs) (k : Slot) : Segment :=
def keepsTraps : Sem Bool := do
def leaseStructures : Sem Unit := do
def loadApic : Sem VmxGuest := do
def loadGuestData (v : Vmcs) (seg : Seg) : Sem Unit := do
def loadTraps : Sem VmxGuest := do
def narrowStack : Sem Unit := do
def ofRoot (x : VmxRoot) (a : PAddr) (v : Vmcs) : VmxGuest :=
def structures : List (PAddr × Nat) :=
def unusableBase (base : Bits 64) : Seg → Sem (Bits 64)
def withShadowVmcs : Sem VmxRoot :=
end VmxGuest
end X86
events or waits after an enclave was interrupted. -/
is not stepped is not modelled. -/
module
namespace VmxGuest
namespace X86
open Insn Sem Virt Vmcs PendingDebug
public import X86.Virt.Vmx.Apic
public import X86.Virt.Vmx.CheckControls
public import X86.Virt.Vmx.CheckGuest
SDM 3C 27.11 and 32.4.6.2. -/
SDM 3C 29.3.2.5 and 29.7.7. -/
variable (g : VmxGuest)

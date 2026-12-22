




















    (maybe (modifyRegs fun r => { r with interruptShadow := .sti }))
    (modifyRegs fun r => { r with interruptShadow := .none })
    (← v.msrEntries exitMsrLoad exitMsrLoadCount)
    (← v.msrEntries exitMsrStore exitMsrStoreCount)
    cpl := ring0, tr := ⟨⟨selectorIn v hostTrSelector, ⟨v.get hostTrBase, 0x67#32⟩, 0x8B#16⟩, .b32⟩
    cr0 := { Cr0.ofBits (v.get hostCr0) with cd := r.cr0.cd, nw := r.cr0.nw }
    cr3 := .ofBits (v.get hostCr3)
    cr4 := { cr4 with pae := cr4.pae || long, pcide := cr4.pcide && long, fred := cr4.fred && long }
    cs := if long then .flatCode64 code ring0 else .flatCode32 code ring0
    debug := { r.debug with dr7 := .ofBits 0#64, debugCtl := .ofBits 0#64 }
    efer := { r.efer with lma := long, lme := long }
    flags := .ofBits 0#64, systemFlags := .ofBits 0#64
    g.abort (← anyOf VmxAbort.pdptes [VmxAbort.leavingLongMode])
    gdtr := ⟨v.get hostGdtrBase, 0xFFFF#16⟩, idtr := ⟨v.get hostIdtrBase, 0xFFFF#16⟩
    gpr := r.gpr.set .rsp (v.get hostRsp), rip := v.get hostRip
    interruptShadow := .none, delivering := none, monitored := [] }
    ldtr := .empty (.null ring0)
    let other := (← cpu).signExtend (← anyBits 64)
    let x ← anyUnusable s ((given.filter fun _ => v.has .host64).getD other)
    selector := s, base := base, limit := ← anyBits 32, spareBits := ← anyBits 16 }
    setSegment seg (if seg == .ss then { x with dpl := ring0 } else x)
    sysenter := v.sysenter hostSysenterCs hostSysenterEsp hostSysenterEip
    { r with nmiBlocked := x.byVector VectorOf.nmi || (r.nmiBlocked && !v.has .virtualNmis) }
  (x.region :: x.active.map (·.1)).any fun a => a ≤ᵇ y.start && y.start ≤ᵇ a + 8
  anyFields ((fields.map (·.1)).filter holdsGuest)
  checkLeases
  checkShortRoot r.paging
  else pure v
  g.checkHostPdptes before
  g.excuseWrite during
  if !s.isNull then setSegment seg { Segment.flatData s ring0 with base := given.getD 0#64 } else do
  if v.has .pml then do pure (v.set pmlIndex (← closeLog (v.get pmlAddress) (v.get pmlIndex)))
  leaveSpace (some (v.space (← startRegs) (← cpu).vmx.eptVpid))
  let bad ← badPdptes r.paging (← pdptes r.paging)
  let before ← regs
  let code := selectorIn v (hostSelector .cs)
  let cr4 := Cr4.ofBits (v.get hostCr4)
  let delivering := during.event.isSome || (← regs).delivering.isSome
  let fail := g.abort VmxAbort.pdptes
  let fields := (← g.report x during) ++ (← g.guestState x during) ++ x.details
  let given := ([(Seg.fs, hostFsBase), (.gs, hostGsBase)].lookup seg).map v.get
  let kept := (← cpu).vmx.kept
  let left := (g.address, v) :: g.root.left.filter (·.1 != g.address)
  let long := v.has .host64
  let lost ← if (g.vmcs.setAll fields).lostGuest then loseGuest fields else pure []
  let r ← regs
  let s := selectorIn v (hostSelector seg)
  let same := before.paging.usesPae && before.cr3.toBits == r.cr3.toBits
  let start ← startRegs
  let v := g.vmcs.setAll ((fields ++ lost).map fun f => (f.1, f.2 &&& kept f.1))
  let v ← withLog saved
  maybe (modifyRegs fun r => { r with nmiBlocked := start.nmiBlocked })
  mayDropUpperRsp
  modifyRegs (hostRegs v)
  modifyRegs fun r =>
  modifyRegs fun r => { r with cr0.pg := false }
  pure { Segment.null (← anyBits 2) with
  resume .active
  resume .shutdown
  Sem.forM (fun a => onFault (v.storeMsr a) fun _ => g.abort VmxAbort.storingMsrs)
  Sem.forM (fun a => onFault (void (loadMsr a)) fun _ => g.abort VmxAbort.loadingMsrs)
  Sem.forM (fun k => do setGpr (.ofNumber k) (← anyBits 64)) (List.range 32)
  Sem.forM (loadHostData v) [.es, .ss, .ds, .fs, .gs]
  Sem.forM (VmcsRegister.write 0#64) (v.select VmcsRegister.clearedAtExit)
  Sem.forM v.loadPlace (v.select VmcsRegister.loadedAtExit)
  setLeases (·.filter g.root.makes)
  setLeases fun _ => []
  setMode .vmxAborted
  setVirt fun s => { s with mode := .vmxRoot (g.root.hold g.address v), injected := none }
  storePhysical (g.address + 4) indicator
  when (!(← regs).in64BitMode) (usuallyKeepUpperHalves .exitLosesUpperHalves)
  when ((← regs).efer.lma && !v.has .host64) do
  when (bad.any (·.present)) (if same then maybe fail else fail)
  when (delivering && (← regs).cr4.fred) mayUndoBlocking
  when (delivering || x.byVector VectorOf.x87Error)
  when (start.interruptShadow == .sti && !start.stepsInstructions)
  when g.delivers g.savePpr
  when x.nextRip.isSome clearResumeFlag
  writeApic fun a => { a with preemptionTimer := .stopped }
  { g with root.left := left }.loadHost v
  { resetDue false r with
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A VM exit saves the guest and loads the host. SDM 3C 30.4 to 30.7. -/
/-- After a time-out that reports the guest as lost, the guest fields that the exit writes and the
/-- Also ends an entry that fails. SDM 3C 29.8. -/
/-- An instruction that exits clears RF. A delivery or #MF ends the delay after STI or MOV SS. -/
/-- An unusable segment with any limit. -/
/-- FRED 11.6.3 says that a delivery cut short changes no state, unlike SDM 3C 30.1. While stepping,
/-- The check may be skipped if the same tables were in use. -/
/-- The guest's own write to the virtual APIC breaks no lease. -/
/-- The lease is on a VMXON region or an active VMCS, and so outlasts the guest's run. -/
/-- The processor touches memory no more, so it keeps no leases and walks no tables. -/
@[expose] public section
blocking by STI is not restored, as the exit need not save the pending step that goes with it. -/
def abort (indicator : Bits 32) : Sem α := do
def anyUnusable (s : Selector) (base : Bits 64) : Sem Segment := do
def apic : VirtualApic := (g.vmcs.get virtualApic).toNat
def checkHostPdptes (before : Regs) : Sem Unit := do
def delivers : Bool := g.vmcs.has .interruptDelivery
def excuseWrite (during : ExitContext) : Sem Unit := when during.apicWrite.isSome (release [g.apic])
def exit (x : VmxExit) (during : ExitContext) : Sem α := do
def hostRegs (v : Vmcs) (r : Regs) : Regs :=
def loadHost (saved : Vmcs) : Sem α := do
def loadHostData (v : Vmcs) (seg : Seg) : Sem Unit := do
def loseGuest (fields : VmcsFields) : Sem VmcsFields := do
def mayUndoBlocking : Sem Unit := do
def savePpr : Sem Unit := g.apic.write VirtualApic.ppr (Bits.zext 32 g.priority)
def selectorIn (v : Vmcs) (field : Nat) : Selector := .ofBits (Bits.zext 16 (v.get field))
def VmxRoot.makes (x : VmxRoot) (y : Lease) : Bool :=
def withLog (v : Vmcs) : Sem Vmcs := do
end VmxGuest
end X86
general registers hold any value. SDM 3C 30.2.1. -/
module
namespace VmxGuest
namespace X86
open Sem Virt Vmcs
public import X86.Virt.VirtualApic
public import X86.Virt.Vmx.Field
public import X86.Virt.Vmx.Save
variable {α : Type} (g : VmxGuest)

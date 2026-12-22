






















      (modifyRegs fun r => { r with interruptShadow := .movSs })
      owesEvent := v.injected.valid, exitsEarly := early, pauses := v.pauseCount, adjusted := []
      seen := none, offered := none, level := 0#8, busy := 0#4 }
    anyOf .none [(← regs).interruptShadow] else pure host
    else Sem.forM (fun x => occupy (area + x.1) x.2) vmrunParts
    fun x => (x.offset, x.value)
    if a.initPending then { a with sipiVector := none } else a))
    if ← shows .wholeSaveArea then occupy area pageBytes
    stuckUnless (← MsrSwitch.smmLocked.applies)
    trimDebugCtl
    v.restoreBranches
    whenShown .guestInterruptShadowHoldsTraps
    x != own && v.tlbCommand != 1 && (v.tlbCommand != 3 || !x.sameGuest own)
    { address := a, saveArea := saveArea.toNat, vmcb := v, host := fill 0#16384 (← v.exchanged)
   (Save.cr2, pageBytes - Save.cr2)]
   Save.debugCtl, Save.specCtrl] ++ branchFields
  (loaded.filter fun x => raw.fill [x] != raw && !alwaysWritten.contains x.offset).map
  [(0, Save.fs), (Save.gdtr, 16), (Save.idtr, 16), (Save.tr + 16, Save.star - (Save.tr + 16)),
  [attrib Save.cs, Save.cpl, Save.rflags, Save.rip, Save.rsp, Save.ssp, Save.isstAddr,
  changeMode guest
  checkLeases
  enterSpace (v.space host)
  fence (.buffered .sfence)
  forgetPast
  g.exit (.plain SvmExit.invalid) (.start .active)
  g.setGuest
  gpIf (!(← cpu).aligned 12 a)
  if owes then leakInterruptShadow else startGuest
  lease (a + x.1) x.2
  leaseBlock a
  leaveLongModeUnless guest.efer.lma
  let a ← implicitAddress size
  let bad := (← attempt (checkTarget guest.rip)).isLeft
  let c ← cpu
  let early ← anyBoolIf (c.has .hypervisor && [SvmExit.intr, SvmExit.nmi].any v.intercepts)
  let g : SvmGuest :=
  let guest ← trimDr6 (v.guestRegs c (← regs))
  let host := if (← startRegs).interruptShadow == .none then InterruptShadow.none else .sti
  let host ← regs
  let last := cached.find? fun x => x.2.guestAsid == v.guestAsid
  let late ← g.vmcb.refusedForEvent host guest
  let loaded ← v.exchanged
  let needs := fun d => do misusedIf (← showsIf d (← ask (.virt (.caches v.guestAsid))))
  let odd ← shows .refusedVmrunLoadsFree
  let others := (← regs).virt.entered.filter fun x =>
  let owes := g.owesEvent || (bad && !(← anyBoolIf (bad && guest.in64BitMode)))
  let own : AvicPages := ⟨v.frame physicalTable, v.frame nestedCr3, (v.word backingPage).toNat⟩
  let ran := last.filter fun x => (x.2.word exitCode).toNat != SvmExit.invalid
  let raw : Vmcb ← loadPhysical 16384 a
  let saveArea ← orStuck (← PlatformMsr.setting AmdMsr.vmHsavePa)
  let shadow ← if ← shows .hostShadowEnds then do
  let spare ← showsIf .spareCleanBitsCount v.spareClean
  let stale := others.any fun x => x.sameGuest own && x.backing != own.backing
  let v ← inForce raw
  let wp := fun (x : Vmcb) => (Cr0.ofBits (x.word Save.cr0)).wp
  let x ← anyOf (0, hostArea) ((Save.es, Save.fs - Save.es) :: vmrunParts.drop 1)
  loadGuest guest
  match op with
  mayGpIf (saveArea == 0#64)
  misusedIf (c.has .vmcbClean && !v.matchesCache spare (host.virt.vmcbCache.lookup a))
  misusedIf (saveArea.toNat == a)
  misusedIf (v.logs && [a, saveArea.toNat].contains (v.word pmlBase).toNat)
  misusedIf (← showsIf .apicPageIgnoresAsid (v.xAvic && stale))
  modifyRegs fun r => { guest with gpr := r.gpr, vec := r.vec }
  modifyRegs fun r => { r with interruptShadow := shadow }
  op.require
  pure a.toNat
  resume .active
  saveHost saveArea.toNat
  Sem.forM (fun x => setGpr x (guest.gpr.get x)) [.rax, .rsp]
  Sem.forM flush ((v.knownFlushes c).getD [])
  Sem.forM renew ((← regs).virt.leases.filter (·.occupied))
  setGif
  setVirt fun s => { s with entered := own :: others }
  setVirt fun v => { v with gif := true }
  stuckIf (← regs).virt.saveAreaUnknown
  stuckIf host.trapPending
  stuckUnless (!host.virt.pastUnknown || v.flushes == some [.allAsids])
  stuckUnless (v.runnable c guest && !(← showsIf .oddVmcb (v.contradicts guest)))
  trimCr0
  trimStack
  v.checkFlushed host.virt.vmcbCache
  v.checkSiblings
  v.restoreSpeculation
  when (!(← regs).virt.gif) (maybe (writeApic fun a =>
  when (!ran.any fun x => v.samePaging x.2) (needs .controlsNeedFlush)
  when ((← regs).interruptShadow == .sti) do
  when (guest.efer.lma && !(← regs).in64BitMode) (usuallyKeepUpperHalves .legacyUpperHalvesLost)
  when (late != odd) (modifyRegs fun r => { r with cr2 := guest.cr2, debug := guest.debug })
  when (late && g.vmcb.flag avicEnable) (maybe (g.refreshPpr g.vmcb.vTpr))
  when (ran.any fun x => wp v != wp x.2) (needs .writeProtectNeedsFlush)
  when (v.flag avicEnable) (g.answerDoorbell true)
  when (v.intercepts SvmExit.smi && !c.has .hypervisor) do
  when (← regs).virt.leases.isEmpty do
  when (← v.refuses host guest) (failVmrun g host guest)
  when odd (changeMode guest)
  when v.logs (openLog (v.word pmlBase) v.logIndex)
  when v.swapsBranches do
  { g with owesEvent := owes, adjusted := raw.adjustments loaded }.setGuest
  | .clgi => setVirt fun v => { v with gif := false }
  | .stgi => setGif
  | .vmload size => do Vmcb.execVmload (← place (← Vmcb.address size) .read)
  | .vmmcall | .skinit => stuck .system
  | .vmrun size => do Vmcb.execVmrun (← Vmcb.address size)
  | .vmsave size => do Vmcb.execVmsave (← place (← Vmcb.address size) .write)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The SVM instructions. APM 2 15.5 and 15.17. -/
/-- `place` gives the real address of the block. -/
/-- A save area at address 0 may be refused. Exits for system management are not modelled. The
/-- A startup signal that came while INIT was held back may be lost. -/
/-- An exit writes these even if the guest has not changed them. -/
/-- Compares with the last exit of a guest with this ASID, if it ran. -/
/-- One part is leased. Some run picks the part that software goes on to change. -/
/-- The area stays the processor's until its address is written again, as it may skip saving
/-- The guest's shadow acts as after STI or MOV SS. -/
/-- The parts of a page, as offset and size, that VMRUN may use: all but the fields of VMSAVE. -/
/-- Usually CR2 and DR6 are loaded just before the event is checked, and the mode stays. AVIC may
/-- What the change of mode may lose. -/
/-- What VMRUN delivers itself runs in the host's interrupt shadow, the guest's or none. -/
/-- With xAVIC, the page of any sibling that ran here since a flush may still be reached.
@[expose] public section
APM 2 15.29.4.3 names only the last one. -/
def address (size : Size16Up) : Sem PAddr := do
def adjustments (raw : Vmcb) (loaded : List Slot) : List (Nat × Bits 64) :=
def alwaysWritten : List Nat :=
def changeMode (guest : Regs) : Sem Unit := do
def checkFlushed (v : Vmcb) (cached : List (PAddr × Vmcb)) : Sem Unit := do
def checkSiblings (v : Vmcb) : Sem Unit := do
def execVmrun (a : PAddr) : Sem Unit := do
def failVmrun (g : SvmGuest) (host guest : Regs) : Sem Unit := do
def Insn.SvmOp.exec (op : SvmOp) : Sem Unit := op.runAt fun a _ => pure a
def Insn.SvmOp.runAt (place : PAddr → AccessKind → Sem PAddr) (op : SvmOp) : Sem Unit := do
def leakInterruptShadow : Sem Unit := do
def leaseBlock (a : PAddr) : Sem Unit := do
def loadGuest (guest : Regs) : Sem Unit := do
def saveHost (area : PAddr) : Sem Unit := do
def setGif : Sem Unit := do
def startGuest : Sem Unit := do
def vmrunParts : List (Nat × Nat) :=
end Vmcb
end X86
guest's stores follow the host's non-temporal stores (APM 2 15.25.8). In 64-bit mode a pending event
have written PPR by then. -/
may come before the #GP for the guest's bad RIP (15.5.1, Table 8-9). -/
module
namespace Vmcb
namespace X86
open Insn Sem Virt
public import X86.Insn.System.Privileged
public import X86.Insn.System.VirtualMachine
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.Check
public import X86.Virt.Svm.Exit
what has not changed. -/

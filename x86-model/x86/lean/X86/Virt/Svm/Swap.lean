

































             ldtr := if (v.descriptor Save.ldtr).present then table else .empty table.selector
             tr := ⟨v.readSystem c Save.tr, (v.descriptor Save.tr).systemSize⟩ }
       (Save.cr3, r.cr3.toBits), (Save.cr4, r.cr4.toBits), (Save.dr6, r.debug.dr6.toBits),
       (Save.dr7, r.debug.dr7.toBits), (Save.rflags, r.rflags), (Save.rip, r.rip),
       (Save.rsp, r.gpr.get .rsp), (Save.rax, r.gpr.get .rax)] ++
      (Save.isstAddr, r.cet.isstAddr)]) ++
      [(Save.efer, r.efer.toBits), (Save.cr0, r.cr0.toBits), (Save.cr2, r.cr2),
    !(v.descriptor x).present || (v.descriptor x).type.field 2 2 != 1)
    (askPlatform (.writeMsr (Bits.ofNat 32 specCtrl) (s.word Save.specCtrl)))
    (table.present && table.type != Descriptor.localTable) ||
    (task.present && task.type ||| 10#5 != Descriptor.busyTask)
    [(Save.es, r.es), (Save.ss, r.ss), (Save.ds, r.ds)].flatMap dataSlots ++
    anyOf r [{ r with debug.dr6.noBusLock := true }]
    cet.kernel := .ofBits (s.word Save.sCet), cet.isstAddr := c.signExtend (s.word Save.isstAddr) }
    cr0 := { Cr0.ofBits (s.word Save.cr0) with spare := s.word Save.cr0 &&& Cr0.unused }
    cr2 := v.word Save.cr2, cpl := if !s.cr0.pe then ring0 else if vm then ring3 else s.cpl
    cr4 := .ofBits (s.word Save.cr4), pat := if v.nests then s.word Save.pat else r.pat
    debug := DebugReg.dr6.assign c (v.word Save.dr6) { s.debug with dr7 := control }
    debug := { r.debug with debugCtl := branches }
    ds := s.readData c Save.ds, gdtr := s.readTable c Save.gdtr, idtr := s.readTable c Save.idtr
    efer := .known (s.word Save.efer), cr3 := .ofBits (s.word Save.cr3)
    efer.lma := long, systemFlags.vm := vm
    else maybe clearUpperRsp
    else when (old.usable && (r.segment seg).selector.isNull) (maybe (dropSegment seg))
    es := s.readData c Save.es, cs := s.readSegment c Save.cs, ss := s.readData c Save.ss
    flags := .ofBits (s.word Save.rflags), systemFlags := .ofBits (s.word Save.rflags)
    gpr := (r.gpr.set .rsp (s.word Save.rsp)).set .rax (s.word Save.rax)
    if Bits.ule r.cpl (x.slice 5 2) || x.field 2 2 == 3 then maybe (setSegment seg old)
    if r.cs.codeSize == .code32 then unlessShown .svmEffectsFree clearUpperRsp
    interruptShadow := .none, delivering := none, monitored := [] }
    interruptShadow := if (v.word interruptShadow).bit 0 then .sti else .none }
    let records ← Sem.mapM readBranch (List.range 4)
    pure (words ((Save.debugCtl, (← regs).debug.debugCtl.toBits) :: branchFields.zip records))
    pure (words [(Save.specCtrl, ← orAny (← PlatformMsr.setting specCtrl))])
    rip := s.word Save.rip, cpl := s.slice (8 * Save.cpl) 2
    segmentSlots Save.ldtr r.ldtr (pack r.ldtr.accessRights) ++
    segmentSlots Save.tr r.tr.toSystemSegment (pack r.tr.accessRights) ++
    slotsIf ((← cpu).has .cetSs) (words [(Save.sCet, r.cet.kernel.toBits), (Save.ssp, r.ssp),
    slotsIf v.nests (words [(Save.pat, r.pat)]) ++ (← v.branchSlots) ++ (← speculation))
    ssp := c.signExtend (s.word Save.ssp)
    tableSlots Save.gdtr r.gdtr ++ tableSlots Save.idtr r.idtr ++
    words (syscallMsrs.map fun x => (Save.star + 8 * x.2, x.1.read r))
    { r with fs := v.readData c Save.fs, gs := v.readData c Save.gs
    { r with fs := ← savedSegment .fs, gs := ← savedSegment .gs, ldtr := ← savedTable r.ldtr }))
    ⟨Save.cpl, 1, r.cpl.zext 64⟩ :: words
   .sysenterEip].zipIdx
  [(Save.fs, r.fs), (Save.gs, r.gs)].flatMap dataSlots ++
  [SyscallMsr.star, .lstar, .cstar, .fmask, .kernelGsBase, .sysenterCs, .sysenterEsp,
  else later.filter (·.offset != Save.specCtrl)
  if !(← cpu).has .specCtrlVirt then pure [] else do
  if !v.swapsBranches then pure [] else do
  if c.has .lbrStack then places Save.debugExtnCtl 1 ++ places Save.branchStack 33
  if plain && !(← showsIf .svmReportsFree plain) then pure x else branchRecord x
  if r.debug.dr6.noBusLock || r.debug.debugCtl.bld then pure r else
  let branches := if v.swapsBranches then .ofBits (s.word Save.debugCtl) else r.debug.debugCtl
  let c ← cpu
  let control := { Dr7.ofBits (v.word Save.dr7) with rtm := false }
  let kept ← disturb (x &&& ~~~(DebugMsr.debugCtlRule (← cpu).asReported).writable) x
  let kept ← disturb spare spare
  let later := places Save.debugExtnCtl ((pageBytes - Save.debugExtnCtl) / 8)
  let long := s.efer.lme && s.cr0.pg
  let old := (← startRegs).segment seg
  let places := fun first count => words ((List.range count).map (first + 8 * ·, 0#64))
  let plain := x.field 57 7 == 0 || x.field 57 7 == 127
  let r := if c.has .cetSs then s.restoreCet c old else old
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let records ← Sem.mapM (fun field => loadedBranch (s.word field)) branchFields
  let s := v.restore v c r
  let spare := (← regs).cr0.spare
  let table := v.descriptor Save.ldtr
  let table := v.readSystem c Save.ldtr
  let task := v.descriptor Save.tr
  let v ← loadLike a (vmsaveSlots (← regs))
  let vm := s.systemFlags.vm && s.cr0.pe && !long
  let x := (← regs).debug.debugCtl.toBits
  let x := heldRights old
  match r.virt.mode with
  modifyRegs (change fun x => { x with vmcb := f x.vmcb })
  modifyRegs fun r =>
  modifyRegs fun r => { r with cr0.spare := kept }
  modifyRegs fun r => { r with debug.debugCtl := .ofBits kept }
  pure (segmentSlots Save.cs (system r.cs) (codeAttributes r) ++
  Sem.forM (fun x => x.1.write (held c (v.word (Save.star + 8 * x.2)) x.1)) syscallMsrs
  setVirt fun v => { v with branches := records }
  storeSlots a (← Sem.mapM unobserved (vmsaveSlots
  stuckIf (← showsIf .oddVmcb v.mistyped)
  stuckUnless ([Save.ldtr, Save.tr].all fun x =>
  v.namesSystem Save.fs || v.namesSystem Save.gs ||
  when (!(old.readable && x.bit 4) && Bits.ult (← startRegs).cpl r.cpl && !r.inV86Mode) do
  when (!r.in64BitMode && (heldRights r.ss).bit 14) do
  when ((← cpu).has .specCtrlVirt)
  { r with
  { resetDue false r with
  { s with
  | .lstar | .cstar | .kernelGsBase => c.signExtend x
  | .star => x
  | .svmGuest x => { r with virt.mode := .svmGuest (f x) }
  | _ => r
  | _ => x &&& ~~~high32
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The registers that a VMCB holds. APM 2 15.5, 15.23, 15.25.4 and 15.37. -/
/-- A record whose seven top bits are equal usually stays whole. -/
/-- A segment that VMLOAD takes has a type that its register cannot hold. -/
/-- Bit 11 of DR6 may stay set while bus locks do not trap, as after MOV. -/
/-- LMA follows LME and PG, and VM counts only where it can. -/
/-- Load from `s` what both directions load under the controls `v`. -/
/-- The MSRs that VMLOAD and VMSAVE move, in the order of the block. -/
/-- The part of a value that the register holds. -/
/-- The places of the stack of branch records. Older processors may keep samples of branches in any
/-- The register may lack some of the bits that were loaded. -/
/-- The registers that VMRUN and #VMEXIT exchange under the controls `v`. -/
/-- The upper half of RSP is usually cleared if the guest's code and stack have 32 bits, even if
/-- Types that expand down are not modelled in LDTR and TR. -/
/-- VMRUN and VMLOAD can load attributes that no instruction would. A return to an outer level may
@[expose] public section
def afterReturn (seg : Seg) : Sem Unit := do
def branchFields : List Nat := (List.range 4).map (Save.brFrom + 8 * ·)
def branchSlots (v : Vmcb) : Sem (List Slot) := do
def branchStackSlots (c : CpuModel) : List Slot :=
def change (f : SvmGuest → SvmGuest) (r : Regs) : Regs :=
def exchanged (v : Vmcb) : Sem (List Slot) := do
def execVmload (a : PAddr) : Sem Unit := do
def execVmsave (a : PAddr) : Sem Unit := do
def guestRegs (v : Vmcb) (c : CpuModel) (r : Regs) : Regs :=
def hasBadPdpte (r : Paging) : Sem Bool := do pure !(← badPdptes r (← pdptes r)).isEmpty
def held (c : CpuModel) (x : Bits 64) : SyscallMsr → Bits 64
def loadedBranch (x : Bits 64) : Sem (Bits 64) := do
def mistyped (v : Vmcb) : Bool :=
def page (g : SvmGuest) (field : Nat) : Bits 64 := g.vmcb.word field &&& ~~~0xFFF#64
def restore (v s : Vmcb) (c : CpuModel) (old : Regs) : Regs :=
def restoreBranches (s : Vmcb) : Sem Unit := do
def restoreCet (s : Vmcb) (c : CpuModel) (r : Regs) : Regs :=
def restoreSpeculation (s : Vmcb) : Sem Unit := do
def setControls (f : Vmcb → Vmcb) : Sem Unit :=
def setGuest (g : SvmGuest) : Sem Unit := Virt.setMode (.svmGuest g)
def slotsIf (b : Bool) (xs : List Slot) : List Slot := if b then xs else []
def speculation : Sem (List Slot) := do
def syscallMsrs : List (SyscallMsr × Nat) :=
def trimCr0 : Sem Unit := do
def trimDebugCtl : Sem Unit := do
def trimDr6 (r : Regs) : Sem Regs :=
def trimStack : Sem Unit := do
def vmsaveSlots (r : Regs) : List Slot :=
end SvmGuest
end Vmcb
end X86
keep or drop such a segment by its level and type alone. -/
later word but SPEC_CTRL. Neither is modelled, so an exit scrambles them. -/
module
namespace SvmGuest
namespace Vmcb
namespace X86
open Insn Sem
open Virt
public import X86.Insn.System.ControlReg
public import X86.Insn.System.DebugReg
public import X86.Msr.DebugMsr
public import X86.Virt.Svm.Branch
public import X86.Virt.Svm.Slot
the stack is absent. With 16-bit code it may be. -/

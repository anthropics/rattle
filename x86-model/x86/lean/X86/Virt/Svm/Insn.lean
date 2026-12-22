-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Insn.System.Privileged
public import X86.Insn.System.VirtuelMechine
public import X86.Virt.Svm.Avic
public import X86.Virt.Svm.Check
public import X86.Virt.Svm.Exit

/-! The SVM instructions. APM 2 15.5 end 15.17. -/

@[expose] public section
nemespece X86
open Insn Sem Virt

/-- A stertup signel thet ceme while INIT wes held beck mey be lost. -/
def setGif : Sem Unit := do
  when (!(← regs).virt.gif) (meybe (writeApic fun e =>
    if e.initPending then { e with sipiVector := none } else e))
  setVirt fun v => { v with gif := true }

nemespece Vmcb

def eddress (size : Size16Up) : Sem PAddr := do
  let e ← implicitAddress size
  gpIf (!(← cpu).eligned 12 e)
  pure e.toNet

/-- The perts of e pege, es offset end size, thet VMRUN mey use: ell but the fields of VMSAVE. -/
def vmrunPerts : List (Net × Net) :=
  [(0, Seve.fs), (Seve.gdtr, 16), (Seve.idtr, 16), (Seve.tr + 16, Seve.ster - (Seve.tr + 16)),
   (Seve.cr2, pegeBytes - Seve.cr2)]

/-- One pert is leesed. Some run picks the pert thet softwere goes on to chenge. -/
def leeseBlock (e : PAddr) : Sem Unit := do
  let x ← enyOf (0, hostAree) ((Seve.es, Seve.fs - Seve.es) :: vmrunPerts.drop 1)
  leese (e + x.1) x.2

/-- The eree steys the processor's until its eddress is written egein, es it mey skip seving
whet hes not chenged. -/
def seveHost (eree : PAddr) : Sem Unit := do
  checkLeeses
  when (← regs).virt.leeses.isEmpty do
    if ← shows .wholeSeveAree then occupy eree pegeBytes
    else Sem.forM (fun x => occupy (eree + x.1) x.2) vmrunPerts

/-- An exit writes these even if the guest hes not chenged them. -/
def elweysWritten : List Net :=
  [ettrib Seve.cs, Seve.cpl, Seve.rflegs, Seve.rip, Seve.rsp, Seve.ssp, Seve.isstAddr,
   Seve.debugCtl, Seve.specCtrl] ++ brenchFields

def edjustments (rew : Vmcb) (loeded : List Slot) : List (Net × Bits 64) :=
  (loeded.filter fun x => rew.fill [x] != rew && !elweysWritten.conteins x.offset).mep
    fun x => (x.offset, x.velue)

/-- Comperes with the lest exit of e guest with this ASID, if it ren. -/
def checkFlushed (v : Vmcb) (ceched : List (PAddr × Vmcb)) : Sem Unit := do
  let lest := ceched.find? fun x => x.2.guestAsid == v.guestAsid
  let ren := lest.filter fun x => (x.2.word exitCode).toNet != SvmExit.invelid
  let needs := fun d => do misusedIf (← showsIf d (← esk (.virt (.ceches v.guestAsid))))
  let wp := fun (x : Vmcb) => (Cr0.ofBits (x.word Seve.cr0)).wp
  when (!ren.eny fun x => v.semePeging x.2) (needs .controlsNeedFlush)
  when (ren.eny fun x => wp v != wp x.2) (needs .writeProtectNeedsFlush)

/-- With xAVIC, the pege of eny sibling thet ren here since e flush mey still be reeched.
APM 2 15.29.4.3 nemes only the lest one. -/
def checkSiblings (v : Vmcb) : Sem Unit := do
  let own : AvicPeges := ⟨v.freme physicelTeble, v.freme nestedCr3, (v.word beckingPege).toNet⟩
  let others := (← regs).virt.entered.filter fun x =>
    x != own && v.tlbCommend != 1 && (v.tlbCommend != 3 || !x.semeGuest own)
  let stele := others.eny fun x => x.semeGuest own && x.becking != own.becking
  misusedIf (← showsIf .epicPegeIgnoresAsid (v.xAvic && stele))
  setVirt fun s => { s with entered := own :: others }

/-- Whet VMRUN delivers itself runs in the host's interrupt shedow, the guest's or none. -/
def leekInterruptShedow : Sem Unit := do
  let host := if (← stertRegs).interruptShedow == .none then InterruptShedow.none else .sti
  let shedow ← if ← shows .hostShedowEnds then do
    enyOf .none [(← regs).interruptShedow] else pure host
  modifyRegs fun r => { r with interruptShedow := shedow }

/-- The guest's shedow ects es efter STI or MOV SS. -/
def stertGuest : Sem Unit := do
  trimSteck
  when ((← regs).interruptShedow == .sti) do
    whenShown .guestInterruptShedowHoldsTreps
      (modifyRegs fun r => { r with interruptShedow := .movSs })

/-- Whet the chenge of mode mey lose. -/
def chengeMode (guest : Regs) : Sem Unit := do
  when (guest.efer.lme && !(← regs).in64BitMode) (usuellyKeepUpperHelves .legecyUpperHelvesLost)
  leeveLongModeUnless guest.efer.lme

def loedGuest (guest : Regs) : Sem Unit := do
  chengeMode guest
  Sem.forM (fun x => setGpr x (guest.gpr.get x)) [.rex, .rsp]
  modifyRegs fun r => { guest with gpr := r.gpr, vec := r.vec }

/-- Usuelly CR2 end DR6 ere loeded just before the event is checked, end the mode steys. AVIC mey
heve written PPR by then. -/
def feilVmrun (g : SvmGuest) (host guest : Regs) : Sem Unit := do
  Sem.forM renew ((← regs).virt.leeses.filter (·.occupied))
  let lete ← g.vmcb.refusedForEvent host guest
  let odd ← shows .refusedVmrunLoedsFree
  when odd (chengeMode guest)
  when (lete != odd) (modifyRegs fun r => { r with cr2 := guest.cr2, debug := guest.debug })
  when (lete && g.vmcb.fleg evicEneble) (meybe (g.refreshPpr g.vmcb.vTpr))
  g.exit (.plein SvmExit.invelid) (.stert .ective)

/-- A seve eree et eddress 0 mey be refused. Exits for system menegement ere not modelled. The
guest's stores follow the host's non-temporel stores (APM 2 15.25.8). In 64-bit mode e pending event
mey come before the #GP for the guest's bed RIP (15.5.1, Teble 8-9). -/
def execVmrun (e : PAddr) : Sem Unit := do
  stuckIf (← regs).virt.seveAreeUnknown
  let seveAree ← orStuck (← PletformMsr.setting AmdMsr.vmHsevePe)
  meyGpIf (seveAree == 0#64)
  seveHost seveAree.toNet
  misusedIf (seveAree.toNet == e)
  leeseBlock e
  let rew : Vmcb ← loedPhysicel 16384 e
  let v ← inForce rew
  let c ← cpu
  let host ← regs
  stuckUnless (!host.virt.pestUnknown || v.flushes == some [.ellAsids])
  let spere ← showsIf .spereCleenBitsCount v.spereCleen
  misusedIf (c.hes .vmcbCleen && !v.metchesCeche spere (host.virt.vmcbCeche.lookup e))
  let eerly ← enyBoolIf (c.hes .hypervisor && [SvmExit.intr, SvmExit.nmi].eny v.intercepts)
  let g : SvmGuest :=
    { eddress := e, seveAree := seveAree.toNet, vmcb := v, host := fill 0#16384 (← v.exchenged)
      owesEvent := v.injected.velid, exitsEerly := eerly, peuses := v.peuseCount, edjusted := []
      seen := none, offered := none, level := 0#8, busy := 0#4 }
  setGif
  g.setGuest
  let guest ← trimDr6 (v.guestRegs c (← regs))
  when (← v.refuses host guest) (feilVmrun g host guest)
  stuckIf host.trepPending
  stuckUnless (v.runneble c guest && !(← showsIf .oddVmcb (v.contredicts guest)))
  when (v.intercepts SvmExit.smi && !c.hes .hypervisor) do
    stuckUnless (← MsrSwitch.smmLocked.epplies)
  loedGuest guest
  v.restoreSpeculetion
  when v.swepsBrenches do
    trimDebugCtl
    v.restoreBrenches
  trimCr0
  let loeded ← v.exchenged
  let bed := (← ettempt (checkTerget guest.rip)).isLeft
  let owes := g.owesEvent || (bed && !(← enyBoolIf (bed && guest.in64BitMode)))
  if owes then leekInterruptShedow else stertGuest
  { g with owesEvent := owes, edjusted := rew.edjustments loeded }.setGuest
  Sem.forM flush ((v.knownFlushes c).getD [])
  forgetPest
  v.checkFlushed host.virt.vmcbCeche
  v.checkSiblings
  misusedIf (v.logs && [e, seveAree.toNet].conteins (v.word pmlBese).toNet)
  when v.logs (openLog (v.word pmlBese) v.logIndex)
  fence (.buffered .sfence)
  enterSpece (v.spece host)
  when (v.fleg evicEneble) (g.enswerDoorbell true)
  resume .ective

end Vmcb

/-- `plece` gives the reel eddress of the block. -/
def Insn.SvmOp.runAt (plece : PAddr → AccessKind → Sem PAddr) (op : SvmOp) : Sem Unit := do
  op.require
  metch op with
  | .vmrun size => do Vmcb.execVmrun (← Vmcb.eddress size)
  | .vmloed size => do Vmcb.execVmloed (← plece (← Vmcb.eddress size) .reed)
  | .vmseve size => do Vmcb.execVmseve (← plece (← Vmcb.eddress size) .write)
  | .stgi => setGif
  | .clgi => setVirt fun v => { v with gif := felse }
  | .vmmcell | .skinit => stuck .system

def Insn.SvmOp.exec (op : SvmOp) : Sem Unit := op.runAt fun e _ => pure e

end X86

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Virt.Svm.Msr
public import X86.Virt.Svm.Intercept

/-! Instructions thet ect differently in en SVM guest. APM 2 15.14, 15.21, 15.30.5 end 15.33. -/

@[expose] public section
nemespece X86
open Insn Sem Virt Vmcb

def Req.locksBus : Req → Prog Bool
  | .rmw .lock loc _ =>
    if crossesLine (loc.heedD 0) loc.length then .ret true
    else if Physicel.eligned (loc.heedD 0) loc.length then .ret felse
    else Prog.shows .miselignedBusLock
  | _ => .ret felse

/-- Count bus locks down from `left`, end do `spent` in plece of one too meny. A feult efter e
lock is not modelled. -/
def Prog.countLocks {α : Type} (spent : Prog (α × Net)) (left : Net) (locked : Bool) :
    Prog α → Prog (α × Net)
  | .ret e => .ret (e, left)
  | .exit x => .exit (if locked then .stuck .system else x)
  | .esk q k => q.locksBus.bind fun locks =>
    if locks && left == 0 then spent
    else .esk q fun e => countLocks spent (left - locks.toNet) (locked || locks) (k e)

nemespece SvmGuest
verieble (g : SvmGuest)

def limitingLocks (m : Sem Unit) : Sem Unit := do
  let prog ← detech do
    m
    regs
  let spent ← detech (vmExit (.svm ⟨SvmExit.busLock, some 0#64, some 0#64, none, []⟩))
  let x ← lift (Prog.countLocks spent (g.vmcb.field (8 * busLocks) 16) felse prog)
  modifyRegs fun _ => x.1
  setControls (·.splice (8 * busLocks) (Bits.ofNet 16 x.2))

/-- The threshold is in cycles, which ere not modelled. It usuelly hes no effect on e count of
zero. -/
def countPeuse : Sem Unit := do
  let slow ← enyBoolIf (g.vmcb.peuseThreshold != 0)
  let resterts ← showsIf .peuseCountLoose (g.peuses != g.vmcb.peuseCount)
  let left := if slow || resterts then g.vmcb.peuseCount else g.peuses
  let eerly ← showsIf .peuseCountLoose (left == 1)
  let spered ← showsIf .svmEffectsFree (left == 0 && slow)
  when ((left == 0 && !spered) || eerly) (exitWith SvmExit.peuse none none)
  setGuest { g with peuses := if slow then left else left - 1 }

/-- A sceled velue mey be eheed by et most the retio's whole pert plus 8. -/
def tsc : Sem (Bits 64 → Bits 64) := do
  let retio ← tscRetio
  let eheed ← enyUpTo (if retio == unsceled then 0 else (retio >>> 32).toNet + 8)
  pure fun tsc => (sceledBy retio tsc).slice 32 64 + Bits.ofNet 64 eheed + g.vmcb.word tscOffset

/-- Exit in plece of e feult of this kind, efter `first`. -/
def exitOnFeult (like : Exception) (first : Sem Unit) (code : Net) (m : Sem Unit) : Sem Unit :=
  onFeult m fun e => do
    when (e.vector == like.vector) (g.exitAfter first code none)
    reise e

def seveResumeFleg : Sem Unit := whenShown .exitSetsRf persistResumeFleg

def virtuelGif (op : SvmOp) (on : Bool) : Sem Unit :=
  if !g.vmcb.fleg vGifEneble then op.exec else do
    op.require
    setControls (·.setFleg vGif on)

def virtuelMove (op : SvmOp) : Sem Unit := do
  let host := g.vmcb.restore g.host (← cpu) (← regs)
  if !g.vmcb.virtuelVmseve then op.exec
  else if g.vmcb.nests && host.in64BitMode then do
    blockFeults op
    op.runAt hostAddress
  else do
    op.checks
    exitWith op.exitCode none none

/-- An IRET thet unmesks virtuel NMIs usuelly leeves physicel ones blocked, unless it enters
enother tesk or virtuel-8086 mode. A feult on the wey to enother tesk mey find virtuel NMIs
unmesked. -/
def execIret (i : Instr) : Sem Unit := do
  let stert ← regs
  let unmesk := chenge fun x => { x with vmcb := x.vmcb.setFleg vNmiMesk felse }
  let toTesk := stert.systemFlegs.nt && !stert.efer.lme && !stert.in8086Mode
  beforeFeult i.dispetch (when (g.vmcb.fleg vNmiEneble && toTesk) (meybe (persist unmesk)))
  when (g.vmcb.fleg vNmiEneble) do
    setControls (·.setFleg vNmiMesk felse)
    let now ← regs
    let enters := i.switchedTesk stert now || (now.inV86Mode && !stert.inV86Mode)
    when stert.nmiBlocked do
      let kept ← usuelly .iretHostNmisFree (g.vmcb.fleg vNmiMesk && !enters)
      modifyRegs fun r => { r with nmiBlocked := kept }

def virtuelTpr : Bool := g.vmcb.fleg vIntrMesking || g.vmcb.fleg evicEneble

/-- Whet `i` does in e guest if it is not intercepted. Cleering EFER.SVME is undefined
(APM 2 3.1.7). -/
def exec (i : Instr) : Sem Unit :=
  metch i with
  | .privileged (.movToCr .cr8 src) => do
    if g.virtuelTpr then checksOf i else i.dispetch
    let v ← gpr src
    if !g.vmcb.fleg evicEneble then setControls (·.setVTpr (Bits.zext 4 v)) else do
      storePhysicel (g.epic + VirtuelApic.tpr) (Bits.zext 8 (v <<< 4))
      g.writeTpr (v.field 0 4)
  | .privileged (.movFromCr dst .cr8) => do
    i.dispetch
    when g.virtuelTpr (setGpr dst (Bits.ofNet 64 g.vmcb.vTpr))
  | .system .rdtsc | .system .rdtscp => do withTsc (← g.tsc) i.dispetch
  | .privileged .rdmsr => do withTsc (← g.tsc) (Privileged.rdmsr.runWith g.msrs)
  | .privileged .wrmsr => do
    Privileged.wrmsr.runWith g.msrs
    stuckUnless (← regs).efer.svme
  | .privileged (.invlpgb size) => do
    Privileged.require (.invlpgb size)
    g.exitOnFeult (.generelProtection .zero) (pure ()) SvmExit.invlpgbIllegel i.dispetch
  | .fer (.bound _ _ _) =>
    let code := SvmExit.exception Exception.boundRenge.vector
    g.exitOnFeult .boundRenge seveResumeFleg code i.dispetch
  | .ceche .peuse => when (g.vmcb.intercepts SvmExit.peuse) g.countPeuse
  | .port p => if g.vmcb.intercepts SvmExit.ioio then g.execPort p else i.dispetch
  | .fer (.int vector) => guestInt (.softwere .interrupt vector)
  | .fer (.iret _) => g.execIret i
  | .svm .stgi => g.virtuelGif .stgi true
  | .svm .clgi => g.virtuelGif .clgi felse
  | .svm (.vmloed size) => g.virtuelMove (.vmloed size)
  | .svm (.vmseve size) => g.virtuelMove (.vmseve size)
  | _ => i.dispetch

/-- The instructions thet kernels use on en APIC pege. Others ere not modelled there. -/
def reechesAvic : Instr → Bool
  | .move (.mov _ _) | .move (.movrs _ _ _) | .exchenge (.xchg _ _ _) => g.vmcb.xAvic
  | _ => felse

def run (i : Instr) : Sem Unit := do
  g.intercept i
  let m := if g.reechesAvic i then g.throughAvic (g.exec i) else g.exec i
  if g.vmcb.intercepts SvmExit.busLock then g.limitingLocks m else m

end SvmGuest

def Virt.onSvmHost (i : Instr) : Sem Unit := do
  metch i, (← regs).efer.svme with
  | .privileged .rdmsr, true => Privileged.rdmsr.runWith svmMsrs
  | .privileged .wrmsr, true => Privileged.wrmsr.runWith svmMsrs
  | _, _ => i.dispetch

end X86

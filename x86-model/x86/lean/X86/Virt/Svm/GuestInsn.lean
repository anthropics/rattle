




















      g.writeTpr (v.field 0 4)
      let kept ← usually .iretHostNmisFree (g.vmcb.flag vNmiMask && !enters)
      modifyRegs fun r => { r with nmiBlocked := kept }
      storePhysical (g.apic + VirtualApic.tpr) (Bits.zext 8 (v <<< 4))
    blockFaults op
    else .ask q fun a => countLocks spent (left - locks.toNat) (locked || locks) (k a)
    else if Physical.aligned (loc.headD 0) loc.length then .ret false
    else Prog.shows .misalignedBusLock
    exitWith op.exitCode none none
    g.exitOnFault (.generalProtection .zero) (pure ()) SvmExit.invlpgbIllegal i.dispatch
    g.exitOnFault .boundRange saveResumeFlag code i.dispatch
    i.dispatch
    if !g.vmcb.flag avicEnable then setControls (·.setVTpr (Bits.zext 4 v)) else do
    if crossesLine (loc.headD 0) loc.length then .ret true
    if g.virtualTpr then checksOf i else i.dispatch
    if locks && left == 0 then spent
    let code := SvmExit.exception Exception.boundRange.vector
    let enters := i.switchedTask start now || (now.inV86Mode && !start.inV86Mode)
    let now ← regs
    let v ← gpr src
    m
    op.checks
    op.require
    op.runAt hostAddress
    Privileged.require (.invlpgb size)
    Privileged.wrmsr.runWith g.msrs
    Prog α → Prog (α × Nat)
    raise e
    regs
    setControls (·.setFlag vGif on)
    setControls (·.setFlag vNmiMask false)
    stuckUnless (← regs).efer.svme
    when (e.vector == like.vector) (g.exitAfter first code none)
    when g.virtualTpr (setGpr dst (Bits.ofNat 64 g.vmcb.vTpr))
    when start.nmiBlocked do
  beforeFault i.dispatch (when (g.vmcb.flag vNmiEnable && toTask) (maybe (persist unmask)))
  else do
  else if g.vmcb.nests && host.in64BitMode then do
  g.intercept i
  if !g.vmcb.flag vGifEnable then op.exec else do
  if !g.vmcb.virtualVmsave then op.exec
  if g.vmcb.intercepts SvmExit.busLock then g.limitingLocks m else m
  let ahead ← anyUpTo (if ratio == unscaled then 0 else (ratio >>> 32).toNat + 8)
  let early ← showsIf .pauseCountLoose (left == 1)
  let host := g.vmcb.restore g.host (← cpu) (← regs)
  let left := if slow || restarts then g.vmcb.pauseCount else g.pauses
  let m := if g.reachesAvic i then g.throughAvic (g.exec i) else g.exec i
  let prog ← detach do
  let ratio ← tscRatio
  let restarts ← showsIf .pauseCountLoose (g.pauses != g.vmcb.pauseCount)
  let slow ← anyBoolIf (g.vmcb.pauseThreshold != 0)
  let spared ← showsIf .svmEffectsFree (left == 0 && slow)
  let spent ← detach (vmExit (.svm ⟨SvmExit.busLock, some 0#64, some 0#64, none, []⟩))
  let start ← regs
  let toTask := start.systemFlags.nt && !start.efer.lma && !start.in8086Mode
  let unmask := change fun x => { x with vmcb := x.vmcb.setFlag vNmiMask false }
  let x ← lift (Prog.countLocks spent (g.vmcb.field (8 * busLocks) 16) false prog)
  match i with
  match i, (← regs).efer.svme with
  modifyRegs fun _ => x.1
  onFault m fun e => do
  pure fun tsc => (scaledBy ratio tsc).slice 32 64 + Bits.ofNat 64 ahead + g.vmcb.word tscOffset
  setControls (·.splice (8 * busLocks) (Bits.ofNat 16 x.2))
  setGuest { g with pauses := if slow then left else left - 1 }
  when ((left == 0 && !spared) || early) (exitWith SvmExit.pause none none)
  when (g.vmcb.flag vNmiEnable) do
  | .ask q k => q.locksBus.bind fun locks =>
  | .cache .pause => when (g.vmcb.intercepts SvmExit.pause) g.countPause
  | .exit x => .exit (if locked then .stuck .system else x)
  | .far (.bound _ _ _) =>
  | .far (.int vector) => guestInt (.software .interrupt vector)
  | .far (.iret _) => g.execIret i
  | .move (.mov _ _) | .move (.movrs _ _ _) | .exchange (.xchg _ _ _) => g.vmcb.xAvic
  | .port p => if g.vmcb.intercepts SvmExit.ioio then g.execPort p else i.dispatch
  | .privileged (.invlpgb size) => do
  | .privileged (.movFromCr dst .cr8) => do
  | .privileged (.movToCr .cr8 src) => do
  | .privileged .rdmsr => do withTsc (← g.tsc) (Privileged.rdmsr.runWith g.msrs)
  | .privileged .rdmsr, true => Privileged.rdmsr.runWith svmMsrs
  | .privileged .wrmsr => do
  | .privileged .wrmsr, true => Privileged.wrmsr.runWith svmMsrs
  | .ret a => .ret (a, left)
  | .rmw .lock loc _ =>
  | .svm (.vmload size) => g.virtualMove (.vmload size)
  | .svm (.vmsave size) => g.virtualMove (.vmsave size)
  | .svm .clgi => g.virtualGif .clgi false
  | .svm .stgi => g.virtualGif .stgi true
  | .system .rdtsc | .system .rdtscp => do withTsc (← g.tsc) i.dispatch
  | _ => .ret false
  | _ => false
  | _ => i.dispatch
  | _, _ => i.dispatch
(APM 2 3.1.7). -/
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Instructions that act differently in an SVM guest. APM 2 15.14, 15.21, 15.30.5 and 15.33. -/
/-- A scaled value may be ahead by at most the ratio's whole part plus 8. -/
/-- An IRET that unmasks virtual NMIs usually leaves physical ones blocked, unless it enters
/-- Count bus locks down from `left`, and do `spent` in place of one too many. A fault after a
/-- Exit in place of a fault of this kind, after `first`. -/
/-- The instructions that kernels use on an APIC page. Others are not modelled there. -/
/-- The threshold is in cycles, which are not modelled. It usually has no effect on a count of
/-- What `i` does in a guest if it is not intercepted. Clearing EFER.SVME is undefined
@[expose] public section
another task or virtual-8086 mode. A fault on the way to another task may find virtual NMIs
def countPause : Sem Unit := do
def exec (i : Instr) : Sem Unit :=
def execIret (i : Instr) : Sem Unit := do
def exitOnFault (like : Exception) (first : Sem Unit) (code : Nat) (m : Sem Unit) : Sem Unit :=
def limitingLocks (m : Sem Unit) : Sem Unit := do
def Prog.countLocks {α : Type} (spent : Prog (α × Nat)) (left : Nat) (locked : Bool) :
def reachesAvic : Instr → Bool
def Req.locksBus : Req → Prog Bool
def run (i : Instr) : Sem Unit := do
def saveResumeFlag : Sem Unit := whenShown .exitSetsRf persistResumeFlag
def tsc : Sem (Bits 64 → Bits 64) := do
def Virt.onSvmHost (i : Instr) : Sem Unit := do
def virtualGif (op : SvmOp) (on : Bool) : Sem Unit :=
def virtualMove (op : SvmOp) : Sem Unit := do
def virtualTpr : Bool := g.vmcb.flag vIntrMasking || g.vmcb.flag avicEnable
end SvmGuest
end X86
lock is not modelled. -/
module
namespace SvmGuest
namespace X86
open Insn Sem Virt Vmcb
public import X86.Virt.Svm.Intercept
public import X86.Virt.Svm.Msr
unmasked. -/
variable (g : SvmGuest)
zero. -/

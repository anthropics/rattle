-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Virt.Svm.Msr
public import X86.Virt.Svm.Intercept

/-! Instructions that act differently in an SVM guest. APM 2 15.14, 15.21, 15.30.5 and 15.33. -/

@[expose] public section
namespace X86
open Insn Sem Virt Vmcb

def Req.locksBus : Req → Prog Bool
  | .rmw .lock loc _ =>
    if crossesLine (loc.headD 0) loc.length then .ret true
    else if Physical.aligned (loc.headD 0) loc.length then .ret false
    else Prog.shows .misalignedBusLock
  | _ => .ret false

/-- Count bus locks down from `left`, and do `spent` in place of one too many. A fault after a
lock is not modelled. -/
def Prog.countLocks {α : Type} (spent : Prog (α × Nat)) (left : Nat) (locked : Bool) :
    Prog α → Prog (α × Nat)
  | .ret a => .ret (a, left)
  | .exit x => .exit (if locked then .stuck .system else x)
  | .ask q k => q.locksBus.bind fun locks =>
    if locks && left == 0 then spent
    else .ask q fun a => countLocks spent (left - locks.toNat) (locked || locks) (k a)

namespace SvmGuest
variable (g : SvmGuest)

def limitingLocks (m : Sem Unit) : Sem Unit := do
  let prog ← detach do
    m
    regs
  let spent ← detach (vmExit (.svm ⟨SvmExit.busLock, some 0#64, some 0#64, none, []⟩))
  let x ← lift (Prog.countLocks spent (g.vmcb.field (8 * busLocks) 16) false prog)
  modifyRegs fun _ => x.1
  setControls (·.splice (8 * busLocks) (Bits.ofNat 16 x.2))

/-- The threshold is in cycles, which are not modelled. It usually has no effect on a count of
zero. -/
def countPause : Sem Unit := do
  let slow ← anyBoolIf (g.vmcb.pauseThreshold != 0)
  let restarts ← showsIf .pauseCountLoose (g.pauses != g.vmcb.pauseCount)
  let left := if slow || restarts then g.vmcb.pauseCount else g.pauses
  let early ← showsIf .pauseCountLoose (left == 1)
  let spared ← showsIf .svmEffectsFree (left == 0 && slow)
  when ((left == 0 && !spared) || early) (exitWith SvmExit.pause none none)
  setGuest { g with pauses := if slow then left else left - 1 }

/-- A scaled value may be ahead by at most the ratio's whole part plus 8. -/
def tsc : Sem (Bits 64 → Bits 64) := do
  let ratio ← tscRatio
  let ahead ← anyUpTo (if ratio == unscaled then 0 else (ratio >>> 32).toNat + 8)
  pure fun tsc => (scaledBy ratio tsc).slice 32 64 + Bits.ofNat 64 ahead + g.vmcb.word tscOffset

/-- Exit in place of a fault of this kind, after `first`. -/
def exitOnFault (like : Exception) (first : Sem Unit) (code : Nat) (m : Sem Unit) : Sem Unit :=
  onFault m fun e => do
    when (e.vector == like.vector) (g.exitAfter first code none)
    raise e

def saveResumeFlag : Sem Unit := whenShown .exitSetsRf persistResumeFlag

def virtualGif (op : SvmOp) (on : Bool) : Sem Unit :=
  if !g.vmcb.flag vGifEnable then op.exec else do
    op.require
    setControls (·.setFlag vGif on)

def virtualMove (op : SvmOp) : Sem Unit := do
  let host := g.vmcb.restore g.host (← cpu) (← regs)
  if !g.vmcb.virtualVmsave then op.exec
  else if g.vmcb.nests && host.in64BitMode then do
    blockFaults op

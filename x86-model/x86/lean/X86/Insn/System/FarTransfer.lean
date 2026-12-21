-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Delivery
public import X86.Insn.General.SegmentInstr

/-! Jumps, calls and returns that load CS. The target is code of the present privilege level,
or a call gate: a descriptor that names an entry point, which a call may use to gain privilege. The
new segment selects the mode, which applies to the pushes of a call except under
`farCallPushesFirst`. Outside long mode the target may also be a task. SDM 3A 6.8, APM 2 4.11. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The offset to jump to, once CS is loaded. It may be checked before it is cut. -/
def farOffset (rip : Bits 64) : Sem (Bits 64) := do
  let r ← regs
  let outward := r.cpl != (← startRegs).cpl
  gpIf (← showsIf (if outward then .outerTargetCanonical else .narrowTargetCanonical)
    (!Segmentation.canonical r rip))
  gpIf (← showsIf .farTargetWhole (r.addressWidth.wrap rip != rip))
  pure (if ← quirk .farTargetTruncated then r.addressWidth.wrap rip else rip)

def enterCode (cs : Segment) (rip : Bits 64) (cpl : Bits 2) : Sem Unit := do
  setCode cs cpl
  jump (← farOffset rip)

/-- SDM 2A checks the shadow stack on direct CALL and JMP, APM 3 on CALL in long mode. -/
def enterSameLevel (cs : Segment) (rip : Bits 64) (calling : Bool) : Sem Unit := do
  enterCode cs rip (← regs).cpl
  let r ← regs
  let checked := r.efer.lma && !(← showsIf .highShadowOnJump (r.sspTooHigh && !calling))
  if checked then gpIf r.sspTooHigh else mayGpIf r.sspTooHigh
  narrowSsp

def directTarget (s : Selector) (d : Descriptor) : Sem Segment := do
  let r ← regs
  admitSegment s false
    (fun x => x.runnable r && x.runsAt r.cpl && (x.conforming || Bits.ule s.rpl r.cpl))
    .segmentNotPresent d

def checkVisible (s : Selector) (d : Descriptor) : Sem Unit := do
  raiseIf (!visibleAt (← regs).cpl s d.dpl) s.refused

def checkPresent (s : Selector) (d : Descriptor) : Sem Unit :=
  raiseIf (!d.present) (.segmentNotPresent ⟨.segment s, false⟩)

/-- The offset a call gate names. -/
def gateOffset (s : Selector) (gate : Descriptor) : Sem (Bits 64) := do
  let r ← regs
  let upperHalf : Sem Descriptor := do
    let upper ← readDescriptor s 1 false
    raiseIf (upper.type != 0#5) s.refused
    pure upper
  raiseIf r.cr4.fred s.refused
  checkVisible s gate
  let (_, upper) ← inTurn .systemChecksReorder (checkPresent s gate)
    (if r.efer.lma then upperHalf else pure ⟨0#64⟩)
  pure (gate.gateTarget r upper)

/-- In long mode a gate leads to 64-bit code. -/
def gateCode (gate : Descriptor) (valid : Segment → Bool) : Sem Segment := do
  let long := (← regs).efer.lma
  loadSegment gate.gateSelector false
    (fun d => d.isCode && (d.codeSize == .code64 || !long) && valid d) .segmentNotPresent

/-- Switch to the task that `s` names, directly or through a gate. -/
def switchTask (how : TaskSwitch) (s : Selector) (d : Descriptor) : Sem Unit := do
  checkVisible s d
  if d.type == Descriptor.taskGate then do
    checkPresent s d
    how.run d.gateSelector
  else how.run s

/-- A jump to code outside 64-bit mode usually clears the upper half of RSP. -/
def jumpProtected (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
  let r ← regs
  let d ← readDescriptor s 0 false
  if d.hasType r Descriptor.callGate then do
    let early ← gateOffset s d
    enterSameLevel (← gateCode d (·.runsAt r.cpl)) (← loadLate early (gateOffset s d)) false
  else if d.isSystem && !r.efer.lma then switchTask .jump s d
  else do enterSameLevel (← directTarget s d) (← offset) false
  when (!(← regs).in64BitMode && (← gpr .rsp) >>> 32 != 0#64)
    (unlessShown .upperRspFree clearUpperRsp)
  setTracker .waiting

def farJump (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
  if (← regs).in8086Mode then do jumpReal s (← offset) else jumpProtected s offset

def pushCaller (size : Size) (r : Regs) (guard : Sem Unit) : Sem Unit :=
  pushWords [pure (.value (Bits.zext size.bits r.cs.selector.toBits)),
    pure (.value (Bits.zext size.bits r.rip))] guard

/-- A token that is not aligned to 8 is refused, or taken in a way that is not modelled. -/
def enforceCall (size : Size) (old : Regs) : Sem Unit := do
  let r ← regs
  when (r.shadowActive && r.cpl != old.cpl && (r.cet.plSsp.get r.cpl).toNat % 8 != 0)
    (maybe (stuck .system))
  enterShadow old size none
  setTracker .waiting

/-- The frame is pushed before the upper halves become undefined. -/
def callSameLevel (size : Size) (cs : Segment) (rip : Bits 64) (direct : Bool) : Sem Unit := do
  let r ← regs
  let crosses := direct && r.efer.lma && cs.codeSize != r.cs.codeSize
  unlessShownIf .farCallPushesFirst crosses (selectCode cs r.cpl)
  pushCaller size r (scratch (enterSameLevel cs rip true))
  enterSameLevel cs rip true
  widenFrom r
  enforceCall size r

/-- Switch to the stack the task-state segment holds for the new level. -/
def callInnerLevel (cs : Segment) (offset : Sem (Bits 64)) : Sem Unit := do
  let r ← regs
  setCode cs r.cpl
  whenShown .gateTargetCheckedFirst do checkTarget (← offset)
  let sp ← longModeStack (Tss.levelSlot cs.dpl) false
  let rip ← offset
  let top := sp - 32#64
  Delivery.writeWords (framePrivilege false cs.dpl) (raise (.stackFault .zero)) top
    [r.rip, Bits.zext 64 r.cs.selector.toBits, ← gpr .rsp, Bits.zext 64 r.ss.selector.toBits]
    (checkTarget rip)
  enterCode cs rip cs.dpl
  enforceCall .b64 r
  setSegment .ss (Segment.null cs.dpl)
  setGpr .rsp top

/-- Slot `i` of the caller's stack, in a call to level `cpl`. -/
def gateParameter (size : Size) (cpl : Bits 2) (i : Nat) : Sem (MoveSource size.bits) := scratch do
  whenQuirk .gateCopiesAsCallee (unlessShown .gateRightsFree do
    modifyRegs fun r => { r with cpl := cpl }
    unlessShown .gateRightsFree (setSystemFlags fun f => { f with ac := true }))
  let offset ← stackOffset (Bits.ofNat 64 (i * size.bytes))
  copyFrom size.bits (← locate .ss offset size.bytes .read)

/-- The slots may be read before anything is pushed. -/
def gateParameters (size : Size) (cpl : Bits 2) (count : Nat) :
    Sem (List (Prog (MoveSource size.bits))) := do
  let ahead ← showsIf .systemChecksReorder (count != 0)
  Sem.mapM (fun i => do
    let early ← if ahead then do pure (← attempt (gateParameter size cpl i)).getRight?
      else pure none
    detach (orLoad (gateParameter size cpl) (i, early))) (List.range count).reverse

/-- Outside long mode the gate gives a number of parameters to copy to the new stack. -/
def callInnerLegacy (size : Size) (count : Nat) (cs : Segment) (rip : Bits 64) : Sem Unit := do
  let r ← regs
  let far := fun (s : Selector) (offset : Bits 64) =>
    [pure (MoveSource.value (Bits.zext size.bits s.toBits)),
     pure (.value (Bits.zext size.bits offset))]
  let parameters ← gateParameters size cs.dpl count
  setCode cs cs.dpl
  whenShown .gateTargetCheckedFirst (checkTarget rip)
  switchStack false
  let stack := ErrorIndex.segment (← regs).ss.selector
  let free ← showsIf .errorCodeFree (count != 0)
  let code : ErrorCode := ⟨← anyOf stack (if free then [.none] else []), false⟩

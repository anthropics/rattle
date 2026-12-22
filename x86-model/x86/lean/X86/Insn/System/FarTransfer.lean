










































      else pure none
      modifyRegs fun x => { x with rip := rip }
      void shadow
     pure (.value (Bits.zext size.bits offset))]
    (!Segmentation.canonical r rip))
    (checkTarget rip)
    (far r.ss.selector (r.gpr.get .rsp) ++ copied ++ far r.cs.selector r.rip) rip
    (fun d => d.isCode && (d.codeSize == .code64 || !long) && valid d) .segmentNotPresent
    (fun x => x.runnable r && x.runsAt r.cpl && (x.conforming || Bits.ule s.rpl r.cpl))
    (if r.efer.lma then upperHalf else pure ⟨0#64⟩)
    (maybe (stuck .system))
    (unlessShown .upperRspFree clearUpperRsp)
    .segmentNotPresent d
    [pure (MoveSource.value (Bits.zext size.bits s.toBits)),
    [r.rip, Bits.zext 64 r.cs.selector.toBits, ← gpr .rsp, Bits.zext 64 r.ss.selector.toBits]
    beforeFault (enterCode cs rip cs.selector.rpl) do
    checkPresent s d
    detach (orLoad (gateParameter size cpl) (i, early))) (List.range count).reverse
    enterSameLevel (← gateCode d (·.runsAt r.cpl)) (← loadLate early (gateOffset s d)) false
    how.run d.gateSelector
    if ← anyBoolIf r.shadowActive then do pure (some (← shadowToResume r)) else pure none
    inTurnUnder loads faults (stackSelector size (offset + size.bytes)) (stackWord size offset)
    jumpReal s rip
    let early ← gateOffset s d
    let early ← if ahead then do pure (← attempt (gateParameter size cpl i)).getRight?
    let offset := if ← shows .accessesReorder then stackWord size 0 else pure target.offset
    let rip ← offset
    let target ← farUnder .loadsReorder .laterFaultFirst size 0
    let upper ← readDescriptor s 1 false
    let x ← inTurnLocking (frameOrder kind) (callerStack kind size offset s) (returnSegment s)
    modifyRegs fun r => { r with cpl := cpl }
    moveStack (Bits.zext 64 parameters)
    parLocking (callerOf .ret size popped target.selector) offset
    pure (.value (Bits.zext size.bits r.rip))] guard
    pure (x.2, x.1)
    pure upper
    pushCaller size r (checkTarget rip)
    raise s.refused
    raiseIf (upper.type != 0#5) s.refused
    returnWithStack .ret cs rip stack
    Sem (List (Prog (MoveSource size.bits))) := do
    Sem (Option FarAddress) := do
    Sem (Segment × Option FarAddress) := do
    Sem (Segment × Option FarAddress) := do
    Sem Unit := do
    shadow
    unlessShown .gateRightsFree (setSystemFlags fun f => { f with ac := true }))
    void (withRegs (← leavingState r) (loadShadow 64 (r.ssp + k)))
    whenQuirk .refusedReturnReadsCode (void (readDescriptor s 0 false))
  admitSegment s false
  callerOf kind size offset (← stackSelector size size.bytes)
  checkVisible s d
  checkVisible s gate
  copyFrom size.bits (← locate .ss offset size.bytes .read)
  Delivery.writeWords (framePrivilege false cs.dpl) (raise (.stackFault .zero)) top
  else callProtected size s offset
  else do callInnerLegacy (gate.gateSize r) (gate.bits.field 32 5) cs (← offset)
  else do callSameLevel size (← directTarget s d) (← offset) true
  else do enterSameLevel (← directTarget s d) (← offset) false
  else do pure (some (← farOnStack (frameOrder kind) size offset))
  else how.run s
  else if Bits.ult s.dpl r.cpl && !s.conforming then dropSegment seg
  else if d.isSystem && !r.efer.lma then switchTask .call s d
  else if d.isSystem && !r.efer.lma then switchTask .jump s d
  else if r.efer.lma then callInnerLevel cs offset
  else inTurnLocking (frameOrder kind) (returnSegment s) (callerStack kind size offset s)
  else readingFrames size [popped, popped + size.bytes] (returnProtected size parameters)
  else when s.selector.isNull (dropIfNull seg)
  else whenShown .returnDisablesNull (setSegment seg { s with kind := .unusable })
  enforceCall .b64 r
  enforceCall size r
  enforceCall size r
  enterCode cs rip (← regs).cpl
  enterCode cs rip cs.dpl
  enterCode cs rip cs.selector.rpl
  enterCode cs rip r.cpl
  enterSameLevel cs rip true
  enterShadow old size none
  farUnder .accessesReorder faults size offset
  gpIf (← showsIf (if outward then .outerTargetCanonical else .narrowTargetCanonical)
  gpIf (← showsIf .farTargetWhole (r.addressWidth.wrap rip != rip))
  if !s.readable then setSegment seg { s with selector := .null ring0 }
  if (← regs).in8086Mode then do jumpReal s (← offset) else jumpProtected s offset
  if (← regs).in8086Mode then returnReal size popped
  if checked then gpIf r.sspTooHigh else mayGpIf r.sspTooHigh
  if cs.rpl == (← regs).cpl then pure none
  if cs.runsAt r.cpl then do callSameLevel (gate.gateSize r) cs (← offset) false
  if d.hasType r Descriptor.callGate then callThroughGate s d
  if d.hasType r Descriptor.callGate then do
  if d.type == Descriptor.taskGate then do
  if r.in8086Mode then do
  if ← shows .returnDropsNull then dropSegment seg
  if ← showsIf .outerStackReadFirst (kind == .ret) then do
  jump (← farOffset rip)
  jump rip
  jumpReal target.selector target.offset
  let ((cs, outer), rip) ← if ← shows .laterFaultFirst then free else faultsInOrder free ordered
  let (_, upper) ← inTurn .systemChecksReorder (checkPresent s gate)
  let (selector, rip) ←
  let (ss, early) ← inTurnLocking .frameFaultsReorder (loadStack stack.selector) arrive
  let ahead ← showsIf .systemChecksReorder (count != 0)
  let arrive := scratch do
  let checked := r.efer.lma && !(← showsIf .highShadowOnJump (r.sspTooHigh && !calling))
  let code : ErrorCode := ⟨← anyOf stack (if free then [.none] else []), false⟩
  let copied := parameters.map fun p => onFault (lift p) (if free then frameFault code else raise)
  let crosses := direct && r.efer.lma && cs.codeSize != r.cs.codeSize
  let cs ← gateCode gate fun x => Bits.ule x.dpl r.cpl
  let cut := frame % 2 ^ stackBits r
  let d ← readDescriptor s 0 false
  let d ← readDescriptor s 0 false
  let early ← showsIf .frameFaultsReorder (cs.codeSize != r.cs.codeSize)
  let far := fun (s : Selector) (offset : Bits 64) =>
  let free := parLocking (farReturnFrame .ret size popped) (stackWord size 0)
  let free ← showsIf .errorCodeFree (count != 0)
  let late := if ← showsIf .releasedLengthCut (cut != frame) then cut else frame
  let long := (← regs).efer.lma
  let offset := loadLate (← gateOffset s gate) (gateOffset s gate)
  let offset ← stackOffset (Bits.ofNat 64 (i * size.bytes))
  let ordered := do
  let outward := r.cpl != (← startRegs).cpl
  let parameters ← gateParameters size cs.dpl count
  let popped := 2 * size.bytes + parameters.toNat
  let popped := 2 * size.bytes + parameters.toNat
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let rip ← offset
  let s := (← regs).segment seg
  let s := r.segment seg
  let shadow := [0#64, 8#64, 16#64].map fun k => do
  let shadow := do
  let sp ← longModeStack (Tss.levelSlot cs.dpl) false
  let stack := ErrorIndex.segment (← regs).ss.selector
  let top := sp - 32#64
  let upperHalf : Sem Descriptor := do
  let width := stackBits (← regs)
  let words := offsets.map fun k => void (stackWord size k)
  loadSegment gate.gateSelector false
  loadSegment s false (fun d => d.runnable r && d.runsAt s.rpl) .segmentNotPresent
  match outer with
  moveStack (Bits.ofNat 64 frame)
  narrowSsp
  pure (gate.gateTarget r upper)
  pure (if ← quirk .farTargetTruncated then r.addressWidth.wrap rip else rip)
  pure ⟨selector, rip⟩
  pushCaller size r (scratch (enterSameLevel cs rip true))
  pushGateFrame code count
  pushWords [pure (.value (Bits.zext size.bits r.cs.selector.toBits)),
  raiseIf (!d.present) (.segmentNotPresent ⟨.segment s, false⟩)
  raiseIf (!visibleAt (← regs).cpl s d.dpl) s.refused
  raiseIf r.cr4.fred s.refused
  readingAhead ((if r.inUserMode then [] else words) ++ if r.shadowActive then shadow else []) m
  restoreStack stack.offset
  returnCode s
  returnRealTo frame (← farOnStack .frameFaultsReorder size 0)
  returnShadow r kind early
  returnShadow r kind none
  Sem.mapM (fun i => do
  setCode cs cpl
  setCode cs cs.dpl
  setCode cs cs.selector.rpl
  setCode cs r.cpl
  setGpr .rsp top
  setSegment .ss (Segment.null cs.dpl)
  setSegment .ss ss
  setStack saved
  setTracker .waiting
  setTracker .waiting
  switchStack false
  unlessShownIf .farCallPushesFirst crosses (selectCode cs r.cpl)
  when (!(← regs).in64BitMode && (← gpr .rsp) >>> 32 != 0#64)
  when (!early) (moveStack (Bits.ofNat 64 late))
  when (Bits.ult s.rpl r.cpl || (r.cr4.fred && s.rpl != r.cpl)) do
  when (cs.selector.rpl != r.cpl) (Sem.forM dropIfPrivileged [.es, .ds, .fs, .gs])
  when (r.shadowActive && r.cpl != old.cpl && (r.cet.plSsp.get r.cpl).toNat % 8 != 0)
  when (width == 32 || (← showsIf .returnLoadsWideStack (width == 16))) (setGpr .rsp saved)
  when early (moveStack (Bits.ofNat 64 frame))
  whenQuirk .gateCopiesAsCallee (unlessShown .gateRightsFree do
  whenQuirk .targetBeforeStackSegment (void arrive)
  whenQuirkIf .narrowReturnClearsRsp (width == 16) clearUpperRsp
  whenShown .gateTargetCheckedFirst (checkTarget rip)
  whenShown .gateTargetCheckedFirst do checkTarget (← offset)
  widenFrom r
  | .iret => .frameFaultsReorder
  | .ret => .laterFaultFirst
  | none => returnOnStack .ret cs rip popped
  | some stack => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Jumps, calls and returns that load CS. The target is code of the present privilege level,
/-- A jump to code outside 64-bit mode usually clears the upper half of RSP. -/
/-- A segment the new level may not use becomes null. SDM 2A IRET, APM 3 IRET and 2 4.5.1. -/
/-- A segment under a null selector, which the 8086 modes can leave usable, becomes null, becomes
/-- A token that is not aligned to 8 is refused, or taken in a way that is not modelled. -/
/-- In long mode a gate leads to 64-bit code. -/
/-- On a narrow stack the upper half of RSP may be cleared. -/
/-- Outside long mode the gate gives a number of parameters to copy to the new stack. -/
/-- SDM 2A checks the shadow stack on direct CALL and JMP, APM 3 on CALL in long mode. -/
/-- Slot `i` of the caller's stack, in a call to level `cpl`. -/
/-- Switch to the stack the task-state segment holds for the new level. -/
/-- Switch to the task that `s` names, directly or through a gate. -/
/-- The caller's stack is saved at `offset` if the level changed. -/
/-- The code segment to return to, at the level its selector requests. -/
/-- The frame is pushed before the upper halves become undefined. -/
/-- The frame is released at the stack width of either mode. -/
/-- The offset a call gate names. -/
/-- The offset may be read again while the descriptor is read. -/
/-- The offset to jump to, once CS is loaded. It may be checked before it is cut. -/
/-- The shadow frame and, below level 3, the stack words at `offsets` may be read ahead. -/
/-- The shadow frame may be read before the target and the stack segment. -/
/-- The slots may be read before anything is pushed. -/
@[expose] public section
`farCallPushesFirst`. Outside long mode the target may also be a task. SDM 3A 6.8, APM 2 4.11. -/
def callerOf (kind : FarReturn) (size : Size) (offset : Nat) (s : Selector) :
def callerStack (kind : FarReturn) (size : Size) (offset : Nat) (cs : Selector) :
def callInnerLegacy (size : Size) (count : Nat) (cs : Segment) (rip : Bits 64) : Sem Unit := do
def callInnerLevel (cs : Segment) (offset : Sem (Bits 64)) : Sem Unit := do
def callProtected (size : Size) (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
def callSameLevel (size : Size) (cs : Segment) (rip : Bits 64) (direct : Bool) : Sem Unit := do
def callThroughGate (s : Selector) (gate : Descriptor) : Sem Unit := do
def checkPresent (s : Selector) (d : Descriptor) : Sem Unit :=
def checkVisible (s : Selector) (d : Descriptor) : Sem Unit := do
def directTarget (s : Selector) (d : Descriptor) : Sem Segment := do
def dropIfNull (seg : Seg) : Sem Unit := do
def dropIfPrivileged (seg : Seg) : Sem Unit := do
def enforceCall (size : Size) (old : Regs) : Sem Unit := do
def enterCode (cs : Segment) (rip : Bits 64) (cpl : Bits 2) : Sem Unit := do
def enterSameLevel (cs : Segment) (rip : Bits 64) (calling : Bool) : Sem Unit := do
def farCall (size : Size) (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
def farJump (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
def farOffset (rip : Bits 64) : Sem (Bits 64) := do
def farOnStack (faults : Choice) (size : Size) (offset : Nat) : Sem FarAddress :=
def farReturn (size : Size) (parameters : Bits 16) : Sem Unit := do
def farReturnFrame (kind : FarReturn) (size : Size) (offset : Nat) :
def farUnder (loads faults : Choice) (size : Size) (offset : Nat) : Sem FarAddress := do
def frameOrder : FarReturn → Choice
def gateCode (gate : Descriptor) (valid : Segment → Bool) : Sem Segment := do
def gateOffset (s : Selector) (gate : Descriptor) : Sem (Bits 64) := do
def gateParameter (size : Size) (cpl : Bits 2) (i : Nat) : Sem (MoveSource size.bits) := scratch do
def gateParameters (size : Size) (cpl : Bits 2) (count : Nat) :
def jumpProtected (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
def pushCaller (size : Size) (r : Regs) (guard : Sem Unit) : Sem Unit :=
def readingFrames (size : Size) (offsets : List Nat) (m : Sem Unit) : Sem Unit := do
def restoreStack (saved : Bits 64) : Sem Unit := do
def returnCode (s : Selector) : Sem Segment := do
def returnOnStack (kind : FarReturn) (cs : Segment) (rip : Bits 64) (frame : Nat) : Sem Unit := do
def returnProtected (size : Size) (parameters : Bits 16) : Sem Unit := do
def returnReal (size : Size) (frame : Nat) : Sem Unit := do
def returnRealTo (frame : Nat) (target : FarAddress) : Sem Unit := do
def returnSegment (s : Selector) : Sem Segment := do
def returnWithStack (kind : FarReturn) (cs : Segment) (rip : Bits 64) (stack : FarAddress) :
def switchTask (how : TaskSwitch) (s : Selector) (d : Descriptor) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
new segment selects the mode, which applies to the pushes of a call except under
open Sem
or a call gate: a descriptor that names an entry point, which a call may use to gain privilege. The
public import X86.Delivery.Delivery
public import X86.Insn.General.SegmentInstr
unusable or is kept. -/

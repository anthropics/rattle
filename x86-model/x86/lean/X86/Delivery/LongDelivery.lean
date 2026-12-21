











    (do admitGate e (e.faultCode (.gate e.vector)) (← gateHalf e 0)) (gateHalf e 1)
    (fun d => d.codeSize == .code64 && Bits.ule d.dpl r.cpl) .segmentNotPresent
    (writeWords (framePrivilege false cpl) refused top words (raiseIf badTarget targetFault))
  -- The handler's stack is aligned down to 16 bytes.
  else if cpl == r.cpl then pure (r.gpr.get .rsp)
  else longModeStack (Tss.levelSlot cpl) e.setsExt
  else pure none
  if gate.stack != 0#3 then do pure (some (← entry.read 64 0 (.generalProtection .zero)))
  if gate.stack != 0#3 then longModeStack (Tss.dedicatedSlot gate.stack) e.setsExt
  inTurn .systemChecksReorder
  let (lower, upper) ← readGate e
  let badTarget := !Segmentation.canonical r gate.target
  let cpl := cs.handlerLevel r.cpl
  let cs ← loadSegment lower.gateSelector e.setsExt
  let entry : SystemTable := ⟨r.cet.isstAddr + Bits.zext 64 (gate.stack ++ 0#3), 7#32⟩
  let frame ← savedFrame e r.cs.selector
  let gate := Gate.ofEntry r lower (← loadLate upper (gateHalf e 1))
  let named := if ← usually .errorCodeFree namesStack then .segment ss else .none
  let outside := Exception.generalProtection (e.faultCode (.gate e.vector))
  let r ← regs
  let r ← regs
  let r ← regs
  let refused := badStack (gate.stack != 0#3 && cpl == r.cpl && (← quirk .istFaultNamesSs)) e
  let sp ← handlerStack e (.ofEntry r lower upper) cpl
  let ss := (← regs).ss.selector
  let targetFault := Exception.generalProtection (e.faultCode .none)
  let top := (sp &&& ~~~15#64) - Bits.ofNat 64 (8 * words.length)
  let words := (← errorCode e).toList ++ frame.words
  raise (.stackFault ⟨named, e.setsExt && !(← shows .badStackInternal)⟩)
  return ⟨← (← regs).idtr.table.read 64 (16 * e.vector.toNat + 8 * k) outside⟩
  saveFrames e (frame.interrupted r) .b64 (handlerShadow gate)
  setCode cs cpl
  setCode cs r.cpl
  setGpr .rsp top
  startHandler gate
  when (cpl != r.cpl) (setSegment .ss (Segment.null cpl))
  whenShownIf .stackTopChecked (!Segmentation.canonical r sp) refused
(SDM) or after them (APM). -/
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Delivery in long mode. SDM 3A 7.14, APM 2 8.9. -/
/-- The first half may be checked before the second is read. -/
/-- The manuals give different error codes. SDM 2A INT n, APM 3 INT. -/
/-- The mode changes before the frame is built. A non-canonical target faults before the pushes
/-- The table has eight 8-byte entries, indexed by the number of the dedicated stack. -/
@[expose] public section
def badStack (namesStack : Bool) (e : Interrupt) : Sem Unit := do
def enterLong (e : Interrupt) : Sem Unit := do
def gateHalf (e : Interrupt) (k : Nat) : Sem Descriptor := do
def handlerShadow (gate : Gate) : Sem (Option (Bits 64)) := do
def handlerStack (e : Interrupt) (gate : Gate) (cpl : Bits 2) : Sem (Bits 64) := do
def readGate (e : Interrupt) : Sem (Descriptor × Descriptor) :=
end Delivery
end X86
module
namespace Delivery
namespace X86
open Sem
public import X86.Delivery.Gate
public import X86.Delivery.Tss

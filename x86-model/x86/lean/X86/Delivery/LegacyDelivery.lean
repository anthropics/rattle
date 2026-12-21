












      ((data ++ outer ++ inner).map fun w => pure (.value (Bits.zext size.bits w))) gate.target
      (switchStack e.setsExt)
    (r.idtr.table.read 32 (4 * e.vector.toNat) (.generalProtection .zero))
    .segmentNotPresent (if premarked then d.setAccessed else d)
    modifyRegs fun x => { x with cpl := cs.dpl }
    pushGateFrame (e.faultCode (if cpl == r.cpl then .none else .segment stack)) 0
    raise (.generalProtection (e.faultCode (.segment s)))
    whenQuirkIf .refusedHandlerTriesStack (!cs.conforming && cs.dpl != r.cpl)
  (TaskSwitch.interrupt e (← errorCode e)).run task
  else enterGate e (g.gateSize r) (.ofEntry r g ⟨0#64⟩)
  enter8086 (← savedFrame e r.cs.selector)
  if g.isTaskGate r then enterTask e g.gateSelector
  if loads then do setSegment seg (← loadData seg (.null ring0)) else dropSegment seg
  if ← shows .framePaddingFree then padded s else pure (Bits.zext 64 s.toBits)
  jumpReal (.ofBits (handler.slice 16 16)) (Bits.zext 64 (handler.slice 0 16))
  let code := e.faultCode (.gate e.vector)
  let cpl := cs.handlerLevel r.cpl
  let cs ← admitSegment s e.setsExt (fun x => x.isCode && Bits.ule x.dpl r.cpl)
  let cs ← handlerCode e gate.selector
  let d ← readDescriptor s 0 e.setsExt
  let data ← Sem.mapM (fun seg => framed (r.segment seg).selector) (leftBehind r)
  let early ← entry
  let entry ← r.idtr.table.read 64 (8 * e.vector.toNat) (.generalProtection code)
  let frame ← savedFrame e (← regs).cs.selector
  let frame ← savedFrame e r.cs.selector
  let g ← admitGate e code ⟨entry⟩
  let handler ← if ← shows .systemChecksReorder then entry else pure early
  let inner := [frame.rflags, ← framed frame.cs, frame.rip] ++ (← errorCode e).toList
  let loads := (← quirk .nullSelectorBaseLoose) || (← shows .leavingV86DropsBase)
  let outer ← if cpl == r.cpl then pure [] else do pure [← framed frame.ss, frame.rsp]
  let premarked ← quirkIf .refusedHandlerUnmarked refused
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let refused := r.inV86Mode && ((d.segment s).conforming || (d.segment s).dpl != ring0)
  let stack := (← regs).ss.selector
  let words := [frame.rflags.slice 0 16, frame.cs.toBits, frame.rip.slice 0 16]
  modifyRegs frame.interrupted
  pure cs
  pushAll (words.map fun w => pure (.value w)) (checkTarget (Bits.zext 64 (early.slice 0 16)))
  saveFrames e (frame.interrupted r) size (pure none) do
  Sem.forM clearSegment (leftBehind r)
  setCode cs cpl
  setRflags frame.rflags
  setSystemFlags fun f => { f with ie := false, tf := false, ac := false, rf := false }
  startHandler gate
  when (cpl != r.cpl) (switchStack e.setsExt)
  when (refused && !d.present) (maybe (raise (.generalProtection (e.faultCode (.segment s)))))
  when refused do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Delivery outside long mode. SDM 3A 7.12 and 3B 23.3, APM 2 8.6 to 8.8. -/
/-- AMD loads a null selector. APM 3 INT. -/
/-- Entries take 8 bytes. -/
/-- The `entry` is a far address, read before or after the pushes. -/
/-- The frame is saved in the interrupted task. -/
/-- The segments saved and dropped, in the order they are pushed. -/
/-- Virtual-8086 code is left only for level 0, but the stack of another level may fault first.
@[expose] public section
A refused segment may be treated as present, and as marked accessed already. -/
def clearSegment (seg : Seg) : Sem Unit := do
def enter8086 (frame : ReturnFrame) (entry : Sem (Bits 32)) : Sem Unit := do
def enterGate (e : Interrupt) (size : Size) (gate : Gate) : Sem Unit := do
def enterProtected (e : Interrupt) : Sem Unit := do
def enterReal (e : Interrupt) : Sem Unit := do
def enterTask (e : Interrupt) (task : Selector) : Sem Unit := do
def framed (s : Selector) : Sem (Bits 64) := do
def handlerCode (e : Interrupt) (s : Selector) : Sem Segment := do
def leftBehind (r : Regs) : List Seg := if r.inV86Mode then [.gs, .fs, .ds, .es] else []
end Delivery
end X86
module
namespace Delivery
namespace X86
open Sem
public import X86.Delivery.TaskSwitch

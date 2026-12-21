-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.TaskSwitch

/-! Delivery outside long mode. SDM 3A 7.12 and 3B 23.3, APM 2 8.6 to 8.8. -/

@[expose] public section
namespace X86
open Sem
namespace Delivery

/-- Virtual-8086 code is left only for level 0, but the stack of another level may fault first.
A refused segment may be treated as present, and as marked accessed already. -/
def handlerCode (e : Interrupt) (s : Selector) : Sem Segment := do
  let r ← regs
  let d ← readDescriptor s 0 e.setsExt
  let refused := r.inV86Mode && ((d.segment s).conforming || (d.segment s).dpl != ring0)
  when (refused && !d.present) (maybe (raise (.generalProtection (e.faultCode (.segment s)))))
  let premarked ← quirkIf .refusedHandlerUnmarked refused
  let cs ← admitSegment s e.setsExt (fun x => x.isCode && Bits.ule x.dpl r.cpl)
    .segmentNotPresent (if premarked then d.setAccessed else d)
  when refused do
    modifyRegs fun x => { x with cpl := cs.dpl }
    whenQuirkIf .refusedHandlerTriesStack (!cs.conforming && cs.dpl != r.cpl)
      (switchStack e.setsExt)
    raise (.generalProtection (e.faultCode (.segment s)))
  pure cs

/-- The segments saved and dropped, in the order they are pushed. -/
def leftBehind (r : Regs) : List Seg := if r.inV86Mode then [.gs, .fs, .ds, .es] else []

/-- AMD loads a null selector. APM 3 INT. -/
def clearSegment (seg : Seg) : Sem Unit := do
  let loads := (← quirk .nullSelectorBaseLoose) || (← shows .leavingV86DropsBase)
  if loads then do setSegment seg (← loadData seg (.null ring0)) else dropSegment seg

def framed (s : Selector) : Sem (Bits 64) := do
  if ← shows .framePaddingFree then padded s else pure (Bits.zext 64 s.toBits)

def enterGate (e : Interrupt) (size : Size) (gate : Gate) : Sem Unit := do
  let r ← regs
  let cs ← handlerCode e gate.selector
  let cpl := cs.handlerLevel r.cpl

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.EventKind
public import X86.Sem.ShadowFrame
public import X86.Sem.SegmentLoad

/-! What every mode of delivery shares: the table entry that names a handler, and the frame saved
for it. -/

@[expose] public section
namespace X86
open Sem

/-- An interrupt or trap gate: the IDT entry of a handler. -/
structure Gate where
  selector : Selector
  target : Bits 64
  /-- A trap gate leaves the interrupt flag as it was. -/
  isTrap : Bool
  /-- A dedicated stack from 1 to 7, only in long mode, or 0 for the usual one. -/
  stack : Bits 3

def Gate.ofEntry (r : Regs) (g upper : Descriptor) : Gate :=
  { selector := g.gateSelector, target := g.gateTarget r upper
    isTrap := g.hasType r Descriptor.trapGate
    stack := if r.efer.lma then g.bits.slice 32 3 else 0#3 }

/-- The level at which a handler runs when it is entered from level `cpl`. -/
def Segment.handlerLevel (cs : Segment) (cpl : Bits 2) : Bits 2 :=
  if cs.conforming then cpl else cs.dpl

/-- What delivery saves and IRET restores. -/
structure ReturnFrame where
  rip : Bits 64
  cs : Selector
  rflags : Bits 64
  rsp : Bits 64
  ss : Selector

/-- Lowest address first. -/
def ReturnFrame.words (f : ReturnFrame) : List (Bits 64) :=
  [f.rip, Bits.zext 64 f.cs.toBits, f.rflags, f.rsp, Bits.zext 64 f.ss.toBits]

/-- `r` with the saved return address, which differs only after a double fault. -/
def ReturnFrame.interrupted (f : ReturnFrame) (r : Regs) : Regs :=
  { r with rip := f.rip, cs.selector := f.cs }

def Sem.frameFault {α : Type} (code : ErrorCode) : Exception → Sem α
  | .stackFault _ => raise (.stackFault code)
  | e => raise (e.withExternal code.external)

/-- For one push of a transfer to level `cpl` through a gate. CR4.SMAP bars the kernel from user
pages unless the AC flag is set, and neither manual says whether the flag covers these pushes.
It usually does, unless `ignoresAc`. -/
def Sem.framePrivilege (ignoresAc : Bool) (cpl : Bits 2) : Sem Privilege := do
  let r ← regs
  if cpl == ring3 then pure .user
  else if ← usuallyIf .gateRightsFree ignoresAc (r.cr4.smap && r.systemFlags.ac) then
    pure .implicit
  else pure (.supervisor r.systemFlags.ac)

/-- The stack slot `i` places below the stack pointer, for a push through a gate. -/
def Sem.frameSlot (ignoresAc : Bool) (n i : Nat) : Sem Loc := do
  let r ← regs
  let la ← linearAligned .ss (← stackOffset (-Bits.ofNat 64 (i * (n / 8)))) (n / 8) .write
  lift (Physical.locate la (n / 8) ⟨.write, ← framePrivilege ignoresAc r.cpl, r.addressWidth⟩)

/-- Push the frame of a transfer through a gate. A full stack reports `code`. After the old stack
come `copied` parameters. -/
def Sem.pushGateFrame {n : Nat} (code : ErrorCode) (copied : Nat)
    (frame : List (Sem (MoveSource n))) (target : Bits 64) : Sem Unit := do
  let inOrder ← shows .framePushedInOrder
  let ignoresAc ← quirk .gateCopiesIgnoreAc
  let slot := fun i =>
    onFault (frameSlot (ignoresAc && 2 <ᵇ i && i ≤ᵇ 2 + copied) n i) (frameFault code)
  onFault (pushTo inOrder slot frame (checkTarget target)) fun e =>
    raise (e.withExternal code.external)

namespace Delivery

def reportsFetch (acc : Access) : Sem Bool := do
  let r ← regs
  if ← showsIf .fetchBitNeedsNxe (!(r.efer.nxe && r.cr4.pae)) then anyBool
  else pure (acc.isFetch && ((r.efer.nxe && r.cr4.pae) || r.cr4.smep))

/-- SDM 3A 5.7, APM 2 8.4.2. -/
def pageFaultCode (acc : Access) (cause : PageFaultCause) : Sem (Bits 64) := do
  pure (Bits.ofFlags 64
    [(0, cause != .notPresent), (1, acc.stores), (2, acc.isUser), (3, cause == .reservedBit),
     (4, ← reportsFetch acc), (5, cause == .protectionKey), (6, acc.isShadow),
     (15, cause == .notEnclave)])

def errorCode : Interrupt → Sem (Option (Bits 64))
  | .exception (.invalidTss c) | .exception (.segmentNotPresent c) | .exception (.stackFault c)
  | .exception (.generalProtection c) => pure (some c.toBits)
  | .exception .doubleFault => pure (some 0#64)
  | .injected x => pure (x.errorCode.map (Bits.zext 64))
  | .exception (.alignmentCheck external) => pure (some (Bits.ofBool 64 external))
  | .exception (.controlProtection cause) => pure (some cause.toBits)
  | .exception (.pageFault _ acc cause) => do return some (← pageFaultCode acc cause)

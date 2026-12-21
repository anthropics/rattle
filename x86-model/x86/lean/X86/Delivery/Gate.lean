




























             ie := f.ie && gate.isTrap }
      pure { frame with rip := ← anyBits 64, cs := .ofBits (← anyBits 16) }
     (15, cause == .notEnclave)])
     (4, ← reportsFetch acc), (5, cause == .protectionKey), (6, acc.isShadow),
    (frame : List (Sem (MoveSource n))) (target : Bits 64) : Sem Unit := do
    (push : Sem Unit) : Sem Unit := do
    (words : List (Bits 64)) (guard : Sem Unit) : Sem Unit := do
    (words.zipIdx.reverse.map fun x => do return ⟨.value x.1, ← slot x.2⟩) guard
    [(0, cause != .notPresent), (1, acc.stores), (2, acc.isUser), (3, cause == .reservedBit),
    else pure frame
    faultResumeFlag (!(← regs).efer.lma) false
    faultResumeFlag mayClear (address >>> 4 == (← regs).uintr.upidAddr >>> 4)
    if (← regs).systemFlags.rf then anyBool else shows .debugTrapsInexact
    if (← regs).systemFlags.rf then pure true else shows .trapResumeFlagFree
    if ← shows .doubleFaultFrameFree then do
    isTrap := g.hasType r Descriptor.trapGate
    let mayClear := acc.privilege == .implicit || mayBeInNewTask (← startRegs)
    locateLinear (← regs) (top + Bits.ofNat 64 (8 * k)) 8 ⟨.write, ← privilege, .b64⟩ refused
    onFault (frameSlot (ignoresAc && 2 <ᵇ i && i ≤ᵇ 2 + copied) n i) (frameFault code)
    pure .implicit
    push
    push
    raise (e.withExternal code.external)
    shadow (← lookup)
    shadow none
    stack := if r.efer.lma then g.bits.slice 32 3 else 0#3 }
    { f with tf := false, nt := false, rf := false, vm := false
    ⟨r.rip, cs, r.flags.toBits ||| flags.toBits, r.gpr.get .rsp, r.ss.selector⟩
  /-- A dedicated stack from 1 to 7, only in long mode, or 0 for the usual one. -/
  /-- A trap gate leaves the interrupt flag as it was. -/
  [f.rip, Bits.zext 64 f.cs.toBits, f.rflags, f.rsp, Bits.zext 64 f.ss.toBits]
  cs : Selector
  else do
  else if mayKeep then anyOf true [r.systemFlags.rf] else pure true
  else if r.efer.lma && r.shadowActive then do shadow (← par (scratch push) lookup).2
  else if ← usuallyIf .gateRightsFree ignoresAc (r.cr4.smap && r.systemFlags.ac) then
  else pure (.supervisor r.systemFlags.ac)
  else pure (acc.isFetch && ((r.efer.nxe && r.cr4.pae) || r.cr4.smep))
  if cpl == ring3 then pure .user
  if cs.conforming then cpl else cs.dpl
  if ← shows .trapResumeFlagFree then anyBool else do pure ((← regs).systemFlags.rf && kept)
  if ← showsIf .faultClearsRf mayClear then pure false
  if ← showsIf .fetchBitNeedsNxe (!(r.efer.nxe && r.cr4.pae)) then anyBool
  if ← showsIf .shadowFrameFirst r.shadowActive then do
  isTrap : Bool
  let flags := { r.systemFlags with rf := ← savedResumeFlag e }
  let frame : ReturnFrame :=
  let handles := [Descriptor.interruptGate, Descriptor.trapGate].any (g.hasType r) || g.isTaskGate r
  let ignoresAc ← quirk .gateCopiesIgnoreAc
  let inOrder ← shows .framePushedInOrder
  let la ← linearAligned .ss (← stackOffset (-Bits.ofNat 64 (i * (n / 8)))) (n / 8) .write
  let lookup := mayMarkExternal e dedicated
  let mayKeep := mayBeInNewTask start || mayKeepResumeFlag r notified start.in64BitMode
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let shadow := fun stack => mayMarkExternal e (enterShadow old size stack)
  let slot := fun (k : Nat) => do
  let slot := fun i =>
  let start ← startRegs
  lift (Physical.locate la (n / 8) ⟨.write, ← framePrivilege ignoresAc r.cpl, r.addressWidth⟩)
  match e with
  modifyRegs fun s => { s with rip := gate.target }
  onFault (pushTo inOrder slot frame (checkTarget target)) fun e =>
  onFault m fun fault => do raise (fault.withExternal (e.setsExt && (← anyBool)))
  pure (Bits.ofFlags 64
  pure g
  r.cr4.uintr && (notified || (long && r.uintr.pending && r.uintr.uif && r.inUserMode))
  raiseIf (!g.present) (.segmentNotPresent code)
  raiseIf (!handles || (e.isSoftware && Bits.ult g.dpl r.cpl)) (.generalProtection code)
  rflags : Bits 64
  rip : Bits 64
  rsp : Bits 64
  selector : Selector
  setSystemFlags fun f =>
  setTracker .waiting
  ss : Selector
  stack : Bits 3
  storeFrame (← shows .framePushedInOrder)
  stuckIf (r.efer.lma && r.shadowActive && r.inUserMode)
  target : Bits 64
  { r with rip := f.rip, cs.selector := f.cs }
  { selector := g.gateSelector, target := g.gateTarget r upper
  | .exception (.alignmentCheck _) => do
  | .exception (.alignmentCheck external) => pure (some (Bits.ofBool 64 external))
  | .exception (.controlProtection cause) => pure (some cause.toBits)
  | .exception (.debug .memory) => do
  | .exception (.debug .registerAccess) => do usualResumeFlag (!(← shows .gdFaultClearsRf))
  | .exception (.debug .taskSwitch) => do
  | .exception (.debug _) => usualResumeFlag true
  | .exception (.generalProtection c) => pure (some c.toBits)
  | .exception (.generalProtection code) => faultResumeFlag true code.external
  | .exception (.invalidTss _) => faultResumeFlag true false
  | .exception (.invalidTss c) | .exception (.segmentNotPresent c) | .exception (.stackFault c)
  | .exception (.pageFault _ acc cause) => do return some (← pageFaultCode acc cause)
  | .exception (.pageFault address acc _) => do
  | .exception (.segmentNotPresent _) | .exception (.stackFault _)
  | .exception .divideError | .exception (.debug _) | .exception .boundRange
  | .exception .doubleFault => do
  | .exception .doubleFault => faultResumeFlag true true
  | .exception .doubleFault => pure (some 0#64)
  | .exception .invalidOpcode | .exception .deviceNotAvailable | .exception (.xfd _)
  | .exception .x87Error | .exception .simdError | .exception .virtualization
  | .exception _ => faultResumeFlag false false
  | .injected x => pure (x.errorCode.map (Bits.zext 64))
  | .software _ _ | .external _ | .nmi _ => pure none
  | .stackFault _ => raise (.stackFault code)
  | _ => do return (← regs).systemFlags.rf
  | _ => pure frame
  | e => raise (e.withExternal code.external)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What every mode of delivery shares: the table entry that names a handler, and the frame saved
/-- `push` the frame and save it on the shadow stack. In long mode the pushes change no register,
/-- `r` with the saved return address, which differs only after a double fault. -/
/-- A fault that may come from receiving a user interrupt, which leaves RF as it is. `notified`
/-- A switch of tasks may have raised the fault in the new task. -/
/-- An interrupt or trap gate: the IDT entry of a handler. -/
/-- Check the first 8 bytes of an IDT entry. -/
/-- Faults save RF as 1. A double fault, a #GP, a page fault in a system table, or one that a switch
/-- For one push of a transfer to level `cpl` through a gate. CR4.SMAP bars the kernel from user
/-- Lowest address first. -/
/-- Push the frame of a transfer through a gate. A full stack reports `code`. After the old stack
/-- SDM 3A 5.7, APM 2 8.4.2. -/
/-- The level at which a handler runs when it is entered from level `cpl`. -/
/-- The stack slot `i` places below the stack pointer, for a push through a gate. -/
/-- Under `doubleFaultFrameFree` a double fault saves any return address. -/
/-- What delivery saves and IRET restores. -/
@[expose] public section
and the lookup of a `dedicated` shadow stack may come anywhere among them. A user-mode handler's
come `copied` parameters. -/
def admitGate (e : Interrupt) (code : ErrorCode) (g : Descriptor) : Sem Descriptor := do
def errorCode : Interrupt → Sem (Option (Bits 64))
def faultResumeFlag (mayClear notified : Bool) : Sem Bool := do
def Gate.ofEntry (r : Regs) (g upper : Descriptor) : Gate :=
def mayBeInNewTask (r : Regs) : Bool := !r.efer.lma && r.cr0.ts && r.delivering.isSome
def mayKeepResumeFlag (r : Regs) (notified long : Bool) : Bool :=
def mayMarkExternal {α : Type} (e : Interrupt) (m : Sem α) : Sem α :=
def pageFaultCode (acc : Access) (cause : PageFaultCause) : Sem (Bits 64) := do
def reportsFetch (acc : Access) : Sem Bool := do
def ReturnFrame.interrupted (f : ReturnFrame) (r : Regs) : Regs :=
def ReturnFrame.words (f : ReturnFrame) : List (Bits 64) :=
def savedFrame (e : Interrupt) (cs : Selector) : Sem ReturnFrame := do
def savedResumeFlag : Interrupt → Sem Bool
def saveFrames (e : Interrupt) (old : Regs) (size : Size) (dedicated : Sem (Option (Bits 64)))
def Segment.handlerLevel (cs : Segment) (cpl : Bits 2) : Bits 2 :=
def Sem.frameFault {α : Type} (code : ErrorCode) : Exception → Sem α
def Sem.framePrivilege (ignoresAc : Bool) (cpl : Bits 2) : Sem Privilege := do
def Sem.frameSlot (ignoresAc : Bool) (n i : Nat) : Sem Loc := do
def Sem.pushGateFrame {n : Nat} (code : ErrorCode) (copied : Nat)
def startHandler (gate : Gate) : Sem Unit := do
def usualResumeFlag (kept : Bool) : Sem Bool := do
def writeWords (privilege : Sem Privilege) (refused : Sem Unit) (top : Bits 64)
end Delivery
end X86
for it. -/
It usually does, unless `ignoresAc`. -/
module
namespace Delivery
namespace X86
of tasks may cause, may save 0. One in a new task, or from receiving a user interrupt, may keep RF.
open Sem
pages unless the AC flag is set, and neither manual says whether the flag covers these pushes.
public import X86.Delivery.EventKind
public import X86.Sem.SegmentLoad
public import X86.Sem.ShadowFrame
says that the access to the descriptor could have raised it, `long` that 64-bit code was running. -/
shadow stack is not modelled in long mode. -/
structure Gate where
structure ReturnFrame where
The manuals differ on traps. SDM 3B 20.3.1.1, APM 2 3.1.6. -/

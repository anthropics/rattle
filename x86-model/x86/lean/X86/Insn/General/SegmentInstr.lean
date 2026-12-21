-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.SegmentLoad
public import X86.Sem.Fault
public import X86.Syntax.General
public import X86.Insn.ReadWrite

/-! Loading data and stack segment registers, and inspecting descriptors without loading them.
SDM 3A 6.6 and 6.10, APM 2 4.10 and 6.4. -/

@[expose] public section
namespace X86.Insn
open Sem

def LoadableSeg.load (dst : LoadableSeg) (s : Selector) : Sem Unit := do
  let protectedLoad := if dst.seg == .ss then loadStack s else loadData dst.seg s
  setSegment dst.seg (← if (← regs).in8086Mode then realSegment dst.seg s else protectedLoad)
  let r ← regs
  when (dst.seg == .ss && r.cs.codeSize == .code32) (setStack (r.gpr.get .rsp))

/-- Of consecutive delays only the first is sure. SDM 3A 7.8.3. -/
def delayInterrupts : Sem Unit := do
  let delay := modifyRegs fun r => { r with interruptShadow := .movSs }
  match (← startRegs).interruptShadow with
  | .none => delay
  | .sti => whenShown .movSsShadowAfterSti delay
  | .movSs => whenShown .movSsShadowAfterMovSs delay

def LoadableSeg.loadAlone (dst : LoadableSeg) (s : Selector) : Sem Unit := do
  dst.load s
  when (dst.seg == .ss) delayInterrupts

/-- Start the instruction again, with interrupts no longer delayed. -/
def endDelay : Sem Unit := do
  let start ← startRegs
  modifyRegs fun _ => { start with interruptShadow := .none }

/-- On AMD a second load of SS may end the delay, or lose a held trap while stepping. -/
def LoadableSeg.moveFrom (dst : LoadableSeg) (src : Sem Selector) : Sem Unit := do
  let delayed := dst.seg == .ss && (← startRegs).interruptShadow != .none
  let doubtful := delayed && (← quirk .stackLoadEndsDelay)
  let ends ← anyBoolIf doubtful
  if ends then endDelay else do
    let r ← regs
    when (doubtful && r.systemFlags.tf && r.trapDue && !r.in8086Mode)
      (unlessShown .heldTrapFree (modifyRegs fun s => { s with breakpointDue := .no }))
    dst.loadAlone (← src)

def RegMem16.write (v : Bits 64) : RegMem16 → Sem Unit
  | .reg size r => writeGpr size.size r (Bits.zext size.bits v)
  | .mem a => writeMem .b16 a (Bits.zext 16 v)

def RegMem16.writeSelector (dst : RegMem16) (s : Selector) : Sem Unit :=
  dst.write (Bits.zext 64 s.toBits)

def BaseSeg.seg : BaseSeg → Seg
  | .fs => .fs
  | .gs => .gs

def BaseSeg.segment (x : BaseSeg) : Sem Segment := do
  let r ← regs
  udIf (!r.cr4.fsgsbase)
  pure (r.segment x.seg)

structure FarAddress where
  selector : Selector
  offset : Bits 64

def readFarAddress (size : Size) (a : Address) : Sem FarAddress := do
  let width := if size == .b64 && (← quirk .farOffsetAtMost32) then Size.b32 else size
  let (offset, selector) ←
    loadInTurn .laterFaultFirst (readMem width a) (readMem .b16 (a.plus width.bytes))
  pure ⟨.ofBits selector, Bits.zext 64 offset⟩

def FarPointer.follow {size : Size} (transfer : Selector → Sem (Bits 64) → Sem Unit) :
    FarPointer size → Sem Unit
  | .mem a => do
    let pointer ← readFarAddress size a
    transfer pointer.selector do return (← loadLate pointer (readFarAddress size a)).offset
  | .imm selector offset => do
    let before := (← regs).cet
    transfer (.ofBits selector) (pure (Bits.zext 64 offset))
    let r ← regs
    whenShownIf .directFarUntracked r.tracking
      (setTracker { r with cet := before }.cetControl.tracker)

/-- The whole slot may be used even where a selector usually takes 16 bits of it. -/
def selectorWidth (slot : Size) : Sem Size := do
  if ← quirk .selectorSlotNarrow then do
    let user := (← regs).inUserMode && !(← regs).inV86Mode
    let whole ← shows (if user then .selectorFillsSlot else .kernelSelectorFillsSlot)
    pure (if whole then slot else .b16)
  else pure slot

def stackSelector (size : Size) (offset : Nat) : Sem Selector := do
  pure (.ofBits (Bits.zext 16 (← stackWord (← selectorWidth size) offset)))

def popSelector (size : Size) : Sem Selector := do
  let s ← stackSelector size 0
  moveStack (Bits.ofNat 64 size.bytes)
  pure s

def pushSelector (size : Size) (s : Selector) : Sem Unit := do
  let width ← if size == .b32 then selectorWidth size else pure size

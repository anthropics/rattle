





























        maybe (void (findDescriptor s 0))
        setFlag .zf ((← visibleDescriptor s).any fun d => !d.isSystem && (d.segment s).writable)
        setFlag .zf (← anyBool)
      (setTracker { r with cet := before }.cetControl.tracker)
      (unlessShown .heldTrapFree (modifyRegs fun s => { s with breakpointDue := .no }))
      (void (linearPart a 0 2 .write))
      else do
      if free then do
      let free ← shows (.free .realVerw)
      let ok ← accepted s d
      let s := Selector.ofBits (← readMem .b16 a)
      setFlag .zf ok
      when free (maybe udIn8086Mode)
      when ok (report d)
      writeGpr size.size dst (Bits.zext size.bits (← accessRights d))
      writeGpr size.size dst (Bits.zext size.bits d.limit)
    (accepted : Selector → Descriptor → Sem Bool) (report : Descriptor → Sem Unit) : Sem Unit := do
    dst.loadAlone (← src)
    else verifySegment (.mem a) Segment.writable
    FarPointer size → Sem Unit
    gpIf (!Segmentation.canonical (← regs) base)
    if (← regs).in8086Mode && (← quirk .verwWithoutProtection) then do
    if d.isSystem then visibleAt cpl s d.dpl else (d.segment s).usableAt cpl)
    let base := Bits.zext 64 (← readGpr size.size src)
    let before := (← regs).cet
    let level := (Selector.ofBits (← readGpr .b16 src)).rpl
    let old ← dst.segment
    let pointer ← read
    let pointer ← readFarAddress size a
    let r ← regs
    let r ← regs
    let raised := Bits.ult s.rpl level
    let read := withRegs (← regs) (readFarAddress size.size src)
    let s := Selector.ofBits (← dst.read)
    let user := (← regs).inUserMode && !(← regs).inV86Mode
    let whole ← shows (if user then .selectorFillsSlot else .kernelSelectorFillsSlot)
    loadInTurn .laterFaultFirst (readMem width a) (readMem .b16 (a.plus width.bytes))
    match ← visibleDescriptor s with
    mayRefuseSegment dst
    pure (if whole then slot else .b16)
    pure (← findDescriptor s 1).isSome
    queryDescriptor selector true hasLimit fun d =>
    queryDescriptor selector true hasRights fun d => do
    seg.load pointer.selector
    setFlag .zf raised
    setSegment dst.seg { old with base := base }
    transfer (.ofBits selector) (pure (Bits.zext 64 offset))
    transfer pointer.selector do return (← loadLate pointer (readFarAddress size a)).offset
    udIn8086Mode
    when (doubtful && r.systemFlags.tf && r.trapDue && !r.in8086Mode)
    when raised (dst.write { s with rpl := level }.toBits)
    whenShownIf .arplNeedsWritable (!((← regs).segment a.seg).writable)
    whenShownIf .directFarUntracked r.tracking
    writeGpr size.size dst (Bits.zext size.bits (← loadLate pointer read).offset)
    writeGpr size.size dst (Bits.zext size.bits (← src.segment).base)
    | none => setFlag .zf false
    | some d => do
  dst.load s
  dst.write (Bits.zext 64 s.toBits)
  else if !gate then hasLimit s d
  else if r.efer.lma then wellFormedPair s else pure true
  else if ← showsIf .larLslSecondEntryInLimit (d.isTable r && r.efer.lma) then do
  else pure (d.isTable r || !d.isSystem)
  else pure rights
  else pure slot
  if d.isTable r && r.in64BitMode then wellFormedPair s
  if ends then endDelay else do
  if ← quirk .selectorSlotNarrow then do
  if ← shows .larFreesLimit then do pure (rights.splice 16 (← anyBits 4))
  if ← showsIf .larSkipsSecondEntry (r.efer.lma && (gate || d.isTable r)) then pure true
  let (offset, selector) ←
  let cpl := (← regs).cpl
  let delay := modifyRegs fun r => { r with interruptShadow := .movSs }
  let delayed := dst.seg == .ss && (← startRegs).interruptShadow != .none
  let doubtful := delayed && (← quirk .stackLoadEndsDelay)
  let ends ← anyBoolIf doubtful
  let gate := d.hasType r Descriptor.callGate || d.isTaskGate r
  let protectedLoad := if dst.seg == .ss then loadStack s else loadData dst.seg s
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let rights := d.bits.slice 32 32 &&& 0xFFFF00#32
  let s := Selector.ofBits (← src.read)
  let s ← stackSelector size 0
  let start ← startRegs
  let width := if size == .b64 && (← quirk .farOffsetAtMost32) then Size.b32 else size
  let width ← if size == .b32 then selectorWidth size else pure size
  match (← startRegs).interruptShadow with
  modifyRegs fun _ => { start with interruptShadow := .none }
  moveStack (-Bits.ofNat 64 (size.bytes - width.bytes))
  moveStack (Bits.ofNat 64 size.bytes)
  offset : Bits 64
  pure ((← findDescriptor s 0).filter fun d =>
  pure ((← findDescriptor s 1).any fun upper => upper.type == 0#5)
  pure (.ofBits (Bits.zext 16 (← stackWord (← selectorWidth size) offset)))
  pure (r.segment x.seg)
  pure s
  pure ⟨.ofBits selector, Bits.zext 64 offset⟩
  pushValue (Bits.zext width.bits s.toBits)
  queryDescriptor src false (fun s d => pure (!d.isSystem && allows (d.segment s))) fun _ => pure ()
  readingAhead (if paired && (← regs).efer.lma then [void (findDescriptor s 1)] else []) do
  selector : Selector
  setSegment dst.seg (← if (← regs).in8086Mode then realSegment dst.seg s else protectedLoad)
  udIf (!r.cr4.fsgsbase)
  udIn8086Mode
  when (dst.seg == .ss && r.cs.codeSize == .code32) (setStack (r.gpr.get .rsp))
  when (dst.seg == .ss) delayInterrupts
  | .arpl dst src => do
  | .fs => .fs
  | .gs => .gs
  | .imm selector offset => do
  | .lar size dst selector =>
  | .loadFar size seg dst src => do  -- LDS LES LFS LGS LSS
  | .lsl size dst selector =>
  | .mem a => do
  | .mem a => do
  | .mem a => do
  | .mem a => writeMem .b16 a (Bits.zext 16 v)
  | .movFromSeg dst src => do dst.writeSelector ((← regs).segment src).selector
  | .movSs => whenShown .movSsShadowAfterMovSs delay
  | .movToSeg dst src => dst.moveFrom do return .ofBits (← src.read)
  | .none => delay
  | .popSeg size dst => dst.moveFrom (popSelector size.size)
  | .pushSeg size src => do pushSelector size.size ((← regs).segment src).selector
  | .readBase size dst src => do  -- RDFSBASE RDGSBASE
  | .reg _ => pure ()
  | .reg r => verifySegment (.reg r) Segment.writable
  | .reg size r => writeGpr size.size r (Bits.zext size.bits v)
  | .sti => whenShown .movSsShadowAfterSti delay
  | .verr selector => verifySegment selector Segment.readable
  | .verw selector => execVerw selector
  | .writeBase size dst src => do  -- WRFSBASE WRGSBASE
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Loading data and stack segment registers, and inspecting descriptors without loading them.
/-- Of consecutive delays only the first is sure. SDM 3A 7.8.3. -/
/-- On AMD a second load of SS may end the delay, or lose a held trap while stepping. -/
/-- On AMD the memory form may run in an 8086 mode, against APM 3 VERW. -/
/-- Only 64-bit code checks the type of a table's second entry. APM 3 LSL. -/
/-- Set ZF to whether the descriptor is visible and `accepted`; if so, `report` on it. If
/-- Start the instruction again, with interrupts no longer delayed. -/
/-- Tables and gates take two entries, and the second must have type zero. -/
/-- The descriptor, if this privilege level may see it. -/
/-- The whole slot may be used even where a selector usually takes 16 bits of it. -/
@[expose] public section
`paired`, it may have a second entry. -/
def accessRights (d : Descriptor) : Sem (Bits 32) := do
def BaseSeg.seg : BaseSeg → Seg
def BaseSeg.segment (x : BaseSeg) : Sem Segment := do
def delayInterrupts : Sem Unit := do
def endDelay : Sem Unit := do
def execVerw : RegMem .b16 → Sem Unit
def FarPointer.follow {size : Size} (transfer : Selector → Sem (Bits 64) → Sem Unit) :
def hasLimit (s : Selector) (d : Descriptor) : Sem Bool := do
def hasRights (s : Selector) (d : Descriptor) : Sem Bool := do
def LoadableSeg.load (dst : LoadableSeg) (s : Selector) : Sem Unit := do
def LoadableSeg.loadAlone (dst : LoadableSeg) (s : Selector) : Sem Unit := do
def LoadableSeg.moveFrom (dst : LoadableSeg) (src : Sem Selector) : Sem Unit := do
def mayRefuseSegment : RegMem .b16 → Sem Unit
def popSelector (size : Size) : Sem Selector := do
def pushSelector (size : Size) (s : Selector) : Sem Unit := do
def queryDescriptor (src : RegMem .b16) (paired : Bool)
def readFarAddress (size : Size) (a : Address) : Sem FarAddress := do
def RegMem16.write (v : Bits 64) : RegMem16 → Sem Unit
def RegMem16.writeSelector (dst : RegMem16) (s : Selector) : Sem Unit :=
def SegmentInstr.run : SegmentInstr → Sem Unit
def selectorWidth (slot : Size) : Sem Size := do
def stackSelector (size : Size) (offset : Nat) : Sem Selector := do
def verifySegment (src : RegMem .b16) (allows : Segment → Bool) : Sem Unit :=
def visibleDescriptor (s : Selector) : Sem (Option Descriptor) := do
def wellFormedPair (s : Selector) : Sem Bool := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.ReadWrite
public import X86.Sem.Fault
public import X86.Sem.SegmentLoad
public import X86.Syntax.General
SDM 3A 6.6 and 6.10, APM 2 4.10 and 6.4. -/
structure FarAddress where

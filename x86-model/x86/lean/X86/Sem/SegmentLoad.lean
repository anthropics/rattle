




























      checkSplitLock
      pure none
      whenShown .refusedProbeFaults (raise e)
      whenShownIf .markLocksBus (← detectsBusLocks) (noteBusLock (whole.headD 0) 8)
    (absent : ErrorCode → Exception) (d : Descriptor) : Sem Segment := do
    (absent : ErrorCode → Exception) : Sem Segment := do
    (outside : Exception) : Sem Loc := do
    (spared : Bits 64 → Bool) : Sem (Bits 64) := do
    else markType s external 0 true d.bits fun x => spares && refused ⟨x⟩
    else whenShown .upperRspDropped clearUpperRsp
    if from32 || (← quirk .narrowEntryClearsRsp) then unlessShown .upperRspFree clear
    if split then lockingBus loc else loc
    if ← anyBool then markByte else markDescriptor whole mark
    let base ← nullBase .nullSelectorKeepsBase ((← regs).segment seg).base 0#64
    let loc := table.locate (start + offset) size .write outside
    let old ← markDescriptor typeByte fun (b : Byte) => (mark (known.splice 40 b)).slice 40 8
    let typeByte ← place 5 1
    let unnamed ← usually .errorCodeFree (← namesNothing (Segmentation.canonical r start) outside)
    let whole ← place 0 8
    match e.protectionIndex with
    pure (known.splice 40 old)
    pure (x.segment s)
    pure { Segment.null r.cpl with selector := s }
    pure { Segment.null s.rpl with base := base }
    raise (if unnamed then outside.withoutIndex else outside)
    raiseIf (!x.present) (absent code)
    raiseIf (x.isSystem || !valid (x.segment s)) (.generalProtection code)
    Sem (Bits n) := do
    when (crossesLine (whole.headD 0) 8) do
    when split (maybe checkSplitLock)
    when split reportBusLock
    | none => raise e
    | some .none => do
    | some _ => pure none
  admitSegment s external valid absent (← readDescriptor s 0 external)
  else do
  else loadSegment s false (fun d => d.readable && d.usableAt cpl) .segmentNotPresent
  else loadSegment s false (fun d => d.writable && d.dpl == r.cpl && s.rpl == r.cpl) .stackFault
  else pure first
  if !(← checked) then markByte
  if loose then do pure (if ← shows d then old else 0#64) else pure usual
  if s.isNull && nullAllowed && (s.rpl == r.cpl || (← quirk .nullStackIgnoresRpl)) then
  if s.isNull then do
  if spares || (← showsIf .systemChecksReorder (marked != d.bits)) then checked ⟨marked⟩
  implicitRmw loc f
  jump rip
  let base ← nullBase .droppedSegmentKeepsBase s.base s.base
  let checked := fun (x : Descriptor) => do
  let checked := if bit == 0 then shows .descriptorCheckedWhole else showsBare .taskCheckedWhole
  let clear := if old.virt.inGuest then maybe clearUpperRsp else clearUpperRsp
  let code : ErrorCode := ⟨.segment s, external⟩
  let cpl := (← regs).cpl
  let first ← checked d
  let from32 := old.cs.codeSize == .code32 && stackBits old == 32
  let index := s.index.toNat + k
  let loose := (← quirk .nullSelectorBaseLoose) && !(← cpu).has .nullSelectorClearsBase
  let mark := fun (d : Bits 64) => if spared d then d else d.setBit (40 + bit) v
  let markByte : Sem (Bits 64) := do
  let marked ← if d.accessed then pure d.bits
  let missing := Exception.generalProtection ⟨.segment s, external⟩
  let nullAllowed := r.in64BitMode && !r.inUserMode
  let old ← regs
  let old ← regs
  let outside := Exception.generalProtection ⟨.segment s, external⟩
  let place := fun offset size =>
  let r ← regs
  let r ← regs
  let r ← regs
  let r ← regs
  let refused : Sem Unit := do
  let refused := fun (x : Descriptor) => x.isSystem || !valid (x.segment s) || !x.present
  let s := (← regs).segment seg
  let spares ← showsIf .systemChecksReorder (!d.accessed)
  let split := crossesLine (table.base.toNat + start) 8
  let start := 8 * s.index.toNat
  let start := width.wrap (t.base + Bits.ofNat 64 offset)
  let table := s.table (← regs)
  let width := r.systemWidth
  let wraps ← showsIf .tableIndexWraps (index == 8192)
  load n (← t.locate offset (n / 8) .read outside)
  locateLinear r start size ⟨kind, .implicit, width⟩ refused
  modifyRegs fun r => { r with cs := { cs with selector.rpl := cpl }, cpl := cpl }
  modifyRegs fun r => { r with gs.base := r.kernelGsBase, kernelGsBase := r.gs.base }
  noteFarTransfer
  noteFarTransfer
  onFault (do return some (← readDescriptor s k false)) fun e =>
  pure ((← markType s false 1 busy 0#64 fun _ => false).bit 41)
  pure { (← regs).segment seg with selector := s, base := Bits.zext 64 (s.toBits ++ 0#4) }
  raiseIf (t.limit.toNat + 1 <ᵇ offset + size) outside
  raiseIf s.isNull missing
  return ⟨← (s.table r).read 64 (if wraps then 0 else 8 * index) missing⟩
  selectCode cs cpl
  setSegment .cs (← realSegment .cs cs)
  setSegment seg { s with selector := .null ring0, kind := .unusable, base := base }
  unlessShown .markKeepsBuffer (fence .drain)
  when (!old.in64BitMode && (← regs).in64BitMode && old.gpr.get .rsp >>> 32 != 0#64) do
  when (!old.in64BitMode && (← regs).in64BitMode) (usuallyKeepUpperHalves .upperHalvesLost)
  whenShownIf (baseCheck width) (!Segmentation.canonicalBase r t.base) refused
  whenShownIf .nullLdtrRefused (s.isLocal && r.ldtr.selector.isNull) (raise missing)
  whenShownIf .upperRspDropped (!r.in64BitMode && r.gpr.get .rsp >>> 32 != 0#64) clearUpperRsp
  widenFrom old
  | .invalidTss _ => quirk .taskSlotUnnamed
  | _ => do return startsCanonical && (← quirk .straddlingEntryUnnamed)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The ways a segment register changes. A load reads the 8-byte descriptor that its selector names,
/-- `none` in place of a protection fault. One that names nothing may be raised. -/
/-- A selector in a wider slot, with any bits above it. -/
/-- Accept a segment that is `valid`; `absent` is raised if it is not present. A descriptor that
/-- An exit from narrower code may clear the upper half of RSP. -/
/-- Bytes of a system table; `outside` is raised if they pass its limit. A refused address
/-- Entering 64-bit code from narrower code leaves the upper halves of RAX to RDI undefined,
/-- For the current level and mode. Only privileged 64-bit code may have a null stack segment. -/
/-- In the 8086 modes a selector is an address divided by 16. The limit and type stay.
/-- Load CS, which selects the mode. Entering 64-bit code may clear the upper half of RSP.
/-- Make a segment null as a side effect of a transfer. It usually keeps its base. -/
/-- Mark one bit of the type unless the descriptor is `spared`, and return `known` with the bytes
/-- Returns whether the task was busy. -/
/-- The 8 bytes `k` entries after the one `s` names. After INIT the local table has a null
/-- The base after a null selector is loaded over `old`: `usual`, or on AMD without
/-- Whether the fault for a table entry at a refused address usually names nothing. -/
@[expose] public section
`nullSelectorClearsBase`, `old` or 0 as `d` decides. APM 2 4.5.1 and 4.5.3. -/
changed before its mark may be used, and checked, as it was at the mark, and left unmarked if it
checks it, marks it accessed and keeps its fields. SDM 3A 3.4.5 and 6.6, APM 2 4.7 and 4.8. -/
def admitSegment (s : Selector) (external : Bool) (valid : Segment → Bool)
def dropSegment (seg : Seg) : Sem Unit := do
def findDescriptor (s : Selector) (k : Nat) : Sem (Option Descriptor) :=
def jumpReal (cs : Selector) (rip : Bits 64) : Sem Unit := do
def loadData (seg : Seg) (s : Selector) : Sem Segment := do
def loadSegment (s : Selector) (external : Bool) (valid : Segment → Bool)
def loadStack (s : Selector) : Sem Segment := do
def markBusy (s : Selector) (busy : Bool) : Sem Bool := do
def markDescriptor {n : Nat} (loc : Loc) (f : Bits n → Bits n) : Sem (Bits n) := do
def markType (s : Selector) (external : Bool) (bit : Nat) (v : Bool) (known : Bits 64)
def mayDropUpperRsp : Sem Unit := do
def noteFarTransfer : Sem Unit := do when (← quirk .farTransferEndsMonitor) (setMonitored [])
def nullBase (d : Choice) (old usual : Bits 64) : Sem (Bits 64) := do
def padded (s : Selector) : Sem (Bits 64) := do return (← anyBits 48) ++ s.toBits
def readDescriptor (s : Selector) (k : Nat) (external : Bool) : Sem Descriptor := do
def realSegment (seg : Seg) (s : Selector) : Sem Segment := do
def selectCode (cs : Segment) (cpl : Bits 2) : Sem Unit := do
def Sem.namesNothing (startsCanonical : Bool) : Exception → Sem Bool
def setCode (cs : Segment) (cpl : Bits 2) : Sem Unit := do
def setSegment (seg : Seg) (s : Segment) : Sem Unit := modifyRegs fun r => r.setSegment seg s
def swapGs : Sem Unit :=
def SystemTable.locate (t : SystemTable) (offset size : Nat) (kind : AccessKind)
def SystemTable.read (t : SystemTable) (n offset : Nat) (outside : Exception) :
def widenFrom (old : Regs) : Sem Unit := do
end Sem
end X86
In a guest it need not, as an entry may have loaded that half. -/
is refused. -/
module
namespace Sem
namespace X86
open Sem
public import X86.Sem.Access
public import X86.Sem.Stack
public import X86.State.Descriptor
raises it too, or a protection fault that names nothing. -/
SDM 3B 23.1.1, APM 2 4.1. -/
selector but is not empty, and may be used. SDM 3A 12.1.1, APM 2 14.1.3. -/
that the write replaced. The whole descriptor may be written, as one lock. SDM 3A 11.1.2.1. -/
though processors keep them. SDM 1 3.4.1.1, APM 1 3.1.2.4. -/

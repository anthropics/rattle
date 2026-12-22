



























                 lastDs := 0#16 }
      (if ← usually doubt (← quirk .areaProbedUpwards) then upwards else downwards)
      Sem.forM modifyRegs (← Sem.mapM (·.1.reset) (← dropAny (fun _ => true) sources))
    (maybe do void (locateRun a (offset + (← anyUpTo (bytes - 1))) 1 .read)))
    (upwards downwards : List Nat) : Sem Unit := do
    checkAlignment start 4
    commitProgress
    else pure (if bytes == 10 then 8 else 0)
    if Bits.subsetOf tileDataOnly r.xfd then .withConfig .initial r.tiles.config else r.tiles
    let byte ← anyBits 6
    let e ← anyOf first rest
    let first := { w with bytes := ← anyUpTo (w.bytes - 1) }
    let hidden := a.seg == .cs && !(← regs).cs.readable && !(← regs).in64BitMode
    let keep ← if optional x then anyBool else pure true
    let kept ← dropAny optional rest
    let line ← anyBits 6
    let locs ← Sem.mapM (AreaWrite.locate a) writes
    let notifying := start.uintr.uinv != 0#8
    let start ← linearPart a 0 1 (if hidden then .execute else .read)
    let start ← regs
    maybe (void (linearPart a 0 4 .read))
    maybe (void (locateRun a (w.offset + first.bytes) 1 .write))
    modifyRegs fun r => { r with pkru := start.pkru }
    pure ((← loadPart a (c.offset + p.1) p.2) <<< (8 * p.1)))
    pure (if keep then x :: kept else kept)
    raise e
    raise e
    raise e
    Sem Unit := do
    Sem Unit := do
    Sem.forM (fun k => void (locatePart a k (if k == 0 then 4 else width) kind))
    Sem.forM modifyRegs (← dropAny (fun _ => true) updates)
    touchPage a kind (p * pageBytes - before) (min size ((p + 1) * pageBytes - before) - 1)))
    valueWrites c.offset (← anyOf c.used [c.bytes]) ((c.get r).splice (8 * c.used) (← anyBits 48))
    void (locateRun a (max first (last - Bits.toNat (line ++ byte))) 1 kind)
    void (parAllUnder order ((writes.zip locs).map fun x => x.1.perform x.2))
    void (parAllUnder order (writes.map fun w => w.run a))
    when (!notifying) stopNotifications
    when (first.bytes != 0) do w.perform (← first.locate a))
    when (tiles || (← shows .faultResetsFields)) do
    when notifying (setUintr fun _ => start.uintr)
    whenShownIf .areaAlignmentChecked (checksAlignment (← regs)) alignmentFault
    { r.x87 with lastOpcode := 0#11, lastIp := 0#64, lastData := 0#64, lastCs := 0#16
    ⟨offset + p.1, p.2, fun loc => storeAs .bytewise .plain loc (v >>> (8 * p.1))⟩)
  (offset bytes : Nat)
  c.parse (values.foldl (· ||| ·) 0#512)
  else do
  else unlessShown .areaChecksFree ends
  else valueWrites c.offset c.bytes (c.get r)
  else void (par (touchRun (a.plus (size - wrapped)) kind wrapped) (touchRun a kind size))
  fields.map fun c => (c, c.load a)
  if (← overhang a size) == 0 then whenShown .areaEndsChecked ends
  if paddingFree && c.used <ᵇ c.bytes then do
  if wrapped == 0 then touchRun a kind size
  if ← shows .partialStoreOnFault then do
  if ← shows doubt then touchArea a kind size else do
  let before := (← linearStart a).toNat % pageBytes
  let blank :=
  let bytes := if c.offset == mxcsrStart && c.bytes == 8 then 4 else c.bytes
  let cut ← showsIf .dataPointerCut (r.x87.lastData &&& high32 != 0#64)
  let ends := Sem.forM (fun part => void (locatePart a part.1 part.2 kind)) usual
  let hidden := (← quirk .x87PointersNeedException) && !r.x87.pending
  let joined ← showsIf .areaFieldsJoined (past != 0 && past ≤ᵇ min 32 (offset % 64))
  let k ← if ← shows .tearUnpromised then anyUpTo (bytes - 1)
  let paddingFree ← shows .savePaddingFree
  let pages := List.range ((before + size - 1) / pageBytes + 1)
  let past ← overhang a (offset + 1)
  let r ← regs
  let results := (← par probe (parAll (sources.map fun s => attempt s.2))).2
  let shown := if cut then { r.x87 with lastData := r.x87.lastData &&& ~~~high32 } else r.x87
  let tiles :=
  let updates := results.filterMap Sum.getRight?
  let values ← parAll ((← valueParts bytes).map fun p => do
  let wrapped ← overhang a size
  loadAs .bytewise 512 (← beforeFault (locateField a offset bytes .read)
  locateField a w.offset w.bytes .write
  locateWrapping (!joined) a offset bytes kind
  match results.filterMap Sum.getLeft? with
  match ← attempt (locateRun a first 1 kind) with
  match ← attempt (requireAligned a alignment) with
  perform : Loc → Sem Unit
  persist fun r => { r with uintr.uinv := 0#8 }
  pure ((← valueParts bytes).map fun p =>
  pure (if k == 0 then [(0, bytes)] else [(0, k), (k, bytes - k)])
  pure (← Sem.mapM (XsaveField.writes r paddingFree) fields).flatten
  pure { r with x87 := if hidden then blank else shown, tiles := tiles }
  pure ⟨← cpu, (← regs).mode, pointers, format⟩
  void (parAll (pages.map fun p => maybe do
  w.perform (← beforeFault (w.locate a) do
  when (!(← regs).in64BitMode) (maybe (void (linearPart a 0 size kind)))
  whenShown (if alignment == 16 then .legacyAreaStartChecked else .areaStartChecked) do
  whenShown .areaChecksFree (touchArea a kind size)
  | .inl e => do
  | .inl e => do
  | .inr _ => pure ()
  | .inr _ => when (alignment == 64) (checkAlignedWrap a)
  | [] => pure []
  | [] => Sem.forM modifyRegs updates
  | first :: rest => do
  | x :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Access to a save area. Its fields may be accessed in any order, and a fault may leave the work
/-- A fault may leave the first bytes written, or report a later one. -/
/-- A fault may report a later byte. -/
/-- A field just past the end of the address range does not wrap if it is accessed together with
/-- A value of `bytes` is one access or two, each given by its first byte and its length. Without
/-- A write to part of an area. -/
/-- After a fault each field may hold its old or new value, or with `tiles` or `faultResetsFields`
/-- Any of the first `size` bytes may be checked, whether or not it is used. None must be. -/
/-- Bytes past the end of the address range may also be checked where they wrap to. -/
/-- Check the bytes from `first` to `last`, all in one page. A fault may report any of them. -/
/-- Either each write is checked just before it is made, or all are checked first. -/
/-- The `usual` parts may be checked first, in order. -/
/-- The bytes at the vendor's list of offsets are checked in turn, four at the start and `width`
/-- The check of the start may pass code that cannot be read. -/
/-- The list without some of the elements that are `optional`. -/
/-- The mask stored after MXCSR is not read. -/
/-- The registers as they are saved. Disabled tile data appears initial. On AMD, so do the
@[expose] public section
`tearUnpromised` only a 10-byte value is two. -/
a source was accepted. `probe` runs beside the loads, and its fault changes nothing. -/
def areaView (pointers : Size32Up) (format : XsaveFormat) : Sem XsaveView := do
def AreaWrite.locate (a : Address) (w : AreaWrite) : Sem Loc :=
def AreaWrite.run (a : Address) (w : AreaWrite) : Sem Unit := do
def dropAny (optional : α → Bool) : List α → Sem (List α)
def fieldWrites (r : Regs) (fields : List XsaveField) : Sem (List AreaWrite) := do
def loadedFrom (a : Address) (fields : List XsaveField) : List (XsaveField × Sem RegUpdate) :=
def loadPart (a : Address) (offset bytes : Nat) : Sem (Bits 512) := do
def locateField (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc := do
def probeArea (doubt : Choice) (a : Address) (kind : AccessKind) (size width : Nat)
def requireAreaAligned (a : Address) (alignment : Nat) : Sem Unit := do
def restoreFields (tiles : Bool) (probe : Sem Unit) (sources : List (XsaveField × Sem RegUpdate)) :
def savedRegs : Sem Regs := do
def stopNotifications : Sem Unit :=
def touchArea (a : Address) (kind : AccessKind) (size : Nat) : Sem Unit := do
def touchPage (a : Address) (kind : AccessKind) (first last : Nat) : Sem Unit := do
def touchRun (a : Address) (kind : AccessKind) (size : Nat) : Sem Unit := do
def touchSmallArea (a : Address) (kind : AccessKind) (size : Nat) (usual : List (Nat × Nat)) :
def valueParts (bytes : Nat) : Sem (List (Nat × Nat)) := do
def valueWrites (offset bytes : Nat) (v : Bits 512) : Sem (List AreaWrite) := do
def writeArea (order : Choice) (a : Address) (writes : List AreaWrite) : Sem Unit := do
def XsaveField.load (a : Address) (c : XsaveField) : Sem RegUpdate := do
def XsaveField.reset (c : XsaveField) : Sem RegUpdate := do c.parse (c.get (← regs).xsaveInitial)
def XsaveField.writes (r : Regs) (paddingFree : Bool) (c : XsaveField) : Sem (List AreaWrite) :=
elsewhere. Under `doubt` any of the first `size` may be checked. -/
end X86.Insn
half done. SDM 1 13.13. -/
its initial one, but PKRU is kept. Notifications stay off; if on, their component changes only where
module
namespace X86.Insn
open Sem
pointers and opcode of the last x87 instruction, unless an exception is pending. -/
public import X86.Insn.ReadWrite
public import X86.Insn.Xsave.Fields
public import X86.Sem.Progress
structure AreaWrite where
the one before. No access crosses a multiple of 64 bytes. -/
variable {α : Type}

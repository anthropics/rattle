-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Xsave.Fields
public import X86.Insn.ReadWrite
public import X86.Sem.Progress

/-! Access to a save area. Its fields may be accessed in any order, and a fault may leave the work
half done. SDM 1 13.13. -/

@[expose] public section
namespace X86.Insn
open Sem
variable {α : Type}

/-- The list without some of the elements that are `optional`. -/
def dropAny (optional : α → Bool) : List α → Sem (List α)
  | [] => pure []
  | x :: rest => do
    let kept ← dropAny optional rest
    let keep ← if optional x then anyBool else pure true
    pure (if keep then x :: kept else kept)

/-- The check of the start may pass code that cannot be read. -/
def requireAreaAligned (a : Address) (alignment : Nat) : Sem Unit := do
  whenShown (if alignment == 16 then .legacyAreaStartChecked else .areaStartChecked) do
    let hidden := a.seg == .cs && !(← regs).cs.readable && !(← regs).in64BitMode
    let start ← linearPart a 0 1 (if hidden then .execute else .read)
    maybe (void (linearPart a 0 4 .read))
    checkAlignment start 4
  match ← attempt (requireAligned a alignment) with
  | .inr _ => when (alignment == 64) (checkAlignedWrap a)
  | .inl e => do
    whenShownIf .areaAlignmentChecked (checksAlignment (← regs)) alignmentFault
    raise e

/-- Check the bytes from `first` to `last`, all in one page. A fault may report any of them. -/
def touchPage (a : Address) (kind : AccessKind) (first last : Nat) : Sem Unit := do
  match ← attempt (locateRun a first 1 kind) with
  | .inr _ => pure ()
  | .inl e => do
    let line ← anyBits 6
    let byte ← anyBits 6
    void (locateRun a (max first (last - Bits.toNat (line ++ byte))) 1 kind)
    raise e

/-- Any of the first `size` bytes may be checked, whether or not it is used. None must be. -/
def touchRun (a : Address) (kind : AccessKind) (size : Nat) : Sem Unit := do
  when (!(← regs).in64BitMode) (maybe (void (linearPart a 0 size kind)))
  let before := (← linearStart a).toNat % pageBytes
  let pages := List.range ((before + size - 1) / pageBytes + 1)
  void (parAll (pages.map fun p => maybe do
    touchPage a kind (p * pageBytes - before) (min size ((p + 1) * pageBytes - before) - 1)))

/-- Bytes past the end of the address range may also be checked where they wrap to. -/
def touchArea (a : Address) (kind : AccessKind) (size : Nat) : Sem Unit := do
  let wrapped ← overhang a size
  if wrapped == 0 then touchRun a kind size
  else void (par (touchRun (a.plus (size - wrapped)) kind wrapped) (touchRun a kind size))

/-- The `usual` parts may be checked first, in order. -/
def touchSmallArea (a : Address) (kind : AccessKind) (size : Nat) (usual : List (Nat × Nat)) :
    Sem Unit := do
  let ends := Sem.forM (fun part => void (locatePart a part.1 part.2 kind)) usual
  if (← overhang a size) == 0 then whenShown .areaEndsChecked ends
  else unlessShown .areaChecksFree ends
  whenShown .areaChecksFree (touchArea a kind size)

/-- The bytes at the vendor's list of offsets are checked in turn, four at the start and `width`
elsewhere. Under `doubt` any of the first `size` may be checked. -/
def probeArea (doubt : Choice) (a : Address) (kind : AccessKind) (size width : Nat)
    (upwards downwards : List Nat) : Sem Unit := do
  if ← shows doubt then touchArea a kind size else do
    Sem.forM (fun k => void (locatePart a k (if k == 0 then 4 else width) kind))
      (if ← usually doubt (← quirk .areaProbedUpwards) then upwards else downwards)

/-- A field just past the end of the address range does not wrap if it is accessed together with
the one before. No access crosses a multiple of 64 bytes. -/
def locateField (a : Address) (offset bytes : Nat) (kind : AccessKind) : Sem Loc := do
  let past ← overhang a (offset + 1)
  let joined ← showsIf .areaFieldsJoined (past != 0 && past ≤ᵇ min 32 (offset % 64))
  locateWrapping (!joined) a offset bytes kind

/-- A fault may report a later byte. -/
def loadPart (a : Address) (offset bytes : Nat) : Sem (Bits 512) := do
  loadAs .bytewise 512 (← beforeFault (locateField a offset bytes .read)
    (maybe do void (locateRun a (offset + (← anyUpTo (bytes - 1))) 1 .read)))

/-- A value of `bytes` is one access or two, each given by its first byte and its length. Without
`tearUnpromised` only a 10-byte value is two. -/
def valueParts (bytes : Nat) : Sem (List (Nat × Nat)) := do
  let k ← if ← shows .tearUnpromised then anyUpTo (bytes - 1)
    else pure (if bytes == 10 then 8 else 0)

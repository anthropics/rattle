-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.BusLock
public import X86.Sem.Segmentation

/-! How instructions reach memory. `locate` checks segments, alignment and paging, and returns
physical addresses; `load`, `store` and `lockedRmw` cannot fault. An instruction that makes its
checks first therefore faults before it writes anything. -/

@[expose] public section
namespace X86.Sem
variable {n : Nat}

def programAccess (kind : AccessKind) : Sem Access := do
  let r ← regs
  pure ⟨kind, if r.inUserMode then .user else .supervisor r.systemFlags.ac, r.addressWidth⟩

/-! ## Paging for a linear address that segmentation has accepted -/

abbrev translateLinear (la : Bits 64) (kind : AccessKind) : Sem PAddr := do
  lift (Physical.translate la (← programAccess kind))

abbrev locatePages (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Loc := do
  lift (Physical.locate la size (← programAccess kind))

abbrev loadLinear (atomicity : Atomicity) (la : Bits 64) (n : Nat) : Sem (Bits n) := do
  lift (Physical.loadLinear (← cpu) atomicity (← programAccess .read) la n)

abbrev storeLinear (atomicity : Atomicity) (kind : StoreKind) (la : Bits 64) (v : Bits n) :
    Sem Unit := do
  lift (Physical.storeLinear (← cpu) atomicity kind (← programAccess .write) la v)

/-! ## Segments and alignment -/

def checkLass (s : Seg) (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Unit := do
  let acc ← programAccess kind
  raiseIf (Segmentation.lassViolation (← regs) acc la size) (Segmentation.fault s)

def baseCheck : Size32Up → Choice
  | .b64 => .baseChecked64
  | .b32 => .baseChecked32

/-- FS and GS may also check their base and the offset on their own. -/
def linearAddress (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
    Sem (Bits 64) := do
  let r ← regs
  let la ← lift (Segmentation.linear r s offset size kind)
  let based := s == .fs || s == .gs
  let base := Segmentation.longModeBase r s
  let refused : Sem Unit := raise (Segmentation.fault s)
  whenShownIf .offsetCheckedBeforeBase (based && !Segmentation.canonicalRange r offset size) refused
  whenShownIf (baseCheck r.addressWidth) (based && !Segmentation.canonicalBase r base) refused
  whenShownIf .basedWrapFaults (based && Segmentation.wrapsUp base offset size && la.msb) refused
  when (kind != .execute) (checkLass s la size kind)
  pure la

/-- An access in state `r` that names no segment, such as to a system table; `refused` raises
the fault for a bad address. SDM 3A 4.4 does not say whether the address loses its tag, nor does
APM 2 5.10.2 for shadow stacks. -/
def locateLinear (r : Regs) (la : Bits 64) (size : Nat) (acc : Access) (refused : Sem Unit) :
    Sem Loc := do
  let doubtful := Segmentation.tagged r la && (acc.isShadow || !r.efer.uaie)
  let a ← if doubtful then anyOf la [Segmentation.untag r la] else pure la
  when (Segmentation.tagged r (Segmentation.lastByte la size)) (maybe refused)
  when (!Segmentation.canonicalRange r a size || Segmentation.lassViolation r acc a size) refused
  lift (Physical.locate a size acc)

def checksAlignment (r : Regs) : Bool := r.cr0.am && r.systemFlags.ac && r.inUserMode

/-- User code may ask for misaligned accesses to fault; for vectors the check is optional.
SDM 3A 7.15, vector 17. -/
def checkAlignment (la : Bits 64) (size : Nat) : Sem Unit := do
  let aligned16 := la.toNat % 16 == 0
  when (checksAlignment (← regs) && la.toNat % size != 0)
    (if size ≤ᵇ 8 then alignmentFault
     else whenShown (if aligned16 then .wideAlignmentChecked else .vectorAlignmentChecked)
       alignmentFault)

/-- As `linearAddress`, with the check of alignment. If only the end of the operand is out of range,
its start may fault first. SDM 3A 7.9. -/
def linearAligned (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
    Sem (Bits 64) := do
  match ← attempt (linearAddress s offset size kind) with
  | .inr la => do
    checkAlignment la size
    pure la
  | .inl e => do
    let start ← linearAddress s offset 1 kind

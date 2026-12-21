






































       alignmentFault)
     else whenShown (if aligned16 then .wideAlignmentChecked else .vectorAlignmentChecked)
    (if size ≤ᵇ 8 then alignmentFault
    (ms : List (DataMove n)) : Sem Unit := do
    checkAlignment la size
    checkAlignment start size
    let found ← par guard (parAll moves)
    let misaligned := checksAlignment r && r.in64BitMode && size ≤ᵇ 8 && start.toNat % size != 0
    let r ← regs
    let start ← linearAddress s offset 1 kind
    pure la
    raise e
    Sem (Bits 64) := do
    Sem (Bits 64) := do
    Sem Loc := do
    Sem Unit := do
    Sem Unit := do
    Sem Unit := do
    transfer .ordinary .plain (if ← shows .accessesReorder then .free else .inOrder) found.2
    void (translateLinear start kind)
    whenShown (if misaligned then .endBeforeAlignment else .endFaultsFirst) (raise e)
  ask (.changeTlb .dropFailedWalks)
  checkLass .cs la 1 .execute
  discardPrefetch
  else if ← shows .partialStoreOnFault then void (parAll (made ++ [guard])) else do
  fence .discardPrefetch
  fence .drain
  if inOrder then Sem.forM id (made ++ [guard])
  if ← shows .accessesReorder then do pure (.value (← load n loc)) else pure (.memory loc)
  let a ← if doubtful then anyOf la [Segmentation.untag r la] else pure la
  let acc ← programAccess kind
  let aligned16 := la.toNat % 16 == 0
  let base := Segmentation.longModeBase r s
  let based := s == .fs || s == .gs
  let doubtful := Segmentation.tagged r la && (acc.isShadow || !r.efer.uaie)
  let la ← lift (Segmentation.linear r s offset size kind)
  let la ← linearAddress .cs offset 1 .execute
  let made := moves.map fun m => do transfer .ordinary .plain .inOrder [← m]
  let r ← regs
  let r ← regs
  let refused : Sem Unit := raise (Segmentation.fault s)
  lift (Physical.load (← cpu) atomicity n loc)
  lift (Physical.loadLinear (← cpu) atomicity (← programAccess .read) la n)
  lift (Physical.locate a size acc)
  lift (Physical.locate la size (← programAccess kind))
  lift (Physical.rmw .implicit loc f)
  lift (Physical.rmw .lock loc f)
  lift (Physical.store (← cpu) atomicity kind loc v)
  lift (Physical.storeLinear (← cpu) atomicity kind (← programAccess .write) la v)
  lift (Physical.transfer (← cpu) atomicity kind order ms)
  lift (Physical.translate la (← programAccess kind))
  loadLinear atomicity (← linearAligned s offset (n / 8) .read) n
  locatePages (← linearAligned s offset size kind) size kind
  match ← ask (.fetch loc) with
  match ← attempt (linearAddress s offset size kind) with
  pure (if ← shows d then .bytewise else .ordinary)
  pure la
  pure ⟨kind, if r.inUserMode then .user else .supervisor r.systemFlags.ac, r.addressWidth⟩
  raiseIf (Segmentation.lassViolation (← regs) acc la size) (Segmentation.fault s)
  storeLinear atomicity kind (← linearAligned s offset (n / 8) .write) v
  translateLinear la .execute
  when (!(← startRegs).inUserMode) (ask (.writeApic fun a => { a with priorityMoved := false }))
  when (!Segmentation.canonicalRange r a size || Segmentation.lassViolation r acc a size) refused
  when (checksAlignment (← regs) && la.toNat % size != 0)
  when (kind != .execute) (checkLass s la size kind)
  when (Segmentation.tagged r (Segmentation.lastByte la size)) (maybe refused)
  when (← detectsBusLocks) (noteBusLock (loc.headD 0) loc.length)
  whenShownIf (baseCheck r.addressWidth) (based && !Segmentation.canonicalBase r base) refused
  whenShownIf .basedWrapFaults (based && Segmentation.wrapsUp base offset size && la.msb) refused
  whenShownIf .offsetCheckedBeforeBase (based && !Segmentation.canonicalRange r offset size) refused
  | .b32 => .baseChecked32
  | .b64 => .baseChecked64
  | .inl e => do
  | .inr la => do
  | none => stuck .staleCode
  | some bytes => pure bytes
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Loads and stores -/
/-! ## Paging for a linear address that segmentation has accepted -/
/-! ## Segments and alignment -/
/-! How instructions reach memory. `locate` checks segments, alignment and paging, and returns
/-- A load of no bytes, which later loads do not pass. -/
/-- A value to copy, which may be loaded before its slot is translated. -/
/-- An access in state `r` that names no segment, such as to a system table; `refused` raises
/-- An atomic update of a system structure, which need not wait for older stores. -/
/-- An ordinary access, or single bytes under `d`. -/
/-- As `linearAddress`, with the check of alignment. If only the end of the operand is out of range,
/-- Drain stores and drop fetched code. In a kernel, a write through CR8 has then arrived. -/
/-- FS and GS may also check their base and the offset on their own. -/
/-- Locate and store. A wide store may fault part of the way through. -/
/-- Make the moves and run `guard`, one after another if `inOrder`. Otherwise every check comes
/-- The atomic read-modify-write of an instruction with the LOCK prefix. Returns the old value. -/
/-- User code may ask for misaligned accesses to fault; for vectors the check is optional.
@[expose] public section
abbrev loadLinear (atomicity : Atomicity) (la : Bits 64) (n : Nat) : Sem (Bits n) := do
abbrev locatePages (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Loc := do
abbrev storeLinear (atomicity : Atomicity) (kind : StoreKind) (la : Bits 64) (v : Bits n) :
abbrev translateLinear (la : Bits 64) (kind : AccessKind) : Sem PAddr := do
APM 2 5.10.2 for shadow stacks. -/
checks first therefore faults before it writes anything. -/
def atomicUnless (d : Choice) : Sem Atomicity := do
def baseCheck : Size32Up → Choice
def checkAlignment (la : Bits 64) (size : Nat) : Sem Unit := do
def checkFetch (offset : Bits 64) : Sem Unit := do void (fetchCode [← locateCode offset])
def checkLass (s : Seg) (la : Bits 64) (size : Nat) (kind : AccessKind) : Sem Unit := do
def checksAlignment (r : Regs) : Bool := r.cr0.am && r.systemFlags.ac && r.inUserMode
def copyFrom (n : Nat) (loc : Loc) : Sem (MoveSource n) := do
def discardPrefetch : Sem Unit := do
def fence (f : Fence) : Sem Unit := ask (.fence f)
def fetchCode (loc : Loc) : Sem (List Byte) := do
def implicitRmw (loc : Loc) (f : Bits n → Bits n) : Sem (Bits n) :=
def linearAddress (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
def linearAligned (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) :
def load (n : Nat) (loc : Loc) : Sem (Bits n) := loadAs .ordinary n loc
def loadAs (atomicity : Atomicity) (n : Nat) (loc : Loc) : Sem (Bits n) := do
def loadAt (atomicity : Atomicity) (s : Seg) (offset : Bits 64) (n : Nat) : Sem (Bits n) := do
def locate (s : Seg) (offset : Bits 64) (size : Nat) (kind : AccessKind) : Sem Loc := do
def locateCode (offset : Bits 64) : Sem PAddr := do
def locateLinear (r : Regs) (la : Bits 64) (size : Nat) (acc : Access) (refused : Sem Unit) :
def lockedRmw (loc : Loc) (f : Bits n → Bits n) : Sem (Bits n) := do
def orderLoads : Sem Unit := void (load 8 [])
def programAccess (kind : AccessKind) : Sem Access := do
def serialize : Sem Unit := do
def store (loc : Loc) (v : Bits n) : Sem Unit := storeAs .ordinary .plain loc v
def storeAs (atomicity : Atomicity) (kind : StoreKind) (loc : Loc) (v : Bits n) : Sem Unit := do
def storeAt (atomicity : Atomicity) (kind : StoreKind) (s : Seg) (offset : Bits 64) (v : Bits n) :
def storeFrame (inOrder : Bool) (moves : List (Sem (DataMove n))) (guard : Sem Unit) :
def transfer (atomicity : Atomicity) (kind : StoreKind) (order : MoveOrder)
end X86.Sem
first, so that a fault stores nothing, except under `partialStoreOnFault`. -/
its start may fault first. SDM 3A 7.9. -/
module
namespace X86.Sem
physical addresses; `load`, `store` and `lockedRmw` cannot fault. An instruction that makes its
public import X86.Sem.BusLock
public import X86.Sem.Segmentation
SDM 3A 7.15, vector 17. -/
the fault for a bad address. SDM 3A 4.4 does not say whether the address loses its tag, nor does
variable {n : Nat}

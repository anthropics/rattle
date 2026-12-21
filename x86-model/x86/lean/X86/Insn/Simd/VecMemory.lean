

















































      (laneEnds lane lanes)
      (void (linearPart a (lanes.headD 0 * lane.bytes) lane.bytes kind))
      (void (succeeds (locateMem (a.plus (n / 16)) (n / 16) kind)))
      (← lift (Prog.shuffle .maskedFaultAnywhere lanes))
      (← lift (Prog.shuffle .storesReorder lanes))
      [0, n / 16 - 1, n / 8 - 1])
      alignmentFault
      else unlessShownIf .wrapFree beyond (void (linearPart a k 1 kind)))
      if ← usuallyIf .wrapFree (← laneWraps a) beyond then void (linearPart (a.plus k) 0 1 kind)
      let a ← opmaskBase a
      let beyond := (← overhang a (k + 1)) != 0
      let pieces := (i :: rest).map fun j => Piece.mk (j * lane.bytes) loc
      let shuffled ← lift (Physical.unordered (← cpu) .ordinary false .repeatedLoads pieces)
      let x ← load lane.bits loc
      lift (Physical.loadPieces n shuffled)
      pure (setLanes 0#n ((i :: rest).map fun j => (j, x)))
      storeActive s.lane a (← maskedAccess s n a .write) x
    (lanes : List Nat) : Sem Unit := do
    (lanes.reverse.take 1).map fun i => (i + 1) * lane.bytes - 1
    (Sem.forM (fun i => maybe (void (attempt (lanePiece .b8 a kind i))))
    (Sem.forM (fun k => void (lanePiece .b8 a .write k)) (laneEnds lane lanes))
    checkElementRange lane a masking
    checkLaneRange lane a kind lanes
    else do
    if ← halvesFound tried n a then Sem.forM (storeHalf s a x) [0, 1] else do
    if ← shows .repeatedLoads then do
    let (low, high) ← loadInTurn .partOrderFree (half 0) (half 1)
    let a ← opmaskBase a
    let aligned := (← linearStart a).toNat % (n / 8) == 0
    let bytes := lanes.flatMap fun i => List.range' (i * lane.bytes) lane.bytes
    let found ← succeeds (locateMem a (n / 8) kind)
    let loc ← locateMem a lane.bytes .read
    let low ← succeeds (locateMem a (n / 16) kind)
    let order := if kind == .write then Choice.storesReorder else .loadsReorder
    let tried ← triedUnder n a atomicity
    let values ← Sem.mapM (fun i => loadChecked n lane a [i])
    lift (Physical.unordered (← cpu) .lane (kind == .write) order pieces)
    List Nat → Sem (Bits n)
    loadLanes n s.lane a (← maskedAccess s n a .read)
    probeAnyByte lane a kind lanes
    probeEnds lane a lanes
    pure (Bits.zext n (high ++ low))
    pure (if aligned then .maskedTriedWhole else .unselectedLaneTranslated)
    pure (values.foldl (· ||| ·) 0#n)
    pure 0#n
    pure false
    pure found
    raise e
    Sem (List Piece) := do
    Sem Unit := do
    Sem Unit := do
    Sem.forM (fun i => storeChecked .plain lane a x [i])
    Sem.forM (fun k => do
    storeChecked .plain lane a x (lanes.filter (· <ᵇ 32))
    storeLanes lane a (lanes.filter (32 ≤ᵇ ·)) x
    touchMasked lane.bits a .read
    touchUnder (← triedUnder n a atomicity) n a .read
    touchUnder tried n a .write
    unlessShown .laterFaultFirst (void (lanePieces lane a .write lanes))
    unlessShown .partOrderFree (checkHalves n a)
    void (lanePiece .b8 a kind (← anyOf (bytes.headD 0) (bytes.drop 1)))
    void (lanePieces lane a .write lanes)
    void (parUnder .storesReorder (half 0) (half 1))
    when (low && (← rangeHits start (n / 16) kind) == 0#4)
    when found (watchRange watched start (n / 8) kind)
    whenShown (if start % lane.bytes == 0 then .maskedWholeAligned else .maskedAlignmentChecked)
    whenShown .firstLaneBeforeAlignment
  (lanes.take 1).map (· * lane.bytes) ++
  activeAmong (List.range (n / s.lane.bits)) s.masking
  checkLaneRange lane a .read lanes
  checkLaneRange lane a .write lanes
  checkMaskedAlignment n s.lane a kind lanes
  else do
  else do if ← inHalves n .write then succeeds (checkHalves n a) else pure false
  else if ← shows .partialStoreOnFault then do
  else loadChecked n lane a lanes
  else readWide atomicity n a
  else storeChecked .plain lane a x lanes
  else storeLanes lane a lanes x
  else writeWide atomicity kind a x
  if !(← showsIf tried (n / 16 ≤ᵇ (← overhang a (n / 8)))) then pure false
  if (← overhang a 64) == 0 then pure a else do if ← apart then pure a else unwrapped a
  if singly then Sem.forM (fun i => storeChecked .plain lane a x [i]) lanes
  if ← inHalves n .read then do
  if ← inHalves n .write then do
  if ← inHalves n kind then do
  if ← showsIf .accessesReorder (1 <ᵇ lanes.length) then do
  if ← showsIf .partialStoreOnFault (n == 512 && lane == .b8) then do
  let am := (← regs).cr0.am
  let checked := n ≤ᵇ 64 || (← quirk .maskedOperandAlignment)
  let count := n / 2 / s.lane.bits
  let half := fun i => readWide atomicity (n / 2) (a.half n i)
  let half := fun i => writeWide atomicity kind (a.half n i) (x.lane (n / 2) i)
  let half ← unwrapped (a.half n i)
  let lanes ← activeAmong (List.range' (count * i) count) s.masking
  let lanes ← activeWithin s n
  let singly ← if (← overhang a (n / 8)) == 0 then pure false else anyBool
  let start := (← linearStart a).toNat
  let start ← linearStart a
  let x ← m
  lift (Physical.loadPieces n (← lanePieces lane a .read lanes))
  lift (Physical.storePieces kind x (← lanePieces lane a .write lanes))
  locatePages (← linearAddress seg offset lane.bytes kind) lane.bytes kind
  match s.masking with
  match s.masking with
  match ← attempt (Sem.mapM (lanePiece lane a kind) lanes) with
  modifyRegs fun r => { r with cr0.am := am }
  modifyRegs fun r => { r with cr0.am := false }
  modifyRegs fun r => { r with mask := r.mask.set k x }
  probeEnds lane a lanes
  pure ((a.addressSize == .b32 && !(← regs).in64BitMode) || (← quirk .lanesWrap))
  pure lanes
  pure x
  pure ⟨a.seg, .regs none none, ← effectiveAddress a, .b64⟩
  pure ⟨i * lane.bytes, ← locateWrapping (← laneWraps a) a (i * lane.bytes) lane.bytes kind⟩
  Sem.forM (fun i => void (locateMem (a.half n i) (n / 16) .write)) [0, 1]
  showsIf (if n == 512 && kind == .write then .wideStoreHalvesApart else .upperHalfApart) (256 ≤ᵇ n)
  storeLanes s.lane half (lanes.map (· - count * i)) (x.lane (n / 2) i)
  touchEnds n a kind
  touchUnder .maskedTriedWhole n a kind
  when (checked && checksAlignment (← regs) && start % (n / 8) != 0 && !lanes.isEmpty) do
  when (n == 512 && mustAlign atomicity) (checkAlignedWrap a)
  whenShown .maskedFaultAnywhere do
  whenShown .maskedRangeFirst do
  whenShown .maskedStoreProbesEnds
  whenShown .unselectedLaneTranslated
  whenShown tried (void (tryWhole (shows .maskedMadeWhole) n a kind))
  whenShownIf .accessesReorder (1 <ᵇ lanes.length) (probeAnyByte lane a kind lanes)
  | .alignedMove => do
  | .alignedMove | .nonTemporal => true
  | .inl e => do
  | .inr pieces => do
  | .merge k | .zero k => do return lanes.filter (← readMask k.reg).bit
  | .none => loadUnmasked atomicity n a
  | .none => pure ()
  | .none => pure lanes
  | .none => storeUnmasked atomicity .plain a x
  | [] => do
  | _ => checkLaneRange lane a .read [0]
  | _ => do
  | _ => do
  | _ => false
  | _ => pure .maskedTriedWhole
  | i :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Masked vectors -/
/-! ## Single lanes -/
/-! ## Whole vectors -/
/-! Masks, and vectors in memory. An inactive lane is not loaded or stored and does not fault, but
/-- A 512-bit store of bytes may check its upper half again after it has stored the lower. -/
/-- A fault may report any byte that faults, before or after lower lanes are translated. -/
/-- A masked operand of `n` bits is also tried whole under `tried`. -/
/-- A misaligned masked operand of `n` bits may fault if some lane is accessed. -/
/-- Check one byte, anywhere in the given lanes. -/
/-- Check the first and last byte of the lanes against the segment. One past the end of the address
/-- Either end of a masked operand, or of its lower half, may be translated, without a fault. -/
/-- Half `i` of an operand of `n` bits. -/
/-- One element of memory copied to the given lanes. -/
/-- Past the end of the address range, lanes may be checked and stored one at a time. -/
/-- Single lanes are exempt from alignment checking. -/
/-- The active lanes of a masked memory operand of `n` bits. -/
/-- The active lanes of an operand of `n` bits, which may be narrower than the vector. -/
/-- The choice under which a masked operand is tried whole. -/
/-- The given lanes of memory, and zero elsewhere. Each may be translated just before its load. -/
/-- The operand as its lanes see it. Only lanes that are `apart` may wrap, within 64 bytes. -/
/-- The same operand, with no part that wraps. -/
/-- The two end bytes of the given lanes. -/
/-- Try the access without its mask, and drop any fault. A hit in the lower half ends the try.
/-- Whether a lane past the end of the address range usually wraps. -/
/-- Whether an operand of `n` bits is two accesses, each with its own address and checks. -/
/-- Whether the upper half of a store wraps and both halves can be written. -/
@[expose] public section
abbrev activeWithin (s : Shape) (n : Nat) : Sem (List Nat) :=
abbrev Address.half (a : Address) (n i : Nat) : Address := a.plus (n / 16 * i)
abbrev checkHalves (n : Nat) (a : Address) : Sem Unit :=
def activeAmong (lanes : List Nat) : Masking → Sem (List Nat)
def activeLanes (s : Shape) : Sem (List Nat) := activeAmong s.lanes s.masking
def checkElementRange (lane : Size) (a : Address) : Masking → Sem Unit
def checkLaneRange (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) : Sem Unit :=
def checkMaskedAlignment (n : Nat) (lane : Size) (a : Address) (kind : AccessKind)
def halvesFound (tried : Choice) (n : Nat) (a : Address) : Sem Bool := do
def inHalves (n : Nat) (kind : AccessKind) : Sem Bool :=
def laneBase (apart : Sem Bool) (a : Address) : Sem Address := do
def laneEnds (lane : Size) (lanes : List Nat) : List Nat :=
def lanePiece (lane : Size) (a : Address) (kind : AccessKind) (i : Nat) : Sem Piece := do
def lanePieces (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) :
def laneWraps (a : Address) : Sem Bool := do
def loadBroadcast (n : Nat) (lane : Size) (a : Address) (masking : Masking) :
def loadChecked (n : Nat) (lane : Size) (a : Address) (lanes : List Nat) : Sem (Bits n) := do
def loadLanes (n : Nat) (lane : Size) (a : Address) (lanes : List Nat) : Sem (Bits n) := do
def loadUnmasked (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) := do
def loadVec (s : Shape) (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) :=
def locateLane (lane : Size) (seg : Seg) (offset : Bits 64) (kind : AccessKind) : Sem Loc := do
def maskedAccess (s : Shape) (n : Nat) (a : Address) (kind : AccessKind) : Sem (List Nat) := do
def mustAlign : Atomicity → Bool
def opmaskBase (a : Address) : Sem Address := laneBase (quirk .opmaskLanesApart) a
def probeAnyByte (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) : Sem Unit :=
def probeEnds (lane : Size) (a : Address) (lanes : List Nat) : Sem Unit := do
def readMask (k : KReg) : Sem (Bits 64) := do return (← regs).mask.get k
def storeActive (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
def storeChecked (kind : StoreKind) (lane : Size) (a : Address) (x : Bits n) (lanes : List Nat) :
def storeHalf (s : Shape) (a : Address) (x : Bits n) (i : Nat) : Sem Unit := do
def storeLanes (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
def storeUnmasked (atomicity : Atomicity) (kind : StoreKind) (a : Address) (x : Bits n) :
def storeVec (s : Shape) (atomicity : Atomicity) (a : Address) (x : Bits n) : Sem Unit :=
def succeeds {α : Type} (m : Sem α) : Sem Bool := do return (← attempt m).isRight
def touchEnds (n : Nat) (a : Address) (kind : AccessKind) : Sem Unit :=
def touchMasked (n : Nat) (a : Address) (kind : AccessKind) : Sem Unit :=
def touchUnder (tried : Choice) (n : Nat) (a : Address) (kind : AccessKind) : Sem Unit := do
def triedUnder (n : Nat) (a : Address) : Atomicity → Sem Choice
def tryWhole (watched : Sem Bool) (n : Nat) (a : Address) (kind : AccessKind) : Sem Bool := do
def unwrapped (a : Address) : Sem Address := do
def withoutAlignmentCheck {α : Type} (m : Sem α) : Sem α := do
def writeMask (k : KReg) (x : Bits 64) : Sem Unit :=
end X86.Insn
module
namespace X86.Insn
open Sem
processors differ in what they check and translate around the active ones. -/
public import X86.Arith.Lanes
public import X86.Insn.ReadWrite
public import X86.Sem.Breakpoint
public import X86.Syntax.VecShape
range may be left until it is accessed. -/
Returns whether the operand was found in one piece. -/
variable {n : Nat}

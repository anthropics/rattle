-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Arith.Shuffle

/-! Moves of the lanes a mask selects. A gather loads, and a scatter stores, one lane at each of
several addresses; a fault keeps the lanes already done. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {α : Type}

/-- The lanes still to do: the sign bits of a vector register, or a mask register. -/
inductive LaneMask
  | signBits (v : VReg)
  | opmask (k : KReg)

def LaneMask.select (lane : Size) (lanes : List Nat) : LaneMask → Sem (List Nat)
  | .signBits v => do return lanes.filter (laneSign lane.bits (← readVec 512 v))
  | .opmask k => do return lanes.filter (← readMask k).bit

/-- Select exactly the given lanes. -/
def LaneMask.assign (lane : Size) (lanes : List Nat) : LaneMask → Sem Unit
  | .signBits v => setVec v (setLanes 0#512 (lanes.map fun i => (i, Bits.allOnes lane.bits)))
  | .opmask k => writeMask k (Bits.ofFlags 64 (lanes.map fun i => (i, true)))

/-- Deselect the given lanes and change nothing else. -/
def LaneMask.clear (lane : Size) (lanes : List Nat) : LaneMask → Sem Unit
  | .signBits v => do
    setVec v (setLanes (← readVec 512 v) (lanes.map fun i => (i, 0#lane.bits)))
  | .opmask k => do
    writeMask k ((← readMask k) &&& ~~~Bits.ofFlags 64 (lanes.map fun i => (i, true)))

/-- An unselected lane, or its first byte, may still be translated, and may fault. -/
def probeLane (lane : Size) (a : Address) (kind : AccessKind) (i : Nat) : Sem Unit := do
  whenShown .unselectedLaneTranslated do
    let firstByte := lanePiece .b8 a kind (i * lane.bytes)
    match ← attempt (if ← anyBool then firstByte else lanePiece lane a kind i) with
    | .inl e => do raiseIf (← shows .maskedLaneFault) e
    | .inr _ => pure ()

/-- A VEX masked move may be tried whole, without alignment checking. An operand that is found
does not wrap, and all of it may match breakpoints. -/
def trySignMasked (shape : Shape) (a : Address) (kind : AccessKind) : Sem Address := do
  let loads := kind == .read
  let apart := laneBase (usually .maskedMadeWhole true) a
  if !(← shows (if loads then .maskedTriedWhole else .maskedMadeWhole)) then apart else do
    let watched :=
      if loads then quirk .maskedLoadWatchedWhole else shows .maskedMadeWhole
    if ← withoutAlignmentCheck (tryWhole watched shape.bits a kind) then unwrapped a else apart

/-- The selected lanes of a VEX masked move. -/
def maskedLanes (shape : Shape) (mask : VReg) (a : Address) (kind : AccessKind) :
    Sem (List Nat) := do
  let lanes ← LaneMask.select shape.lane shape.lanes (.signBits mask)
  Sem.forM (probeLane shape.lane a kind) (shape.lanes.filter fun i => !lanes.contains i)
  pure lanes

/-- A store masked by sign bits. It may write lane 0 and then all lanes, at once or after fetching
the instruction again. RF prevents a second restart. -/
def storeSignMasked (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
  let tried ← showsIf .maskedStoreRestarts (n == 128 && lanes.contains 0)
  let early ← if tried then succeeds (lanePieces lane a .write lanes) else pure false
  when early (storeChecked .plain lane a x [0])
  if ← anyBoolIf (early && !(← startRegs).systemFlags.rf) then do
    setResumeFlag
    restart
  else storeLanes lane a lanes x

/-- A store of some lanes that checks the others too: always (`id`) or `whenShown`. -/
def storeCheckingAll (howOften : Sem Unit → Sem Unit) (kind : StoreKind) (lane : Size) (a : Address)
    (lanes : List Nat) (x : Bits n) : Sem Unit := do
  let all := List.range (n / lane.bits)
  let part := fun (group : List Nat) => do
    howOften (void (lanePieces lane a .write group))
    storeChecked kind lane a x (group.filter lanes.contains)
  howOften (void (linearAligned a.seg (← effectiveAddress a) (n / 8) .write))
  if ← shows .partialStoreOnFault then do
    unlessShown .laterFaultFirst (howOften (void (lanePieces lane a .write all)))
    Sem.forM (fun i => part [i]) (← lift (Prog.shuffle .accessesReorder all))
  else part all

/-- Unselected bytes may fault. SDM 2 and APM 4 MASKMOVDQU, APM 5 MASKMOVQ. -/
def streamSelectedBytes (seg : Seg) (addressSize : Size16Up) (x mask : Bits n) : Sem Unit := do
  let a := Address.inReg seg .rdi addressSize
  let selected := (List.range (n / 8)).filter (laneSign 8 mask)
  whenShownIf .maskmovAlignmentChecked
    (checksAlignment (← regs) && (← linearStart a).toNat % (n / 8) != 0)
    alignmentFault
  whenShownIf .maskmovUpperFirst (n == 128) (void (locateMem (a.plus 8) 8 .write))
  whenShown .maskmovHalvesChecked
    (Sem.forM (fun i => void (locateMem (a.plus (8 * i)) 8 .write)) (List.range (n / 64)))
  let watched := quirk .maskmovWatchedWhole
  Sem.forM (fun i => do watchRange watched (← linearStart (a.plus (8 * i))) 8 .write)
    (List.range (n / 64))
  if ← quirkIf .maskmovInHalves ((← overhang a (n / 8)) != 0) then do
    void (parAll ((List.range (n / 64)).map fun i => do
      let half ← unwrapped (a.plus (8 * i))
      storeCheckingAll (whenShown .maskmovChecksAll) .nonTemporal .b8 half
        ((List.range 8).filter fun j => selected.contains (8 * i + j)) (x.lane 64 i)))
  else storeCheckingAll (whenShown .maskmovChecksAll) .nonTemporal .b8 a selected x

def elementCount (shape : Shape) (indexSize : Size) : Nat :=
  shape.bits / max shape.lane.bits indexSize.bits

def elementOffset (indexSize : Size) (a : Vsib) (i : Nat) : Sem (Bits 64) := do
  let index := Bits.sext 64 ((← readVec 512 a.index).lane indexSize.bits i) <<< a.scale.shift
  effectiveAddress ⟨a.seg, .regs a.base none, a.disp + index, a.addressSize⟩

/-- Try `f` on every lane, in any order under `d`. -/
def attemptAll (d : Choice) (f : Nat → Sem α) (lanes : List Nat) :
    Sem (List (Nat × Sum Exception α)) := do
  let trees ← Sem.mapM (fun i => detach (f i)) lanes
  pure (lanes.zip (← lift (Prog.parAll d (trees.map Prog.attempt))))

def firstFault : List (Nat × Sum Exception α) → Option Exception
  | [] => none
  | (_, .inl e) :: _ => some e
  | (_, .inr _) :: rest => firstFault rest

def untilFault (f : Nat → Sem α) : List Nat → Sem (List (Nat × Sum Exception α))
  | [] => pure []
  | i :: rest => do
    match ← attempt (f i) with
    | .inl e => pure [(i, .inl e)]
    | .inr x => do pure ((i, .inr x) :: (← untilFault f rest))

/-- Lanes above a fault may be tried. -/
def attemptLanes (d : Choice) (f : Nat → Sem α) (lanes : List Nat) :
    Sem (List (Nat × Sum Exception α)) := do
  if !(← shows .laterLanesTried) then untilFault f lanes else do
    let k := lanes.length - (← anyUpTo lanes.length)
    let low ← attemptAll d f (lanes.take k)
    if (firstFault low).isSome then pure low else do pure (low ++ (← attemptAll d f (lanes.drop k)))

/-- The lanes that `find` locates before its first fault may be loaded in any order. -/
def attemptLoads (find : Nat → Sem Loc) (f : Nat → Sem α) (lanes : List Nat) :








































        ((List.range 8).filter fun j => selected.contains (8 * i + j)) (x.lane 64 i)))
      if loads then quirk .maskedLoadWatchedWhole else shows .maskedMadeWhole
      let half ← unwrapped (a.plus (8 * i))
      let s ← locateScattered shape.lane indexSize dst i
      pure s) lanes
      storeCheckingAll (whenShown .maskmovChecksAll) .nonTemporal .b8 half
      when late (storeScattered x [s])
    !overlap (covered a) (rest.flatMap covered) && apart lane rest
    (checksAlignment (← regs) && (← linearStart a).toNat % (n / 8) != 0)
    (fun i => do
    (lanes : List Nat) (x : Bits n) : Sem Unit := do
    (List.range (n / 64))
    (mask : LaneMask) : Sem Unit := do
    (Sem.forM (fun i => void (locateMem (a.plus (8 * i)) 8 .write)) (List.range (n / 64)))
    alignmentFault
    commitProgress
    howOften (void (lanePieces lane a .write group))
    if (firstFault low).isSome then pure low else do pure (low ++ (← attemptAll d f (lanes.drop k)))
    if overlap later.offsets earlier.offsets then overlappingPass else disjointPass) stores)
    if ← withoutAlignmentCheck (tryWhole watched shape.bits a kind) then unwrapped a else apart
    let covered := fun (b : Bits 64) => List.range' b.toNat lane.bytes
    let covered := s.offsets.all (later.flatMap (·.offsets)).contains
    let firstByte := lanePiece .b8 a kind (i * lane.bytes)
    let k := lanes.length - (← anyUpTo lanes.length)
    let keep ← if faulted then shows .laterFaultFirst else pure true
    let later ← skipOverwritten rest
    let low ← attemptAll d f (lanes.take k)
    let others ← completed faulted rest
    let pending := (lanes.filter fun i => !finished.contains i).headD 0
    let skip ← showsIf .accessesReorder covered
    let watched :=
    List (Nat × Bits 64) → List Nat
    mask.clear shape.lane finished
    match done.contains i && waiting.all fun b => apart lane [a, b] with
    match ← attempt (f i) with
    match ← attempt (if ← anyBool then firstByte else lanePiece lane a kind i) with
    Option Exception → Sem Unit
    pure (elementCount shape indexSize * shape.lane.bits)
    pure (if keep then (i, a) :: others else others)
    pure (if skip then later else s :: later)
    raiseIf (finished.isEmpty || !(← shows .gatherDefersFault)) e
    restart
    Sem (List (Nat × Sum Exception α)) := do
    Sem (List (Nat × Sum Exception α)) := do
    Sem (List (Nat × Sum Exception α)) := do
    Sem (List Nat) := do
    Sem (List Nat) := do
    Sem Nat := do
    Sem Unit := do
    Sem.forM (fun i => part [i]) (← lift (Prog.shuffle .accessesReorder all))
    setResumeFlag
    setVec v (setLanes (← readVec 512 v) (lanes.map fun i => (i, 0#lane.bits)))
    storeChecked kind lane a x (group.filter lanes.contains)
    suspendInstruction
    unlessShown .laterFaultFirst (howOften (void (lanePieces lane a .write all)))
    void (parAll ((List.range (n / 64)).map fun i => do
    whenShown .gatherClearsLowerMask (mask.clear shape.lane (List.range pending))
    whenShown .gatherTidiesUsedMask (mask.tidy shape.lane lanes)
    whenShown mask.tidied (mask.tidy shape.lane shape.lanes)
    writeMask k ((← readMask k) &&& ~~~Bits.ofFlags 64 (lanes.map fun i => (i, true)))
    | .inl e => do raiseIf (← shows .maskedLaneFault) e
    | .inl e => pure [(i, .inl e)]
    | .inr _ => pure ()
    | .inr x => do pure ((i, .inr x) :: (← untilFault f rest))
    | false => settled lane done (a :: waiting) rest
    | true => i :: settled lane done waiting rest
  effectiveAddress ⟨a.seg, .regs a.base none, a.disp + index, a.addressSize⟩
  else do pure (if ← shows cuts then shape.bits else 512)
  else do pure (low ++ (← attemptLanes .loadsReorder f (lanes.drop k)))
  else part all
  else storeCheckingAll (whenShown .maskmovChecksAll) .nonTemporal .b8 a selected x
  else storeLanes lane a lanes x
  finishLanes shape (.opmask mask) lanes counted (firstFault results)
  finishLanes shape mask lanes (finished.map (·.1)) (firstFault results)
  howOften (void (linearAligned a.seg (← effectiveAddress a) (n / 8) .write))
  if !(← shows (if loads then .maskedTriedWhole else .maskedMadeWhole)) then apart else do
  if !(← shows .laterLanesTried) then untilFault f lanes else do
  if !faulted || (← showsIf .gatherClearsUnused faulted) then
  if (firstFault low).isSome then pure low
  if ← anyBoolIf (early && !(← startRegs).systemFlags.rf) then do
  if ← quirkIf .maskmovInHalves ((← overhang a (n / 8)) != 0) then do
  if ← shows .partialStoreOnFault then do
  let a := Address.inReg seg .rdi addressSize
  let all := List.range (n / lane.bits)
  let anyKept := keptBits shape indexSize (firstFault results).isSome
  let apart := laneBase (usually .maskedMadeWhole true) a
  let atomicity ← atomicUnless .gatherElementTears
  let atomicity ← atomicUnless .gatherElementTears
  let counted ← countedLanes shape.lane (finished.map (·.1)) (lanes.zip offsets)
  let cuts := mask.cutsResult (!finished.isEmpty)
  let disjointPass ← shows .storesReorder
  let early ← if tried then succeeds (lanePieces lane a .write lanes) else pure false
  let find := fun i => do locateLane shape.lane src.seg (← elementOffset indexSize src i) .read
  let finished ← completed false results
  let finished ← if late then pure stored else completed false results
  let found ← if ← shows .loadsReorder then untilFault find lanes else pure []
  let index := Bits.sext 64 ((← readVec 512 a.index).lane indexSize.bits i) <<< a.scale.shift
  let k := (found.takeWhile (·.2.isRight)).length
  let kept := settled lane done [] lanes
  let lanes ← (LaneMask.opmask mask).select shape.lane (List.range (elementCount shape indexSize))
  let lanes ← LaneMask.select shape.lane shape.lanes (.signBits mask)
  let lanes ← mask.select shape.lane (List.range (elementCount shape indexSize))
  let late ← shows .partialStoreOnFault
  let loads := kind == .read
  let loc ← locateLane lane a.seg offset .write
  let low ← attemptAll .loadsReorder f (lanes.take k)
  let offset ← elementOffset indexSize a i
  let offsets ← Sem.mapM (elementOffset indexSize dst) lanes
  let ordered ← lift (Prog.reorder (fun later earlier =>
  let overlappingPass ← shows .scatterOverlapReorders
  let part := fun (group : List Nat) => do
  let results ← attemptLanes (if late then stores else .accessesReorder)
  let results ← attemptLoads find (fun i => do loadAs atomicity shape.lane.bits (← find i)) lanes
  let selected := (List.range (n / 8)).filter (laneSign 8 mask)
  let stored := results.filterMap fun r => r.2.getRight?.map fun s => (r.1, s)
  let stores := (← Sem.mapM (Scattered.split atomicity) (← skipOverwritten lanes)).flatten
  let stores := if apart shape.lane offsets then .storesReorder else .scatterOverlapReorders
  let trees ← Sem.mapM (fun i => detach (f i)) lanes
  let tried ← showsIf .maskedStoreRestarts (n == 128 && lanes.contains 0)
  let watched := quirk .maskmovWatchedWhole
  let x ← readVec 512 src
  lift (Physical.storePieces .plain x (ordered.map (·.piece)))
  mask.assign lane (← mask.select lane lanes)
  mask.keepLow (← anyKept .gatherCutsMask)
  offsets : List Nat
  piece : Piece
  pure ((← lift (Physical.split (← cpu) atomicity true s.piece)).map fun p => { s with piece := p })
  pure (if ← showsIf .scatterOverlapReorders (kept != done) then done else kept)
  pure (lanes.zip (← lift (Prog.parAll d (trees.map Prog.attempt))))
  pure lanes
  pure ⟨List.range' offset.toNat lane.bytes, i * lane.bytes, loc⟩
  Sem.forM (fun i => do watchRange watched (← linearStart (a.plus (8 * i))) 8 .write)
  Sem.forM (probeLane shape.lane a kind) (shape.lanes.filter fun i => !lanes.contains i)
  shape.bits / max shape.lane.bits indexSize.bits
  when (!late) (storeScattered x (finished.map (·.2)))
  when early (storeChecked .plain lane a x [0])
  whenShown .maskmovHalvesChecked
  whenShown .unselectedLaneTranslated do
  whenShownIf .maskmovAlignmentChecked
  whenShownIf .maskmovUpperFirst (n == 128) (void (locateMem (a.plus 8) 8 .write))
  writeVec shape.encoding dst (setLanes (← readVec (← anyKept cuts) dst) finished)
  | (_, .inl e) :: _ => some e
  | (_, .inr _) :: rest => firstFault rest
  | (i, a) :: rest =>
  | .opmask _ => .opmaskTidied
  | .opmask _ => if progress then .evexGatherCutsResult else .idleGatherCutsResult
  | .opmask _ => pure ()
  | .opmask k => do
  | .opmask k => do return lanes.filter (← readMask k).bit
  | .opmask k => writeMask k (Bits.ofFlags 64 (lanes.map fun i => (i, true)))
  | .signBits _ => .gatherTidiesMask
  | .signBits _ => if progress then .vexGatherCutsResult else .idleGatherCutsResult
  | .signBits v => do
  | .signBits v => do return lanes.filter (laneSign lane.bits (← readVec 512 v))
  | .signBits v => keepLowBits bits v
  | .signBits v => setVec v (setLanes 0#512 (lanes.map fun i => (i, Bits.allOnes lane.bits)))
  | [] => []
  | [] => none
  | [] => pure []
  | [] => pure []
  | [] => true
  | _, (_, .inl _) :: rest => completed true rest
  | _, [] => pure []
  | a :: rest =>
  | faulted, (i, .inr a) :: rest => do
  | i :: rest => do
  | none => mask.assign shape.lane []
  | opmask (k : KReg)
  | s :: rest => do
  | signBits (v : VReg)
  | some e => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Moves of the lanes a mask selects. A gather loads, and a scatter stores, one lane at each of
/-- A lane stored above a fault is stored again if a lower lane will overwrite it. -/
/-- A lane that later lanes overwrite may be skipped. -/
/-- A store masked by sign bits. It may write lane 0 and then all lanes, at once or after fetching
/-- A store of a scatter, with the offsets its lane covers in the segment. -/
/-- A store of some lanes that checks the others too: always (`id`) or `whenShown`. -/
/-- A VEX masked move may be tried whole, without alignment checking. An operand that is found
/-- After a fault, the destination and the mask may keep different widths. -/
/-- An unselected lane, or its first byte, may still be translated, and may fault. -/
/-- Deselect the given lanes and change nothing else. -/
/-- Every lane is located first, or under `partialStoreOnFault` just before its store. -/
/-- How many low bits of a gather's destination or vector mask are not cleared. -/
/-- Lanes above a fault may be tried. -/
/-- Lanes below the first fault complete; lanes above it may. -/
/-- Record progress in the mask. After some progress a fault may wait for the next attempt. -/
/-- Rewrite the mask to select exactly those of `lanes` that it selects now. -/
/-- Select exactly the given lanes. -/
/-- The lanes in `done` that overlap no lower lane still to be stored. `waiting` holds the offsets
/-- The lanes still to do: the sign bits of a vector register, or a mask register. -/
/-- The lanes that `find` locates before its first fault may be loaded in any order. -/
/-- The selected lanes of a VEX masked move. -/
/-- Try `f` on every lane, in any order under `d`. -/
/-- Unselected bytes may fault. SDM 2 and APM 4 MASKMOVDQU, APM 5 MASKMOVQ. -/
/-- Whether no two lanes, starting at these offsets, overlap. -/
@[expose] public section
def apart (lane : Size) : List (Bits 64) → Bool
def attemptAll (d : Choice) (f : Nat → Sem α) (lanes : List Nat) :
def attemptLanes (d : Choice) (f : Nat → Sem α) (lanes : List Nat) :
def attemptLoads (find : Nat → Sem Loc) (f : Nat → Sem α) (lanes : List Nat) :
def completed : (faulted : Bool) → List (Nat × Sum Exception α) → Sem (List (Nat × α))
def countedLanes (lane : Size) (done : List Nat) (lanes : List (Nat × Bits 64)) :
def elementCount (shape : Shape) (indexSize : Size) : Nat :=
def elementOffset (indexSize : Size) (a : Vsib) (i : Nat) : Sem (Bits 64) := do
def finishLanes (shape : Shape) (mask : LaneMask) (lanes finished : List Nat) :
def firstFault : List (Nat × Sum Exception α) → Option Exception
def gatherLanes (shape : Shape) (indexSize : Size) (dst : VReg) (src : Vsib)
def keptBits (shape : Shape) (indexSize : Size) (faulted : Bool) (cuts : Choice) :
def LaneMask.assign (lane : Size) (lanes : List Nat) : LaneMask → Sem Unit
def LaneMask.clear (lane : Size) (lanes : List Nat) : LaneMask → Sem Unit
def LaneMask.cutsResult (progress : Bool) : LaneMask → Choice
def LaneMask.keepLow (bits : Nat) : LaneMask → Sem Unit
def LaneMask.select (lane : Size) (lanes : List Nat) : LaneMask → Sem (List Nat)
def LaneMask.tidied : LaneMask → Choice
def LaneMask.tidy (mask : LaneMask) (lane : Size) (lanes : List Nat) : Sem Unit := do
def locateScattered (lane indexSize : Size) (a : Vsib) (i : Nat) : Sem Scattered := do
def maskedLanes (shape : Shape) (mask : VReg) (a : Address) (kind : AccessKind) :
def probeLane (lane : Size) (a : Address) (kind : AccessKind) (i : Nat) : Sem Unit := do
def Scattered.split (atomicity : Atomicity) (s : Scattered) : Sem (List Scattered) := do
def scatterLanes (shape : Shape) (indexSize : Size) (dst : Vsib) (src : VReg) (mask : KReg) :
def settled (lane : Size) (done : List Nat) (waiting : List (Bits 64)) :
def skipOverwritten : List Scattered → Sem (List Scattered)
def storeCheckingAll (howOften : Sem Unit → Sem Unit) (kind : StoreKind) (lane : Size) (a : Address)
def storeScattered (x : Bits n) (lanes : List Scattered) : Sem Unit := do
def storeSignMasked (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
def streamSelectedBytes (seg : Seg) (addressSize : Size16Up) (x mask : Bits n) : Sem Unit := do
def trySignMasked (shape : Shape) (a : Address) (kind : AccessKind) : Sem Address := do
def untilFault (f : Nat → Sem α) : List Nat → Sem (List (Nat × Sum Exception α))
does not wrap, and all of it may match breakpoints. -/
end X86.Insn
inductive LaneMask
module
namespace X86.Insn
of those met so far. -/
open Sem
public import X86.Arith.Shuffle
public import X86.Insn.Simd.VecOperand
several addresses; a fault keeps the lanes already done. -/
structure Scattered where
the instruction again. RF prevents a second restart. -/
variable {n : Nat} {α : Type}

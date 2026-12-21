-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Breakpoint
public import X86.Insn.ReadWrite
public import X86.Arith.Lanes
public import X86.Syntax.VecShape

/-! Masks, and vectors in memory. An inactive lane is not loaded or stored and does not fault, but
processors differ in what they check and translate around the active ones. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

def readMask (k : KReg) : Sem (Bits 64) := do return (← regs).mask.get k

def writeMask (k : KReg) (x : Bits 64) : Sem Unit :=
  modifyRegs fun r => { r with mask := r.mask.set k x }

def activeAmong (lanes : List Nat) : Masking → Sem (List Nat)
  | .none => pure lanes
  | .merge k | .zero k => do return lanes.filter (← readMask k.reg).bit

def activeLanes (s : Shape) : Sem (List Nat) := activeAmong s.lanes s.masking

/-- The active lanes of an operand of `n` bits, which may be narrower than the vector. -/
abbrev activeWithin (s : Shape) (n : Nat) : Sem (List Nat) :=
  activeAmong (List.range (n / s.lane.bits)) s.masking

/-! ## Single lanes -/

/-- Single lanes are exempt from alignment checking. -/
def locateLane (lane : Size) (seg : Seg) (offset : Bits 64) (kind : AccessKind) : Sem Loc := do
  locatePages (← linearAddress seg offset lane.bytes kind) lane.bytes kind

/-- The same operand, with no part that wraps. -/
def unwrapped (a : Address) : Sem Address := do
  pure ⟨a.seg, .regs none none, ← effectiveAddress a, .b64⟩

/-- The operand as its lanes see it. Only lanes that are `apart` may wrap, within 64 bytes. -/
def laneBase (apart : Sem Bool) (a : Address) : Sem Address := do
  if (← overhang a 64) == 0 then pure a else do if ← apart then pure a else unwrapped a

def opmaskBase (a : Address) : Sem Address := laneBase (quirk .opmaskLanesApart) a

/-- Whether a lane past the end of the address range usually wraps. -/
def laneWraps (a : Address) : Sem Bool := do
  pure ((a.addressSize == .b32 && !(← regs).in64BitMode) || (← quirk .lanesWrap))

def lanePiece (lane : Size) (a : Address) (kind : AccessKind) (i : Nat) : Sem Piece := do
  pure ⟨i * lane.bytes, ← locateWrapping (← laneWraps a) a (i * lane.bytes) lane.bytes kind⟩

/-- Check one byte, anywhere in the given lanes. -/
def probeAnyByte (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) : Sem Unit :=
  whenShown .maskedFaultAnywhere do
    let bytes := lanes.flatMap fun i => List.range' (i * lane.bytes) lane.bytes
    void (lanePiece .b8 a kind (← anyOf (bytes.headD 0) (bytes.drop 1)))

/-- A fault may report any byte that faults, before or after lower lanes are translated. -/
def lanePieces (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) :
    Sem (List Piece) := do
  whenShownIf .accessesReorder (1 <ᵇ lanes.length) (probeAnyByte lane a kind lanes)
  match ← attempt (Sem.mapM (lanePiece lane a kind) lanes) with
  | .inr pieces => do
    let order := if kind == .write then Choice.storesReorder else .loadsReorder
    lift (Physical.unordered (← cpu) .lane (kind == .write) order pieces)
  | .inl e => do
    probeAnyByte lane a kind lanes
    raise e

/-- The two end bytes of the given lanes. -/
def laneEnds (lane : Size) (lanes : List Nat) : List Nat :=
  (lanes.take 1).map (· * lane.bytes) ++
    (lanes.reverse.take 1).map fun i => (i + 1) * lane.bytes - 1

/-- Check the first and last byte of the lanes against the segment. One past the end of the address
range may be left until it is accessed. -/
def checkLaneRange (lane : Size) (a : Address) (kind : AccessKind) (lanes : List Nat) : Sem Unit :=
  whenShown .maskedRangeFirst do
    Sem.forM (fun k => do
      let beyond := (← overhang a (k + 1)) != 0
      if ← usuallyIf .wrapFree (← laneWraps a) beyond then void (linearPart (a.plus k) 0 1 kind)
      else unlessShownIf .wrapFree beyond (void (linearPart a k 1 kind)))
      (laneEnds lane lanes)

def probeEnds (lane : Size) (a : Address) (lanes : List Nat) : Sem Unit := do
  checkLaneRange lane a .write lanes
  whenShown .maskedStoreProbesEnds
    (Sem.forM (fun k => void (lanePiece .b8 a .write k)) (laneEnds lane lanes))

def loadChecked (n : Nat) (lane : Size) (a : Address) (lanes : List Nat) : Sem (Bits n) := do
  lift (Physical.loadPieces n (← lanePieces lane a .read lanes))

/-- The given lanes of memory, and zero elsewhere. Each may be translated just before its load. -/
def loadLanes (n : Nat) (lane : Size) (a : Address) (lanes : List Nat) : Sem (Bits n) := do
  checkLaneRange lane a .read lanes
  if ← showsIf .accessesReorder (1 <ᵇ lanes.length) then do
    let values ← Sem.mapM (fun i => loadChecked n lane a [i])
      (← lift (Prog.shuffle .maskedFaultAnywhere lanes))
    pure (values.foldl (· ||| ·) 0#n)
  else loadChecked n lane a lanes

def storeChecked (kind : StoreKind) (lane : Size) (a : Address) (x : Bits n) (lanes : List Nat) :
    Sem Unit := do
  lift (Physical.storePieces kind x (← lanePieces lane a .write lanes))

/-- Past the end of the address range, lanes may be checked and stored one at a time. -/
def storeLanes (lane : Size) (a : Address) (lanes : List Nat) (x : Bits n) : Sem Unit := do
  probeEnds lane a lanes
  let singly ← if (← overhang a (n / 8)) == 0 then pure false else anyBool
  if singly then Sem.forM (fun i => storeChecked .plain lane a x [i]) lanes
  else if ← shows .partialStoreOnFault then do
    unlessShown .laterFaultFirst (void (lanePieces lane a .write lanes))
    Sem.forM (fun i => storeChecked .plain lane a x [i])
      (← lift (Prog.shuffle .storesReorder lanes))
  else storeChecked .plain lane a x lanes

/-! ## Whole vectors -/

/-- Half `i` of an operand of `n` bits. -/
abbrev Address.half (a : Address) (n i : Nat) : Address := a.plus (n / 16 * i)

abbrev checkHalves (n : Nat) (a : Address) : Sem Unit :=
  Sem.forM (fun i => void (locateMem (a.half n i) (n / 16) .write)) [0, 1]

/-- Whether an operand of `n` bits is two accesses, each with its own address and checks. -/
def inHalves (n : Nat) (kind : AccessKind) : Sem Bool :=
  showsIf (if n == 512 && kind == .write then .wideStoreHalvesApart else .upperHalfApart) (256 ≤ᵇ n)

def loadUnmasked (atomicity : Atomicity) (n : Nat) (a : Address) : Sem (Bits n) := do
  let half := fun i => readWide atomicity (n / 2) (a.half n i)
  if ← inHalves n .read then do
    let (low, high) ← loadInTurn .partOrderFree (half 0) (half 1)
    pure (Bits.zext n (high ++ low))
  else readWide atomicity n a

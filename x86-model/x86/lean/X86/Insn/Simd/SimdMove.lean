-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MaskedMove

/-! Vector moves. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n w : Nat} {Mask Source : Type}

def Merged.withLane (v : Merged Mask Source) (i : Nat) (x : Bits w) : Sem (Bits 128) := do
  pure (setLaneAt i (← readVec 128 v.left) x)

/-- Lane `i` of a register, or the one lane in memory. -/
def VecMem.readLane (lane : Size) (i : Nat) : VecMem → Sem (Bits lane.bits)
  | .reg v => do return (← readVec 128 v).lane lane.bits i
  | .mem a => readMem lane a

def checkMoveAlignment (alignment : Alignment) (shape : Shape) (a : Address) : Sem Atomicity := do
  let aligned := alignment == .aligned
  let idle := (← activeLanes shape).isEmpty
  when (← if idle then showsIf .idleMoveAligned aligned else pure aligned)
    (requireAligned a shape.bytes)
  pure (if aligned then .alignedMove else .move)

def streamTo (a : Address) (x : Bits n) : Sem Unit := storeUnmasked .nonTemporal .nonTemporal a x

/-- A 128-bit MOVDDUP reads only the lane it uses, and so may each half of a 256-bit one. -/
def readDuplicated (shape : Shape) : VecSource → Length → Sem (Bits shape.bits)
  | .mem a, .v128 => readSource shape.noFaultSuppression shape.bits (.broadcast a)
  | .mem a, .v256 => do
    if ← shows .vmovddupReadsLess then do
      let (low, high) ← inTurn .partOrderFree (readMem .b64 a) (readMem .b64 (a.plus 16))
      pure (Bits.ofList shape.bits [low, low, high, high])
    else do pure (duplicate 64 .low (← loadUnmasked .ordinary shape.bits a))
  | src, _ => do return duplicate 64 .low (← readSource shape.noFaultSuppression shape.bits src)

/-- Inactive lanes of memory are not written but still fault and match breakpoints. -/
def VecDest.writeCheckingAll (s : Shape) (x : Bits n) : VecDest → Sem Unit
  | .mem (.evex _ (some _)) dst _ => do
    watchRange (do return !(← shows .plainTrapsInexact)) (← linearStart dst) (n / 8) .write
    storeCheckingAll id .plain s.lane (← laneBase (shows .wrapFree) dst) (← activeLanes s) x
  | v => v.write s x

/-- Length zero means 64. The upper half, and a field that passes bit 63, are undefined. -/
def updateField (u : ChipResult) (dst src : VReg) (length index : Bits 6)
    (f : Bits 64 → Nat → Bits 64) : Sem Unit := do
  let width := (length - 1#6).toNat + 1
  let inputs := [(← readVec 128 dst).toNat, (← readVec 128 src).toNat, length.toNat, index.toNat]
  let any := (← undefinedResult u 128) inputs
  let low := f (← readVec 64 dst) width
  writeVec .legacy dst (if index.toNat + width ≤ᵇ 64 then any.splice 0 low else any)

def extractField (dst : VReg) (length index : Bits 6) : Sem Unit :=
  updateField .extrq dst dst length index fun old width =>
    Bits.zext 64 (old.slice index.toNat width)

def insertField (dst src : VReg) (length index : Bits 6) : Sem Unit := do
  let x ← readVec 64 src
  updateField .insertq dst src length index fun old width =>
    old.splice index.toNat (x.slice 0 width)

def SimdMove.shape : SimdMove → Shape
  | .mov _ lane form _ _ => form.shape id lane.size
  | .movStore _ lane form _ _ => form.shape merging lane.size
  | .lddqu form _ _ => form.shape Empty.elim .b64
  | .vmovrs lane length masking _ _ => ⟨.evex, length, lane, masking⟩
  | .movntdq form _ _ | .movntp _ form _ _ | .movntdqa form _ _ =>
    form.shape (fun _ => .none) .b64
  | .movFromInt encoding _ _ _ | .movToInt encoding _ _ _ | .movLowest encoding _ _ _
  | .movHalfStore _ _ encoding _ _ | .pextr encoding _ _ _ _ | .extractps encoding _ _ _
  | .maskmovdqu encoding _ _ _ _ => .whole encoding .v128 .b64
  | .movntScalar _ _ _ | .extrq _ _ | .extrqImm _ _ _ | .insertq _ _ | .insertqImm _ _ _ _ =>
    .whole .legacy .v128 .b64
  | .movScalar lane v => v.form.shape id lane.size
  | .movScalarLoad lane form _ _ => form.shape id lane.size
  | .movScalarStore lane form _ _ => form.shape merging lane.size
  | .movHalf _ _ v | .insertps v _ _ _ => v.form.shape (fun _ => .none) .b64
  | .pinsr _ v _ => v.form.shape (fun _ => .none) .b64
  | .movddup v => (v.operands VecMem.source .b64).shape
  | .duplicateHalf _ v => (v.operands VecMem.source .b32).shape
  | .widen _ widths v => (v.operands VecMem.source widths.wide).shape
  | .narrow _ widths v => v.shape widths.narrow
  | .movmsk lane form _ _ => form.shape Empty.elim lane.size
  | .pmovmskb form _ _ => form.shape Empty.elim .b8
  | .vinsert lane _ v _ => (v.operands VecMem.source lane.size).shape
  | .vextract lane _ v _ => v.shape lane.size
  | .vmaskmovLoad lane length _ _ _ | .vmaskmovStore lane length _ _ _
  | .vgatherVex lane _ length _ _ _ =>
    .whole .vex length.length lane.size

















      (fun s => { s.noFaultSuppression with length := block.length })
      fun _ _ left x => setLaneAt index.toNat left (Bits.zext block.length.bits x)
      let (low, high) ← inTurn .partOrderFree (readMem .b64 a) (readMem .b64 (a.plus 16))
      narrowing.apply widths.narrow.bits (x.lane widths.wide.bits i))
      pure (Bits.ofList shape.bits [low, low, high, high])
      sign.extend widths.wide.bits (x.lane widths.narrow.bits i))
      writeMem lane.size dst (← readVec lane.bits src)
    (f : Bits 64 → Nat → Bits 64) : Sem Unit := do
    (requireAligned a shape.bytes)
    (v.operands VecMem.source .b32).run Shape.noFaultSuppression fun _ _ _ x => duplicate 32 half x
    (v.operands VecMem.source lane.size).run
    .whole .legacy .v128 .b64
    .whole .vex length.length lane.size
    Bits.zext 64 (old.slice index.toNat width)
    dst.write lane (laneAt lane.bits index.toNat (← readVec 128 src))
    dst.write lane.size (← readVec lane.bits src)
    else do pure (duplicate 64 .low (← loadUnmasked .ordinary shape.bits a))
    else touchMasked lane.bits dst .write
    extractField dst (c.slice 0 6) (c.slice 8 6)
    form.shape (fun _ => .none) .b64
    if (← activeLanes shape).contains 0 then do
    if ← shows .vmovddupReadsLess then do
    insertField dst src (c.slice 64 6) (c.slice 72 6)
    let c ← readVec 128 src
    let c ← readVec 64 control
    let dst ← trySignMasked shape dst .write
    let early ← shows .nonTemporalLoadsReorder
    let lanes ← maskedLanes shape mask dst .write
    let lanes ← maskedLanes shape mask src .read
    let src ← trySignMasked shape src .read
    let w := v.operands VecMem.source .b64
    let w := v.operands VecMem.source widths.narrow
    let x ← loadVec shape .ordinary shape.bits src
    let x ← readSource w.shape (widths.narrowBits shape.bits) w.right
    let x ← readVec shape.bits v.src
    let x ← v.withLane dstIndex.toNat (← v.src.readLane .b32 srcIndex.toNat)
    old.splice index.toNat (x.slice 0 width)
    requireAligned dst shape.bytes
    requireAligned src shape.bytes
    setGpr dst (signBits shape.lane.bits (← readVec shape.bits src))
    storeCheckingAll id .plain s.lane (← laneBase (shows .wrapFree) dst) (← activeLanes s) x
    storeSignMasked shape.lane dst lanes (← readVec shape.bits src)
    storeVec shape (← checkMoveAlignment alignment shape dst) dst (← readVec shape.bits src)
    streamSelectedBytes seg addressSize (← readVec 128 src) (← readVec 128 mask)
    streamTo dst (← readVec shape.bits src)
    v.write shape (Bits.ofLanes (widths.narrowBits shape.bits) widths.narrow.bits fun i =>
    v.writeCheckingAll shape (laneAt block.length.bits index.toNat (← readVec shape.bits v.src))
    watchRange (do return !(← shows .plainTrapsInexact)) (← linearStart dst) (n / 8) .write
    writeLanes shape dst (← if early then anyBits shape.bits else pure x)
    writeLanes shape dst (← loadLanes shape.bits shape.lane src lanes)
    writeLanes shape dst (← loadVec shape (← checkMoveAlignment alignment shape a) shape.bits a)
    writeLanes shape dst (← loadVec shape .move shape.bits src)
    writeLanes shape dst (← readVec shape.bits v)
    writeLanes shape v.dst (setLanes x ((Bits.onePositions zeroed).map fun i => (i, 0#32)))
    writeLanes shape v.dst (← v.withLane half.index (← v.src.readLane .b64 (1 - half.index)))
    writeLanes shape v.dst (← v.withLane index.toNat (← v.src.read lane))
    writeLanes shape w.dst (Bits.ofLanes shape.bits widths.wide.bits fun i =>
    writeLanes shape w.dst (← readDuplicated shape w.right shape.length)
    writeMem .b64 dst ((← readVec 128 src).lane 64 half.index)
    writeScalar shape dst (Bits.zext 128 (← readScalar shape (.mem src)))
    writeScalar shape v.dst (← v.withLane 0 (← readVec lane.bits v.src))
    writeVec encoding dst (Bits.zext 128 (← readVec lane.bits src))
    writeVec encoding dst (Bits.zext 128 (← src.read lane.size))
  let aligned := alignment == .aligned
  let any := (← undefinedResult u 128) inputs
  let idle := (← activeLanes shape).isEmpty
  let inputs := [(← readVec 128 dst).toNat, (← readVec 128 src).toNat, length.toNat, index.toNat]
  let low := f (← readVec 64 dst) width
  let shape := instr.shape
  let width := (length - 1#6).toNat + 1
  let x ← readVec 64 src
  match instr with
  pure (if aligned then .alignedMove else .move)
  pure (setLaneAt i (← readVec 128 v.left) x)
  updateField .extrq dst dst length index fun old width =>
  updateField .insertq dst src length index fun old width =>
  when (← if idle then showsIf .idleMoveAligned aligned else pure aligned)
  writeVec .legacy dst (if index.toNat + width ≤ᵇ 64 then any.splice 0 low else any)
  | .duplicateHalf _ v => (v.operands VecMem.source .b32).shape
  | .duplicateHalf half v =>  -- MOVSLDUP MOVSHDUP
  | .extractps _ dst src index => do dst.write .b32 (laneAt 32 index.toNat (← readVec 128 src))
  | .extrq dst control => do
  | .extrqImm dst length index => extractField dst length index
  | .insertps v srcIndex dstIndex zeroed => do
  | .insertq dst src => do
  | .insertqImm dst src length index => insertField dst src length index
  | .lddqu _ dst src | .vmovrs _ _ _ dst src => do
  | .lddqu form _ _ => form.shape Empty.elim .b64
  | .maskmovdqu _ seg addressSize src mask => do
  | .maskmovdqu encoding _ _ _ _ => .whole encoding .v128 .b64
  | .mem (.evex _ (some _)) dst _ => do
  | .mem a => readMem lane a
  | .mem a, .v128 => readSource shape.noFaultSuppression shape.bits (.broadcast a)
  | .mem a, .v256 => do
  | .mov _ _ _ dst (.reg v) => do  -- MOVAPS MOVUPD MOVDQA and so on
  | .mov _ lane form _ _ => form.shape id lane.size
  | .mov alignment _ _ dst (.mem a) => do
  | .movddup v => (v.operands VecMem.source .b64).shape
  | .movddup v => do
  | .movFromInt encoding _ _ _ | .movToInt encoding _ _ _ | .movLowest encoding _ _ _
  | .movFromInt encoding lane dst src => do  -- VMOVW MOVD MOVQ
  | .movHalf _ _ v | .insertps v _ _ _ => v.form.shape (fun _ => .none) .b64
  | .movHalf _ half v => do  -- MOVLP MOVHP MOVHLPS MOVLHPS
  | .movHalfStore _ _ encoding _ _ | .pextr encoding _ _ _ _ | .extractps encoding _ _ _
  | .movHalfStore _ half _ dst src => do  -- MOVLP MOVHP
  | .movLowest encoding lane dst src => do  -- VMOVW VMOVD MOVQ
  | .movmsk _ _ dst src | .pmovmskb _ dst src => do
  | .movmsk lane form _ _ => form.shape Empty.elim lane.size
  | .movntdq _ dst src | .movntp _ _ dst src => do
  | .movntdq form _ _ | .movntp _ form _ _ | .movntdqa form _ _ =>
  | .movntdqa _ dst src => do
  | .movntScalar _ _ _ | .extrq _ _ | .extrqImm _ _ _ | .insertq _ _ | .insertqImm _ _ _ _ =>
  | .movntScalar lane dst src => do streamTo dst (← readVec lane.bits src)
  | .movScalar lane v => do
  | .movScalar lane v => v.form.shape id lane.size
  | .movScalarLoad _ _ dst src => do
  | .movScalarLoad lane form _ _ => form.shape id lane.size
  | .movScalarStore lane _ dst src => do
  | .movScalarStore lane form _ _ => form.shape merging lane.size
  | .movStore _ lane form _ _ => form.shape merging lane.size
  | .movStore alignment _ _ dst src => do
  | .movToInt _ lane dst src => do  -- VMOVW MOVD MOVQ
  | .narrow _ widths v => v.shape widths.narrow
  | .narrow narrowing widths v => do
  | .pextr _ lane dst src index => do
  | .pinsr _ v _ => v.form.shape (fun _ => .none) .b64
  | .pinsr lane v index => do
  | .pmovmskb form _ _ => form.shape Empty.elim .b8
  | .reg v => do return (← readVec 128 v).lane lane.bits i
  | .vextract _ block v index => do
  | .vextract lane _ v _ => v.shape lane.size
  | .vgather _ index _ dst src mask => gatherLanes shape index.size dst src (.opmask mask.reg)
  | .vgather lane _ length _ _ _ | .vscatter lane _ length _ _ _ => .whole .evex length lane.size
  | .vgatherVex _ index _ dst src mask => gatherLanes shape index.size dst src (.signBits mask)
  | .vgatherVex lane _ length _ _ _ =>
  | .vinsert lane _ v _ => (v.operands VecMem.source lane.size).shape
  | .vinsert lane block v index =>
  | .vmaskmovLoad _ _ dst mask src => do
  | .vmaskmovLoad lane length _ _ _ | .vmaskmovStore lane length _ _ _
  | .vmaskmovStore _ _ dst mask src => do
  | .vmovrs lane length masking _ _ => ⟨.evex, length, lane, masking⟩
  | .vscatter _ index _ dst src mask => scatterLanes shape index.size dst src mask.reg
  | .widen _ widths v => (v.operands VecMem.source widths.wide).shape
  | .widen sign widths v => do
  | src, _ => do return duplicate 64 .low (← readSource shape.noFaultSuppression shape.bits src)
  | v => v.write s x
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Vector moves. -/
/-- A 128-bit MOVDDUP reads only the lane it uses, and so may each half of a 256-bit one. -/
/-- Inactive lanes of memory are not written but still fault and match breakpoints. -/
/-- Lane `i` of a register, or the one lane in memory. -/
/-- Length zero means 64. The upper half, and a field that passes bit 63, are undefined. -/
@[expose] public section
def checkMoveAlignment (alignment : Alignment) (shape : Shape) (a : Address) : Sem Atomicity := do
def extractField (dst : VReg) (length index : Bits 6) : Sem Unit :=
def insertField (dst src : VReg) (length index : Bits 6) : Sem Unit := do
def Merged.withLane (v : Merged Mask Source) (i : Nat) (x : Bits w) : Sem (Bits 128) := do
def readDuplicated (shape : Shape) : VecSource → Length → Sem (Bits shape.bits)
def SimdMove.run (instr : SimdMove) : Sem Unit :=
def SimdMove.shape : SimdMove → Shape
def streamTo (a : Address) (x : Bits n) : Sem Unit := storeUnmasked .nonTemporal .nonTemporal a x
def updateField (u : ChipResult) (dst src : VReg) (length index : Bits 6)
def VecDest.writeCheckingAll (s : Shape) (x : Bits n) : VecDest → Sem Unit
def VecMem.readLane (lane : Size) (i : Nat) : VecMem → Sem (Bits lane.bits)
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.Simd.MaskedMove
variable {n w : Nat} {Mask Source : Type}

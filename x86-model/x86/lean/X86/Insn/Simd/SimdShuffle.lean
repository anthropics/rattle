















      alignRight (lane.bits * count.toNat % n)
      blendLanes lane.bits (laneSign lane.bits signs)
      blendLanes lane.bits fun i => control.bit (i % 8)
      let copies ← lift (Prog.interleaveAll ((List.range (s.bits / m)).map fun _ => once))
      let early := lanes.take (32 - (← anyUpTo 31))
      let once ← detach (loadGroup s m a)
      mapLanes (blockBits n) fun x => direction.shift x (8 * count.toNat)
      op.apply lane.bits old a b
      pure (Bits.ofList s.bits copies)
      shuffleGroups 128 (n / 128) control
      shuffleGroups lane.bits (128 / lane.bits) control
      storeChecked .plain .b8 dst (compressLanes 8 active 0#n x) early
      zipLanes (blockBits n) (alignRight (8 * count.toNat))
      zipLanes (blockBits n) (packBlock sign size)
      zipLanes (blockBits n) (unpackBlock half lane.bits)
    (compressLanes s.lane.bits (← activeLanes s) 0#n x)
    (v.operands Empty.elim lane.size).run Shape.faultSuppression fun _ _ =>
    (v.operands id .b8).run (Shape.allLanesOf .b64) fun _ _ => zipLanes 64 bytesAt
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ _ =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ _ a b => pickInBlocks a b lane
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ old a b =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun n _ =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun n _ =>
    broadcastGroup (form.shape id lane.size) block.length.bits dst (.mem src)
    broadcastGroup ⟨.evex, length, .b32, masking⟩ 64 dst src
    checkMaskedAlignment m s.lane a .read lanes
    else do pure (replicate s.bits (← loadGroup s m a))
    if ← shows .compressStoresLanes then storeCompressed s dst x else storeVec s .bytewise dst x
    if ← shows .repeatedLoads then do
    let (a, b) ← readPair (v.shape .b8) v.left v.right.source
    let a ← opmaskBase a
    let a ← opmaskBase a
    let active ← activeLanes s
    let active ← activeLanes v.shape
    let count := m / s.lane.bits
    let lanes := (List.range count).filter used.contains
    let lanes := List.range active.length
    let left ← inactiveLanes v.shape.bits v.left v.shape.masking
    let rest ← inactiveLanes n dst masking
    let right ← readSource v.shape v.shape.bits v.right
    let s : Shape := ⟨.evex, length, lane.size, masking⟩
    let s := v.shape lane.size
    let signs ← readVec 256 v.selector
    let used := (← activeLanes s).map (· % count)
    let v := operands.operands id lane.size
    let v := operands.operands VecMem.source lane.size
    let x ← loadForMmx (readMem .b32 a)
    let x ← readCompressed s src masking
    loadLanes m s.lane a lanes
    loadLanes s.bits s.lane a (← firstLanes s a .read)
    runAt .vex .v256 dst left right fun _ => chooseBlocks control
    runOnLowHalf dst a (unpackBlock .low lane.bits)
    storeCompressed s dst x
    storeFirstHalf s dst x
    storeFirstHalf s dst x
    touchEnds m a .read
    touchGroup m a s.masking
    touchMasked s.bits a .read
    v.embed.run (Unary.operands id .b8) Shape.noFaultSuppression fun n _ _ =>
    v.run (Packed.operands id lane.size) Shape.noFaultSuppression fun n _ =>
    v.run (Packed.operands id size.narrow) (Shape.allLanesOf size.wide) fun n _ =>
    v.run (Packed.operands VecMem.source .b8) Shape.noFaultSuppression fun _ _ => shuffleBytes
    v.run (Packed.operands VecMem.source .b8) Shape.noFaultSuppression fun n _ =>
    v.run (Unary.operands id op.lane) Shape.noFaultSuppression fun _ _ _ x => op.apply control x
    v.sources.operands.run Shape.faultSuppression fun _ _ =>
    when (← succeeds (lanePieces .b8 dst .write lanes)) do
    writeBits (v.shape .b8) v.dst fun i => (a.lane 64 (i / 8)).bit (b.field (8 * i) 6)
    writeCompressed s (← readVec s.bits v.src) v s.masking
    writeLanes s dst (expandLanes lane.bits (← activeLanes s) x)
    writeLanes v.shape v.dst (← readBroadcast v.shape v.right)
    writeLanes ⟨.evex, length, lane, masking⟩ dst (replicate length.bits (← src.read lane))
    writeMmx dst (unpackBlock .low lane.bits (← readMmx dst) (Bits.zext 64 x))
    writeVec s.encoding dst (compressLanes s.lane.bits (← activeLanes s) rest x)
    writeVec v.shape.encoding v.dst (blendLanes lane.bits active.contains left right)
  checkMaskedAlignment s.bits s.lane a kind lanes
  let dst ← opmaskBase dst
  let lanes := List.range (← activeLanes s).length
  match s.masking with
  pure lanes
  storeLanes s.lane dst (← firstLanes s dst .write)
  touchUnder .maskedMadeWhole s.bits dst .write
  whenShownIf .repeatedStores (s.bits == 512 && s.lane == .b8) do
  writeLanes s dst (← readCopies s m src)
  | .blend lane v control =>
  | .blendv lane v => do
  | .mem _ dst _, .none => do
  | .mem _ dst _, _ => do
  | .mem a => do
  | .mem a | .broadcast a => do loadBroadcast s.bits s.lane a s.masking (← activeLanes s)
  | .mem a, .none => loadVec s .ordinary s.bits a
  | .mem a, _ => do
  | .none => loadUnmasked .ordinary m a
  | .none => pure ()
  | .pack sign size v =>
  | .palignr v count =>
  | .pshufb v =>
  | .reg _ dst _, masking => do
  | .reg v => do return replicate s.bits (← readVec m v)
  | .reg v => do return replicate s.bits (← readVec s.lane.bits v)
  | .reg v, _ => readVec s.bits v
  | .shiftBytes direction v count =>  -- PSLLDQ PSRLDQ
  | .shuffle op v control =>
  | .shufp lane v control =>
  | .unpck .low lane (.mmx dst (.mem a)) => do
  | .unpck .low lane (.vec (.legacy dst (.mem a))) =>
  | .unpck half lane v =>
  | .valign lane v count =>
  | .vblendm lane operands => do
  | .vbroadcast lane operands => do
  | .vbroadcast32x2 _ length masking dst src =>
  | .vbroadcastBlock lane block form dst src =>
  | .vcompress lane v => do
  | .vexpand lane length masking dst src => do
  | .vpbroadcastGpr lane length masking dst src => do
  | .vperm op lane v =>
  | .vperm2 _ dst left right control =>
  | .vpermil lane v =>
  | .vpmultishiftqb v =>
  | .vpshufbitqmb v => do
  | .vshuf lane v control =>
  | _ => do
  | _ => touchMasked m a .read
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Rearranging lanes. A block is 128 bits, or all of an MMX register. The mask limits the memory
/-- `m` bits to be replicated. A lane is read if one of its copies is active. -/
/-- A 512-bit compress of bytes may store up to 32 of its first bytes and then start over. -/
/-- As many lanes from the start of memory as the mask has active lanes. -/
@[expose] public section
accessed only in blends, broadcasts, compress and expand. SDM 2A 2.8. -/
def broadcastGroup (s : Shape) (m : Nat) (dst : VReg) (src : VecMem) : Sem Unit := do
def firstLanes (s : Shape) (a : Address) (kind : AccessKind) : Sem (List Nat) := do
def loadGroup (s : Shape) (m : Nat) (a : Address) : Sem (Bits m) :=
def readBroadcast (s : Shape) : VecSource → Sem (Bits s.bits)
def readCompressed (s : Shape) : VecMem → Masking → Sem (Bits s.bits)
def readCopies (s : Shape) (m : Nat) : VecMem → Sem (Bits s.bits)
def SimdShuffle.run : SimdShuffle → Sem Unit
def storeCompressed (s : Shape) (dst : Address) (x : Bits n) : Sem Unit := do
def storeFirstHalf (s : Shape) (dst : Address) (x : Bits n) : Sem Unit := do
def touchGroup (m : Nat) (a : Address) : Masking → Sem Unit
def writeCompressed (s : Shape) (x : Bits n) : VecDest → Masking → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Shuffle
public import X86.Insn.Simd.MmxOperand
variable {n m : Nat}

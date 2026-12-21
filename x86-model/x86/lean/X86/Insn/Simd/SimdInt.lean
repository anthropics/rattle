








      Bits.ofLanes n 128 fun i => op.apply control i (x.lane 128 i) (y.lane 128 i)
      mapLanes lane.bits fun a => op.apply a
      mapLanes lane.bits fun a => op.apply a count.toNat
      overflow.add (left.times right) old (dotProduct element.size.bits left right a b)
      zipLanes (blockBits n) (pairwise pair.lane.bits fun a b => pair.op.apply a b)
      zipLanes lane.bits fun a b => op.apply a b
      zipLanes op.lane.bits fun a b => op.apply a b
      zipLanes p.precision.lane.bits fun a b => op.packedOp.apply a b
    (f : (old left right : Bits lane.bits) → Bits lane.bits) : Sem Unit :=
    (v.operands id p.precision.lane).run Shape.faultSuppression fun _ _ =>
    (v.operands VecMem.source .b16).run Shape.noFaultSuppression fun n _ x y =>
    pure (if ← shows .wordShiftReadsAll then Shape.noFaultSuppression else Shape.faultSuppression)
    runOnLowHalf dst a (shiftLanes op lane.size)
    runTernary .b32 v fun old a b =>
    runTernary .b64 v fun old a b => old + Bits.zext 64 ((product52 a b).lane 52 half.index)
    runTernary lane.size v (zipLanes3 1 fun a b c => table.slice (Bits.toNat (a ++ b ++ c)) 1)
    runTernary lane.size v fun _ a b => direction.shiftIn a b (count.toNat % lane.bits)
    runTernary lane.size v fun a b count => direction.shiftIn a b (count.toNat % lane.bits)
    v.embed.run (Unary.operands id lane.size) (← v.source lane) fun _ _ _ =>
    v.run (Packed.operands Empty.elim pair.lane) Shape.faultSuppression fun n _ =>
    v.run (Packed.operands id lane) Shape.faultSuppression fun _ _ =>
    v.run (Packed.operands VecMem.source lane.size) Shape.mem128 fun _ _ => shiftLanes op lane.size
    v.run (Packed.operands VecMem.source op.lane) Shape.noFaultSuppression fun _ _ =>
    v.run (Unary.operands id lane) Shape.faultSuppression fun _ _ _ =>
    v.run Unmasked.operands Shape.faultSuppression fun _ _ => zipLanes 64 (byteDistance 64)
  (v.operands id lane).run Shape.faultSuppression fun _ => zipLanes3 lane.bits f
  | .binary op lane v =>
  | .doubleShift direction lane v =>  -- VPSHLDV VPSHRDV
  | .doubleShiftImm direction lane v count =>  -- VPSHLD VPSHRD
  | .evex _ (.merge _) _ (.mem _), .b16 | .evex _ (.zero _) _ (.mem _), .b16 => do
  | .floatLogic op p v =>
  | .horizontal pair v =>
  | .phminposuw encoding dst src => runAt encoding .v128 dst dst src fun _ _ => minimumWord
  | .pmadd op v =>
  | .psadbw v =>
  | .shift op lane (.vec (.legacy dst (.mem a))) =>  -- PSLLW PSRLD PSRAW and so on
  | .shift op lane v =>
  | .shiftImm op lane v count => do  -- the same by an immediate, VPROLD VPRORQ
  | .slidingSum op v control =>
  | .unary op lane v =>
  | .vbmac sum v => v.operands.run Shape.faultSuppression fun _ => zipLanes3 256 sum.multiplyAdd
  | .vpdp element left right overflow v =>
  | .vpmadd52 half v =>
  | .vpternlog lane v table =>
  | _, _ => pure Shape.faultSuppression
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Integer arithmetic and logic on lanes. -/
/-- `f` takes a lane of the old destination and of each source. -/
/-- A shift count is 128 bits at every vector length, and is read whatever the mask. -/
/-- Inactive words of memory are not read, except under `wordShiftReadsAll`. -/
@[expose] public section
def runTernary (lane : Size) (v : Packed VecSource)
def Shape.mem128 (s : Shape) : Shape := { s.noFaultSuppression with length := .v128 }
def Shifted.source : Shifted → Size16Up → Sem (Shape → Shape)
def SimdInt.run : SimdInt → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Packed
public import X86.Insn.Simd.MmxOperand
public import X86.Syntax.LaneSize
public import X86.Syntax.Simd
variable {n : Nat}

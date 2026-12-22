












        (alternateLanes t.width 0 x y) (alternateLanes t.width 1 x y)
      (order.apply op p.precision)
      (q.apply p.precision)
      (readScalar ⟨.evex, .v128, p.precision.lane, merging mask⟩ right.source)
      (readSource (v.shape p.lane) v.length.bits v.right.source)
      FloatOp.apply p.precision (if i % 2 == 0 then .sub else .add)
      let keep := keepLanes t.width
      op.apply
      order.apply (op.inLane i) p.precision
      pure (keep results (← innerProduct t (keep products x) (keep products y)))
      reportStage t (fun c => op.op.apply p.precision c 0#t.width)
    (Bits.ofLanes n t.width fun i => x.lane t.width (max i (i ^^^ d)))
    (Bits.ofLanes n t.width fun i => x.lane t.width (min i (i ^^^ d)))
    (mask : Option Writemask) (dst : KReg) (left : VReg) (right : Sem (Bits n)) : Sem Unit := do
    (v.operands Empty.elim p.precision.lane).runEachLane .mxcsr p.precision fun i =>
    (v.operands Empty.elim p.precision.lane).runLanes .mxcsr p.precision (q.apply p.precision)
    (v.operands Empty.elim p.precision.lane).runLowest .mxcsr (·.left) p.precision
    (v.operands Empty.elim p.precision.lane).runWhole fun x y =>
    (v.operands Empty.elim p.precision.lane).runWhole fun x y => do
    (v.operands FloatScalar.source .b32).runLowest v.rounding.neverFaulting (·.left) .single
    (v.operands FloatScalar.source p.precision.lane).runLowest v.rounding (·.dst) p.precision
    (v.operands FloatSource.source .b32).runLanes v.rounding.neverFaulting .single op.apply
    (v.operands FloatSource.source p.precision.lane).runEachLane v.rounding p.precision fun i =>
    (x y : Bits n) : Sem (Bits n) :=
    compareToMask q p v.right.rounding v.mask v.dst v.left
    compareToMask q p.precision right.rounding mask dst left
    f c (x.lane t.width i) (y.lane t.width i)
    let lanes ← Sem.mapM (anyNan t [products, pairs] sums) (List.range (n / t.width))
    let t := p.precision.format
    let t := p.precision.format
    let x := (← undefinedResult .dotNan t.width) (i % count :: block.map Bits.toNat)
    pure (Bits.ofList n lanes)
    pure (if isNan x && block.contains x then x else sum)
    q.bit p.format (p.control c) (x.lane w i) (y.lane w i))
    runTernary .b32 v fun sum a b => addProduct format a b 0 (addProduct format a b 1 sum)
    Sem (Bits t.width) :=
    Sem FloatOrder := do
    setFlags (← compareLowest kind p left right).flags
    setFlags (← compareLowest kind p.precision left (.evex right)).extendedFlags
    void (addPartners t 2 (← addPartners t 1 (products.lane 128 (← anyOf 0 [1]))))
  computeLanes .mxcsr (List.range (n / t.width)) x fun c i =>
  else do
  Ieee.flushedMulAdd (element a) (element b) sum
  if !isNan sum then pure sum else do
  if ← quirk .dotProductLowestNan then pure sums
  let a := Ieee.unpack p.format c (← readVec p.format.width left)
  let b := Ieee.unpack p.format c (Bits.zext p.format.width (← readScalar s right.source))
  let block := terms.flatMap fun x => (List.range' (i / count * count) count).map (x.lane t.width)
  let c := p.control (← regs).mxcsr
  let count := 128 / t.width
  let element := fun (pair : Bits 32) => format.toSingle (pair.lane 16 i)
  let isNan := fun x => Ieee.isNan (Ieee.unpack t Mxcsr.initial x)
  let lanes ← activeAmong (List.range (n / w)) (merging mask)
  let pairs ← addPartners t 1 products
  let products ← reportStage t (fun c => Ieee.binary t c (Ieee.mul t)) x y
  let s := right.shape p.lane
  let sum := sums.lane t.width i
  let sums ← if t.width == 64 then pure pairs else addPartners t 2 pairs
  let w := p.format.width
  let x ← readVec n left
  let y ← right
  pure (Ieee.compare a b)
  raiseSimdExceptions (kind.raises p.format a b) (p.rounding right.rounding)
  reportStage t (fun c => Ieee.binary t c (Ieee.add c.mode))
  whenShownIf .vdppsHalvesApart (n == 256) do
  writeMask dst (← computeLanes (p.rounding encoded) lanes 0#64 fun c i =>
  | .addsub p v =>
  | .cmpPacked q p v =>
  | .cmpPackedToMask q p v =>
  | .cmpScalar q p v =>
  | .cmpScalarToMask q p mask dst left right =>
  | .comis kind p left right => do  -- COMISS UCOMISD and so on
  | .complexPacked op v =>  -- VFMADDCPH VFCMADDCPH VFMULCPH VFCMULCPH
  | .complexScalar op v =>  -- VFMADDCSH VFCMADDCSH VFMULCSH VFCMULCSH
  | .dotPairs format v =>  -- VDPPHPS VDPBF16PS
  | .dpp p v products results =>
  | .fmaAlternating op order p v =>  -- VFMADDSUB VFMSUBADD
  | .fmaPacked op order p v => v.run p (order.apply op p)  -- VFMADD VFMSUB VFNMADD VFNMSUB
  | .fmaScalar op order p v =>
  | .horizontal op p v =>  -- HADDPS HSUBPD and so on
  | .packed op p v => v.run p (op.apply p)
  | .scalar op p v => v.run p.precision (op.apply p.precision)
  | .sqrtPacked p v => v.run p (squareRoot p)
  | .sqrtScalar p v => v.run p.precision (squareRoot p.precision)
  | .vcomx kind p left right => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Floating-point arithmetic and comparison on vector registers. -/
/-- A NaN in lane `i` of `sums` may be any NaN of the same 128 bits of `terms`. -/
/-- Add the product of element `i` of two pairs. -/
/-- Compare the lanes of the low `n` bits. -/
/-- Each lane becomes the sum of itself and the lane at distance `d`, the lower one first. -/
/-- Every product and sum is rounded, and each stage can fault. SDM 1 12.8.4. -/
/-- One lanewise operation that reports its own exceptions. -/
@[expose] public section
def addPartners (t : FloatFormat) (d : Nat) (x : Bits n) : Sem (Bits n) :=
def addProduct (format : Format16) (a b : Bits 32) (i : Nat) (sum : Bits 32) : Bits 32 :=
def anyNan (t : FloatFormat) (terms : List (Bits n)) (sums : Bits n) (i : Nat) :
def compareLowest (kind : CompareKind) (p : Precision) (left : VReg) (right : ScalarSource) :
def compareToMask (q : FloatPredicate) (p : Precision) (encoded : Rounding)
def innerProduct (t : FloatFormat) (x y : Bits n) : Sem (Bits n) := do
def reportStage (t : FloatFormat) (f : Mxcsr → Bits t.width → Bits t.width → FloatResult t.width)
def SimdFloat.run : SimdFloat → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Convert
public import X86.Arith.Shuffle
public import X86.Insn.Simd.FloatEnv
public import X86.Insn.Simd.SimdInt
variable {n : Nat}

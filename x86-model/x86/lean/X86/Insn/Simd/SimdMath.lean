


















      (FloatBinaryOp.scalef.lane .bfloat16)
      (m.flushToZero && !m.masked.get .underflow && (← quirk .reduceAlwaysFlushes))
      (← op.laneOf x [0] v.rounding p.precision)
      f c old x (if Ieee.isInfinity Ieee.bfloat16 y then Ieee.defaultNan Ieee.bfloat16 else y)
      f Mxcsr.initial old x (belowNormal Ieee.bfloat16 y)
      fun c _ => Ieee.binary Ieee.bfloat16 c (timesPower Ieee.bfloat16)
      pure (losingUnderflow p (FloatBinaryOp.scalef.lane p))
      twoToFour p.format (x.lane p.format.width i)
      when m.flushToZero (maybe (raiseSimdExceptions [.inexact] encoded.neverFaulting))
    (v.operands FloatSource.source .b16).runBfloat16 .bf16DenormalScaled f fun _ old x y =>
    (v.operands FloatSource.source .b16).runBfloat16 .bf16InfinityInvalid f fun c old x y =>
    (v.operands FloatSource.source .b16).runBfloat16 .bf16ScaleKeepsNan
    classify p s dst classes (← readSource s s.bits src)
    classify p.precision s dst classes (← readScalar s src.source)
    else pure (FloatBinaryOp.scalef.lane p)
    FloatBinaryOp → Sem (LaneFn p)
    i <ᵇ n / t.width && inClasses t classes (Ieee.unpack t c (x.lane t.width i))
    Ieee.pack t (Bits.msb x) (Ieee.smallestNormal t / 2)
    if ← showsIf .scaleLosesUnderflow (m.denormalsAreZero && p.lane != .b16 && near) then do
    let f := (FloatUnaryOp.getmant interval sign negatives).lane .bfloat16 false
    let f := (FloatUnaryOp.reduce grid).lane .bfloat16 false
    let m := (← regs).mxcsr
    let m := (← regs).mxcsr
    let near := (← activeAmong lanes v.shape.masking).any fun i =>
    let s : Shape := ⟨.evex, .v128, p.precision.lane, merging mask⟩
    let s : Shape := ⟨.evex, length, p.lane, merging mask⟩
    let unmasked := ![FloatException.invalid, .zeroDivide].all (← regs).mxcsr.masked.get
    let x := v.operands FloatScalar.source p.precision.lane
    let x := v.operands FloatSource.source p.lane
    let x ← readVec v.shape.bits v.left
    op.runScalar (.fine p.precision) (v.operands VecMem.source p.precision.lane)
    pure (if ← showsIf .fixupNeverFaults unmasked then encoded.neverFaulting else encoded)
    usuallyIf .reduceKeepsDenormal true
    x.runLanes (← op.reporting v.rounding) p (← op.laneOf x x.shape.lanes v.rounding p)
    x.runLowest (← op.reporting v.rounding) (·.left) p.precision
  else x
  fun c _ _ x => op.apply p.format (if asMasked then c.allMasked else c) x
  fun c old x y => op.apply p.format c old x y
  if Ieee.subnormal t (Ieee.unpack t Mxcsr.initial x) then
  if twoToFour t x && whole != power && whole == .finite true (2 ^ (t.exponent + 1) * Ieee.one t)
  let c := p.control (← regs).mxcsr
  let power := Ieee.unpack t c y
  let t := p.format
  let t := p.format
  let whole := Ieee.roundToMultiple .down (Ieee.one t) power
  let x := (← readVec 128 v.left).splice 0 (← readScalar v.shape v.right)
  then ⟨Ieee.pack t (Bits.msb x) 0, []⟩ else f c old x y
  v.runWhole fun _ x => do estimateLanes op a (← activeLanes v.shape) x
  writeBits s dst fun i =>
  writeScalar v.shape v.dst (← estimateLanes op a [0] x)
  x.field t.fraction t.exponent == 2 ^ (t.exponent - 1)
  | .binaryPacked op p v => op.runPacked v p
  | .binaryScalar op p v => do
  | .estimatePacked op v => op.runPacked .coarse (v.operands Empty.elim .b32)  -- RCPPS RSQRTPS
  | .estimateScalar op v => op.runScalar .coarse (v.operands Empty.elim .b32)  -- RCPSS RSQRTSS
  | .fineEstimatePacked op p v => op.runPacked (.fine p) (v.operands id p.lane)
  | .fineEstimateScalar op p v =>
  | .fixupimm _ => do
  | .fpclassPacked p length mask dst src classes => do
  | .fpclassScalar p mask dst src classes => do
  | .getmant interval sign negatives, .bfloat16 =>
  | .reduce _ => do
  | .reduce grid, .bfloat16 =>
  | .round _ | .getexp | .getmant _ _ _ => pure false
  | .scalef => do
  | .scalef | .range _ _ | .minmax _ _ _ => pure encoded
  | .scalef, .bfloat16 =>
  | .unaryPacked op p v => op.runPacked v p
  | .unaryScalar op p v => do v.run p.precision (op.lane p.precision (← op.asMasked))
  | op => pure (op.lane p)
  | op, p => do
  | op, p => do v.run p (op.lane p (← op.asMasked))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Rounding, scaling, decomposition, selection, classification and estimates of floats. -/
/-- A power just above -512, or -4096 for doubles, scales a number from 2 to 4 to a quiet zero. -/
/-- Any denormal becomes half the smallest normal number. -/
/-- Whether the value of a lane is computed as if all exceptions were masked. -/
@[expose] public section
def belowNormal (t : FloatFormat) (x : Bits t.width) : Bits t.width :=
def classify (p : Precision) (s : Shape) (dst : KReg) (classes : Byte) (x : Bits n) : Sem Unit := do
def EstimateOp.runPacked (op : EstimateOp) (a : Accuracy) (v : Operands) : Sem Unit :=
def EstimateOp.runScalar (op : EstimateOp) (a : Accuracy) (v : Operands) : Sem Unit := do
def FloatBinaryOp.lane (op : FloatBinaryOp) (p : Precision) : LaneFn p :=
def FloatBinaryOp.laneOf (v : Operands) (lanes : List Nat) (encoded : Rounding) (p : Precision) :
def FloatBinaryOp.reporting (encoded : Rounding) : FloatBinaryOp → Sem Rounding
def FloatBinaryOp.runPacked (v : Packed FloatSource) : FloatBinaryOp → Precision → Sem Unit
def FloatUnaryOp.asMasked : FloatUnaryOp → Sem Bool
def FloatUnaryOp.lane (op : FloatUnaryOp) (p : Precision) (asMasked : Bool) : LaneFn p :=
def FloatUnaryOp.runPacked (v : Unary FloatSource) : FloatUnaryOp → Precision → Sem Unit
def losingUnderflow (p : Precision) (f : LaneFn p) : LaneFn p := fun c old x y =>
def SimdMath.run : SimdMath → Sem Unit
def twoToFour (t : FloatFormat) (x : Bits t.width) : Bool :=
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.FloatLane
public import X86.Insn.Simd.Estimate
variable {n : Nat}

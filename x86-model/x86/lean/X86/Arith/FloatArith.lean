





















    FloatResult t.width :=
  Ieee.ternary t c (fun a b z => op.exact t c.mode a b z) x y term
  if truncated.raised.contains .underflow then truncated else f c old x y
  let first := op.byReal c (old.lane 16 i) (x.lane 16 i) (y.lane 16 0)
  let parts := [0, 1].map (op.part (Precision.half.control c) old x y)
  let r := q.bit p.format c x y
  let second := step.apply Ieee.half c (x.lane 16 (1 - i)) (y.lane 16 1) first.value
  let step := if i == op.subtractingPart then FmaOp.fnmadd else FmaOp.fmadd
  let truncated := f { c with mode := .towardZero } old x y
  Mxcsr → (old left right : Bits p.format.width) → FloatResult p.format.width
  | .add => fun c _ => Ieee.binary p.format c (Ieee.add c.mode)
  | .bfloat16 => .sae
  | .bfloat16 => Mxcsr.flushing
  | .div => fun c _ => Ieee.binary p.format c (Ieee.div p.format)
  | .fmadd => Ieee.mulAdd t mode a b term
  | .fmaddsub => if i % 2 == 0 then .fmsub else .fmadd
  | .fmsub => Ieee.mulAdd t mode a b (Ieee.negate term)
  | .fmsubadd => if i % 2 == 0 then .fmadd else .fmsub
  | .fnmadd => Ieee.mulAdd t mode (Ieee.negate a) b term
  | .fnmsub => Ieee.mulAdd t mode (Ieee.negate a) b (Ieee.negate term)
  | .hadd => .add
  | .half => { m with denormalsAreZero := false, flushToZero := false }
  | .half | .single | .double => encoded
  | .hsub => .sub
  | .max => fun c _ => pickFloat .greater p.format c
  | .min => fun c _ => pickFloat .less p.format c
  | .mul => fun c _ => Ieee.binary p.format c (Ieee.mul p.format)
  | .mxcsr => .masked
  | .mxcsr => m
  | .o132 => fun c dst left right => op.apply p.format c dst right left
  | .o213 => fun c dst left right => op.apply p.format c left dst right
  | .o231 => fun c dst left right => op.apply p.format c left right dst
  | .sae | .masked => m.allMasked
  | .single | .double => m
  | .static mode => { m.allMasked with mode := mode }
  | .sub => fun c _ => Ieee.binary p.format c (Ieee.sub c.mode)
  | .vfcmulc | .vfcmaddc => 1
  | .vfmaddc | .vfcmaddc => FmaOp.fmadd.apply Ieee.half c x y old
  | .vfmulc | .vfcmulc => FloatOp.mul.apply .half c old x y
  | .vfmulc | .vfmaddc => 0
  | rounding => rounding
  ⟨Bits.ofList 32 (parts.map (·.value)), parts.flatMap (·.raised)⟩
  ⟨r.value.sext p.format.width, r.raised⟩
  ⟨second.value, first.raised ++ second.raised⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Floating-point arithmetic on one lane, under the controls in MXCSR. -/
/-- A complex number is two 16-bit floats in a 32-bit lane. -/
/-- Flush a result that is tiny before rounding. -/
/-- Half precision ignores the two denormal switches, and bfloat16 all of MXCSR. -/
/-- MXCSR as one instruction sees it. -/
/-- One lane of the result from the same lane of the old destination and the two sources. -/
/-- The first of two rounded steps multiplies by the real part of the right source. -/
/-- The order of the operands decides which NaN wins. SDM 1 14.5.2. -/
/-- The part of the result from which the second step subtracts. -/
@[expose] public section
abbrev LaneFn (p : Precision) :=
def AlternatingOp.inLane (i : Nat) : AlternatingOp → FmaOp
def ComplexOp.apply (op : ComplexOp) : LaneFn .single := fun c old x y =>
def ComplexOp.byReal (c : Mxcsr) (old x y : Bits 16) : ComplexOp → FloatResult 16
def ComplexOp.part (op : ComplexOp) (c : Mxcsr) (old x y : Bits 32) (i : Nat) : FloatResult 16 :=
def ComplexOp.subtractingPart : ComplexOp → Nat
def FloatOp.apply (p : Precision) : FloatOp → LaneFn p
def FloatPredicate.apply (q : FloatPredicate) (p : Precision) : LaneFn p := fun c _ x y =>
def flushedEarly (f : LaneFn .bfloat16) : LaneFn .bfloat16 := fun c old x y =>
def FmaOp.apply (op : FmaOp) (t : FloatFormat) (c : Mxcsr) (x y term : Bits t.width) :
def FmaOp.exact (t : FloatFormat) (mode : RoundMode) (a b term : FloatValue) : FmaOp → ExactResult
def FmaOrder.apply (op : FmaOp) (p : Precision) : FmaOrder → LaneFn p
def HorizontalOp.op : HorizontalOp → FloatOp
def Precision.control (m : Mxcsr) : Precision → Mxcsr
def Precision.rounding (encoded : Rounding) : Precision → Rounding
def Rounding.apply (m : Mxcsr) : Rounding → Mxcsr
def Rounding.neverFaulting : Rounding → Rounding
def squareRoot (p : Precision) : LaneFn p := fun c _ _ => Ieee.unary p.format c (Ieee.sqrt p.format)
end X86.Insn
module
namespace X86.Insn
public import X86.Arith.FloatCompare

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatCompare

/-! Floating-point arithmetic on one lane, under the controls in MXCSR. -/

@[expose] public section
namespace X86.Insn

/-- MXCSR as one instruction sees it. -/
def Rounding.apply (m : Mxcsr) : Rounding → Mxcsr
  | .mxcsr => m
  | .sae | .masked => m.allMasked
  | .static mode => { m.allMasked with mode := mode }

def Rounding.neverFaulting : Rounding → Rounding
  | .mxcsr => .masked
  | rounding => rounding

/-- Half precision ignores the two denormal switches, and bfloat16 all of MXCSR. -/
def Precision.control (m : Mxcsr) : Precision → Mxcsr
  | .half => { m with denormalsAreZero := false, flushToZero := false }
  | .bfloat16 => Mxcsr.flushing
  | .single | .double => m

def Precision.rounding (encoded : Rounding) : Precision → Rounding
  | .bfloat16 => .sae
  | .half | .single | .double => encoded

/-- One lane of the result from the same lane of the old destination and the two sources. -/
abbrev LaneFn (p : Precision) :=
  Mxcsr → (old left right : Bits p.format.width) → FloatResult p.format.width

/-- Flush a result that is tiny before rounding. -/
def flushedEarly (f : LaneFn .bfloat16) : LaneFn .bfloat16 := fun c old x y =>
  let truncated := f { c with mode := .towardZero } old x y
  if truncated.raised.contains .underflow then truncated else f c old x y

def FloatOp.apply (p : Precision) : FloatOp → LaneFn p
  | .add => fun c _ => Ieee.binary p.format c (Ieee.add c.mode)
  | .sub => fun c _ => Ieee.binary p.format c (Ieee.sub c.mode)
  | .mul => fun c _ => Ieee.binary p.format c (Ieee.mul p.format)
  | .div => fun c _ => Ieee.binary p.format c (Ieee.div p.format)
  | .min => fun c _ => pickFloat .less p.format c
  | .max => fun c _ => pickFloat .greater p.format c

def squareRoot (p : Precision) : LaneFn p := fun c _ _ => Ieee.unary p.format c (Ieee.sqrt p.format)


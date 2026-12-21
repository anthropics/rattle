-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatLane
public import X86.Insn.Simd.Estimate

/-! Rounding, scaling, decomposition, selection, classification and estimates of floats. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- Whether the value of a lane is computed as if all exceptions were masked. -/
def FloatUnaryOp.asMasked : FloatUnaryOp → Sem Bool
  | .reduce _ => do
    let m := (← regs).mxcsr
    usuallyIf .reduceKeepsDenormal true
      (m.flushToZero && !m.masked.get .underflow && (← quirk .reduceAlwaysFlushes))
  | .round _ | .getexp | .getmant _ _ _ => pure false

def FloatUnaryOp.lane (op : FloatUnaryOp) (p : Precision) (asMasked : Bool) : LaneFn p :=
  fun c _ _ x => op.apply p.format (if asMasked then c.allMasked else c) x

def FloatBinaryOp.lane (op : FloatBinaryOp) (p : Precision) : LaneFn p :=
  fun c old x y => op.apply p.format c old x y

def twoToFour (t : FloatFormat) (x : Bits t.width) : Bool :=
  x.field t.fraction t.exponent == 2 ^ (t.exponent - 1)

/-- A power just above -512, or -4096 for doubles, scales a number from 2 to 4 to a quiet zero. -/
def losingUnderflow (p : Precision) (f : LaneFn p) : LaneFn p := fun c old x y =>
  let t := p.format
  let power := Ieee.unpack t c y
  let whole := Ieee.roundToMultiple .down (Ieee.one t) power
  if twoToFour t x && whole != power && whole == .finite true (2 ^ (t.exponent + 1) * Ieee.one t)
  then ⟨Ieee.pack t (Bits.msb x) 0, []⟩ else f c old x y

def FloatBinaryOp.laneOf (v : Operands) (lanes : List Nat) (encoded : Rounding) (p : Precision) :
    FloatBinaryOp → Sem (LaneFn p)
  | .scalef => do
    let m := (← regs).mxcsr
    let x ← readVec v.shape.bits v.left
    let near := (← activeAmong lanes v.shape.masking).any fun i =>
      twoToFour p.format (x.lane p.format.width i)
    if ← showsIf .scaleLosesUnderflow (m.denormalsAreZero && p.lane != .b16 && near) then do
      when m.flushToZero (maybe (raiseSimdExceptions [.inexact] encoded.neverFaulting))
      pure (losingUnderflow p (FloatBinaryOp.scalef.lane p))
    else pure (FloatBinaryOp.scalef.lane p)
  | op => pure (op.lane p)

def FloatBinaryOp.reporting (encoded : Rounding) : FloatBinaryOp → Sem Rounding
  | .fixupimm _ => do
    let unmasked := ![FloatException.invalid, .zeroDivide].all (← regs).mxcsr.masked.get
    pure (if ← showsIf .fixupNeverFaults unmasked then encoded.neverFaulting else encoded)
  | .scalef | .range _ _ | .minmax _ _ _ => pure encoded

/-- Any denormal becomes half the smallest normal number. -/

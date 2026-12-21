-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatCompare

/-! Rounding, decomposition, selection and classification of one lane. -/

@[expose] public section
namespace X86.Insn
open Ieee

variable (t : FloatFormat) (c : Mxcsr)

/-- The number nearest to `a / b`. -/
def nearest (negative : Bool) (a b : Nat) : Bits t.width :=
  (round t Mxcsr.initial negative (a * one t) b).value

/-! ## Rounding to a grid -/

def RoundGrid.control (g : RoundGrid) (c : Mxcsr) : Mxcsr := { c with mode := g.mode.getD c.mode }

def RoundGrid.step (g : RoundGrid) (t : FloatFormat) : Nat := one t / 2 ^ g.places.toNat

def Inexact.ignored : Inexact → List FloatException
  | .reported => []
  | .suppressed => [.inexact]

/-- Only half precision has a denormal on the grid, so only it can underflow. -/
def roundToGrid (step : Nat) (x : Bits t.width) : FloatResult t.width :=
  let before := unpack t c x
  let after := roundToMultiple c.mode step before
  let lost := !isNan before && compare before after != .equal
  let r := operate t c [x] (exactly after)
  ⟨r.value, r.raised ++ raisedIf (lost && subnormal t after) .underflow ++ raisedIf lost .inexact⟩

def remainderOnGrid (mode : RoundMode) (step : Nat) : FloatValue → ExactResult
  | .infinity _ => .ratio false 0 1
  | v => sub mode v (roundToMultiple mode step v)

/-! ## Exponent and significand -/

def exponentOf : FloatValue → ExactResult
  | .finite _ u => if u == 0 then .infinite true else logB t u
  | _ => .infinite false

/-- Is the significand of `u` units, in [1, 2), halved to lie in the interval? -/
def Interval.halves (u : Nat) : Interval → Bool
  | .oneToTwo => false
  | .halfToTwo => (Nat.log2 u + Nat.log2 (one t)) % 2 == 1
  | .halfToOne => true
  | .aroundOne => 3 * 2 ^ Nat.log2 u ≤ᵇ 2 * u

def SignKept.apply (negative : Bool) : SignKept → Bool
  | .kept => negative
  | .cleared => false

def Negatives.rejects (negative : Bool) : Negatives → Bool
  | .allowed => false
  | .invalid => negative

def significandOf (interval : Interval) (sign : SignKept) (negatives : Negatives) :
    FloatValue → ExactResult
  | .finite s u =>
    let shift := if interval.halves t u then Nat.log2 u + 1 else Nat.log2 u
    if u == 0 then .ratio (sign.apply s) (one t) 1
    else if negatives.rejects s then .invalid
    else .ratio (sign.apply s) (u * one t) (2 ^ shift)
  | .infinity s => if negatives.rejects s then .invalid else .ratio (sign.apply s) (one t) 1
  | .nan _ => .invalid

def FloatUnaryOp.apply (x : Bits t.width) : FloatUnaryOp → FloatResult t.width
  | .round g =>
    (roundToGrid t (g.control c) (g.step t) x).without (.denormal :: g.inexact.ignored)
  | .reduce g =>
    (unary t (g.control c) (remainderOnGrid (g.control c).mode (g.step t)) x).without
      (.denormal :: .underflow :: g.inexact.ignored)
  | .getexp => unary t c (exponentOf t) x
  | .getmant interval sign negatives => unary t c (significandOf t interval sign negatives) x

/-! ## Scaling -/

/-- `a * 2 ^ ⌊b⌋`. A power beyond the range of the format rounds like the cap put on it. -/
def timesPower (a : FloatValue) : FloatValue → ExactResult
  | .finite s v =>
    let power := 2 ^ min (roundDiv .down s v (one t)) (2 ^ t.exponent + t.fraction)
    if s then scale 1 power (exactly a) else scale power 1 (exactly a)
  | .infinity false => mul t a (.infinity false)
  | _ => mul t a (.finite false 0)

/-- An infinite power overrides a quiet NaN, and a denormal power is not reported. -/
def scaleByPower (x y : Bits t.width) : FloatResult t.width :=
  match unpack t c x, unpack t c y with

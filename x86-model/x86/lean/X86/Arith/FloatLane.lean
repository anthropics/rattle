


































      (.denormal :: .underflow :: g.inexact.ignored)
     CompareKind.quiet.raises t (unpack t c x) (unpack t c y)⟩
     raisedIf (subnormal t a || subnormal t b) .denormal⟩
    (roundToGrid t (g.control c) (g.step t) x).without (.denormal :: g.inexact.ignored)
    (unary t (g.control c) (remainderOnGrid (g.control c).mode (g.step t)) x).without
    else (7, [])
    else (u <ᵇ smallestNormal t && Bits.bit classes 5) || (s && Bits.bit classes 6)
    else .ratio (sign.apply s) (u * one t) (2 ^ shift)
    else if negatives.rejects s then .invalid
    else if s then (6, [(6, .invalid)])
    else if u == one t then (3, [(2, .zeroDivide), (3, .invalid)])
    FloatValue → ExactResult
    if s then scale 1 power (exactly a) else scale power 1 (exactly a)
    if u == 0 then (2, [(0, .zeroDivide), (1, .invalid)])
    if u == 0 then .ratio (sign.apply s) (one t) 1
    if u == 0 then Bits.bit classes (if s then 2 else 1)
    let power := 2 ^ min (roundDiv .down s v (one t)) (2 ^ t.exponent + t.fraction)
    let shift := if interval.halves t u then Nat.log2 u + 1 else Nat.log2 u
    ⟨minOrMaxNumber t c op sign (rule.replace t c x y) (rule.replace t c y x),
    ⟨sign.apply x (op.select (asRead t c x) (asRead t c y)),
   (entry.2.filter fun e => Bits.bit raises e.1).map fun e => e.2⟩
   nearest t false 90 1, nearest t false 157079632679489661923 (10 ^ 20),
   pack t false (infinity - 1), pack t true (infinity - 1)]
   pack t true 0, pack t false 0, nearest t true 1 1, nearest t false 1 1, nearest t false 1 2,
   pack t true infinity, pack t false infinity, pack t (Bits.msb x) infinity,
  (round t Mxcsr.initial negative (a * one t) b).value
  [old, x, quiet t (x ||| pack t false infinity), defaultNan t,
  let after := roundToMultiple c.mode step before
  let before := unpack t c x
  let entry := fixupClass t (unpack t c x)
  let infinity := infinityCode t
  let lost := !isNan before && compare before after != .equal
  let ordered := op.rank x ≤ᵇ op.rank y
  let r := operate t c [x] (exactly after)
  match op with
  match unpack t c x, unpack t c y with
  match unpack t c x, unpack t c y with
  match unpack t c x, unpack t c y with
  | .allowed => false
  | .aroundOne => 3 * 2 ^ Nat.log2 u ≤ᵇ 2 * u
  | .cleared => false
  | .finite _ u => if u == 0 then .infinite true else logB t u
  | .finite s u =>
  | .finite s u =>
  | .finite s u =>
  | .finite s v =>
  | .fixupimm raises => fixUp t c raises old x y
  | .getexp => unary t c (exponentOf t) x
  | .getmant interval sign negatives => unary t c (significandOf t interval sign negatives) x
  | .halfToOne => true
  | .halfToTwo => (Nat.log2 u + Nat.log2 (one t)) % 2 == 1
  | .infinity _ => .ratio false 0 1
  | .infinity false => (5, [(7, .invalid)])
  | .infinity false => mul t a (.infinity false)
  | .infinity s => Bits.bit classes (if s then 4 else 3)
  | .infinity s => if negatives.rejects s then .invalid else .ratio (sign.apply s) (one t) 1
  | .infinity true => (4, [(5, .invalid)])
  | .invalid => negative
  | .kept => negative
  | .left => Bits.setBit chosen (n - 1) (Bits.msb first)
  | .max | .maxAbs => if ordered then y else x
  | .min | .max => Bits.toNat (if Bits.msb x then ~~~x else Bits.setBit x (n - 1) true)
  | .min | .minAbs => if ordered then x else y
  | .minAbs | .maxAbs => 2 * Bits.field x 0 (n - 1) + (if Bits.msb x then 0 else 1)
  | .minmax op sign rule =>
  | .nan => x
  | .nan _ => .invalid
  | .nan _, _ => quiet t x
  | .nan false => (0, [])
  | .nan false, .infinity s => ⟨pack t false (if s then 0 else infinityCode t), []⟩
  | .nan false, .nan true => quiet t y
  | .nan false, _ => ⟨sign.apply x (asRead t c y), []⟩
  | .nan signaling => Bits.bit classes (if signaling then 7 else 0)
  | .nan true => (1, [(4, .invalid)])
  | .nan true, _ => ⟨quiet t x, [.invalid]⟩
  | .negative => Bits.setBit chosen (n - 1) true
  | .number => if isNan (unpack t c x) && !isNan (unpack t c other) then other else x
  | .oneToTwo => false
  | .positive => Bits.setBit chosen (n - 1) false
  | .range op sign => selectInRange t c op sign x y
  | .reduce g =>
  | .reported => []
  | .round g =>
  | .scalef => scaleByPower t c x y
  | .selected => chosen
  | .suppressed => [.inexact]
  | _ => .infinite false
  | _ => mul t a (.finite false 0)
  | _, .nan _ => operate t c [x, y] .invalid
  | _, .nan _ => quiet t y
  | _, .nan false => ⟨sign.apply x (asRead t c x), []⟩
  | _, .nan true => ⟨quiet t y, [.invalid]⟩
  | _, _ => sign.apply x (op.select (asRead t c x) (asRead t c y))
  | a, b =>
  | a, b => operate t c [x] (timesPower t a b)
  | v => sub mode v (roundToMultiple mode step v)
  ⟨(fixupResults t old (asRead t c x)).getD (Bits.field table (4 * entry.1) 4) old,
  ⟨r.value, r.raised ++ raisedIf (lost && subnormal t after) .underflow ++ raisedIf lost .inexact⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Exponent and significand -/
/-! ## Range -/
/-! ## Rounding to a grid -/
/-! ## Scaling -/
/-! Fix-up. SDM 2C VFIXUPIMMPD. -/
/-! Rounding, decomposition, selection and classification of one lane. -/
/-- `a * 2 ^ ⌊b⌋`. A power beyond the range of the format rounds like the cap put on it. -/
/-- A quiet NaN loses to a number. -/
/-- A signaling NaN wins over a quiet one, and a NaN keeps its sign. AVX10.2 11.2. -/
/-- A total order on numbers. Ties of value or of magnitude put the negative one first. -/
/-- An infinite power overrides a quiet NaN, and a denormal power is not reported. -/
/-- Is the number in one of the classes? SDM 2C VFPCLASSPD. -/
/-- Is the significand of `u` units, in [1, 2), halved to lie in the interval? -/
/-- Only half precision has a denormal on the grid, so only it can underflow. -/
/-- The number nearest to `a / b`. -/
/-- The operands that compete: a NaN that loses is replaced by the number. -/
/-- The position of a number's entry in the table, and the exception each bit of the constant
/-- The results an entry can name. The long ratio is π/2. -/
@[expose] public section
def exponentOf : FloatValue → ExactResult
def fixUp (raises : Byte) (old x table : Bits t.width) : FloatResult t.width :=
def fixupClass : FloatValue → Nat × List (Nat × FloatException)
def fixupResults (old x : Bits t.width) : List (Bits t.width) :=
def FloatBinaryOp.apply (old x y : Bits t.width) : FloatBinaryOp → FloatResult t.width
def FloatUnaryOp.apply (x : Bits t.width) : FloatUnaryOp → FloatResult t.width
def inClasses (classes : Byte) : FloatValue → Bool
def Inexact.ignored : Inexact → List FloatException
def Interval.halves (u : Nat) : Interval → Bool
def minOrMaxNumber (op : RangeOp) (sign : RangeSign) (x y : Bits t.width) : Bits t.width :=
def NanRule.replace (x other : Bits t.width) : NanRule → Bits t.width
def nearest (negative : Bool) (a b : Nat) : Bits t.width :=
def Negatives.rejects (negative : Bool) : Negatives → Bool
def RangeOp.rank {n : Nat} (x : Bits n) : RangeOp → Nat
def RangeOp.select {n : Nat} (op : RangeOp) (x y : Bits n) : Bits n :=
def RangeSign.apply {n : Nat} (first chosen : Bits n) : RangeSign → Bits n
def remainderOnGrid (mode : RoundMode) (step : Nat) : FloatValue → ExactResult
def RoundGrid.control (g : RoundGrid) (c : Mxcsr) : Mxcsr := { c with mode := g.mode.getD c.mode }
def RoundGrid.step (g : RoundGrid) (t : FloatFormat) : Nat := one t / 2 ^ g.places.toNat
def roundToGrid (step : Nat) (x : Bits t.width) : FloatResult t.width :=
def scaleByPower (x y : Bits t.width) : FloatResult t.width :=
def selectInRange (op : RangeOp) (sign : RangeSign) (x y : Bits t.width) : FloatResult t.width :=
def significandOf (interval : Interval) (sign : SignKept) (negatives : Negatives) :
def SignKept.apply (negative : Bool) : SignKept → Bool
def timesPower (a : FloatValue) : FloatValue → ExactResult
enables for it. -/
end X86.Insn
module
namespace X86.Insn
open Ieee
public import X86.Arith.FloatCompare
variable (t : FloatFormat) (c : Mxcsr)

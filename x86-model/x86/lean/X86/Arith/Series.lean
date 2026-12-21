-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Extended

/-! Transcendental functions, to a relative error near 2 ^ -120. Sums are in fixed point. -/

@[expose] public section
namespace X86.Insn
namespace Series
open Extended (one)

/-- The number one, in fixed point. -/
def unit : Nat := 2 ^ 160

/-- The series that starts at one and whose term `k + 1` is term `k` times `± x * p k / q k`. -/
def sum (negative : Bool) (x : Nat) (p q : Nat → Nat) : Nat :=
  let step := fun k rest =>
    let term := x * rest * p k / (unit * q k)
    if negative then unit - term else unit + term
  (List.range 128).foldr step unit

/-- `artanh z / z`, for `z = a / b` up to a third. -/
def artanhOver (a b : Nat) : Nat :=
  sum false (a * a * unit / (b * b)) (fun k => 2 * k + 1) (fun k => 2 * k + 3)

/-- `arctan z * (1 + z ^ 2) / z`, for `z = a / b` up to one. -/
def arctanOver (a b : Nat) : Nat :=
  sum false (a * a * unit / (a * a + b * b)) (fun k => 2 * k + 2) (fun k => 2 * k + 3)

def ln2 : Nat := 2 * artanhOver 1 3 / 3

def ln10 : Nat := 3 * ln2 + 2 * artanhOver 1 9 / 9

def pi : Nat := 2 * arctanOver 1 1

/-- `y * log2 (a / b)`. -/
def timesLog2 (y : FloatValue) (a b : Nat) : ExactResult :=
  let high := max a b
  let whole := Nat.log2 (high / min a b)
  let low := min a b * 2 ^ whole
  let top := whole * ln2 * (high + low) + 2 * (high - low) * artanhOver (high - low) (high + low)
  Ieee.scale one (ln2 * (high + low)) (Ieee.mul Extended.format y (.finite (a <ᵇ b) top))

def fyl2x : (x y : FloatValue) → ExactResult
  | .finite s u, y =>
    if u == 0 then Ieee.div Extended.format y (.finite true 0)
    else if s then .invalid
    else timesLog2 y u one
  | .infinity false, y => Ieee.mul Extended.format y (.infinity false)
  | _, _ => .invalid

def fyl2xp1 : (x y : FloatValue) → ExactResult
  | .finite s u, y =>
    if u == 0 then Ieee.mul Extended.format y (.finite s 0)
    else timesLog2 y (if s then one - u else one + u) one
  | _, _ => .invalid

def f2xm1 : FloatValue → ExactResult
  | .finite s u =>
    if u == one then .ratio s one (1 + s.toNat)
    else .ratio s (u * ln2 * sum s (u * ln2 / one) (fun _ => 1) (fun k => k + 2)) (unit * unit)
  | _ => .invalid

/-- The angle of the point with coordinates `± x` and `± y`. -/
def angle (left below : Bool) (x y : Nat) : ExactResult :=
  let norm := max 1 (x * x + y * y)
  let small := x * y * arctanOver (min x y) (max x y)
  let acute := if y ≤ᵇ x then small else pi * norm / 2 - small
  .ratio below ((if left then pi * norm - acute else acute) * one) (norm * unit)

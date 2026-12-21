


























      (r * sum true square (fun _ => 1) fun k => (2 * k + 2) * (2 * k + 3))
      some (.ratio s (n * place) (8 * shift))
    .finite (flipped != (x <ᵇ q * rightAngle))
    .finite flipped (one * sum true square (fun _ => 1) fun k => (2 * k + 1) * (2 * k + 2))
    else .ratio s (u * ln2 * sum s (u * ln2 / one) (fun _ => 1) (fun k => k + 2)) (unit * unit)
    else if s then .invalid
    else none
    else timesLog2 y (if s then one - u else one + u) one
    else timesLog2 y u one
    ExactResult → Option ExactResult
    if a != 0 && bounded mode s bound x (b * place) n && tight then
    if negative then unit - term else unit + term
    if u == 0 then Ieee.div Extended.format y (.finite true 0)
    if u == 0 then Ieee.mul Extended.format y (.finite s 0)
    if u == one then .ratio s one (1 + s.toNat)
    let n := 2 * Int.toNat (Int.ofNat quarter + step) + 1
    let place := 2 ^ Ieee.excess Extended.format (a * shift) b
    let quarter := (4 * a * shift - (Ieee.away s mode).toNat) / (b * place)
    let shift := 2 ^ (Nat.log2 b + 64)
    let term := x * rest * p k / (unit * q k)
    let tight := slack.all (close x (b * place) (2 * quarter + 1) n)
    let x := 8 * a * shift
  (List.range 128).foldr step unit
  .ratio below ((if left then pi * norm - acute else acute) * one) (norm * unit)
  20 * min rounded (Extended.distance (n * eighth) x + 7 * eighth) <ᵇ bound * 8 * eighth
  else
  Ieee.scale one (ln2 * (high + low)) (Ieee.mul Extended.format y (.finite (a <ᵇ b) top))
  if (q + turns) % 2 == 1 then
  if x % (8 * eighth) == 0 then gap == 0 && n ≤ᵇ best else 2 ^ 68 * gap <ᵇ slack * x
  let acute := if y ≤ᵇ x then small else pi * norm / 2 - small
  let flipped := 2 ≤ᵇ (q + turns) % 4
  let gap := Extended.distance (n * eighth) x - eighth
  let grid := 2 ^ Ieee.excess Extended.format n 1
  let high := max a b
  let low := min a b * 2 ^ whole
  let norm := max 1 (x * x + y * y)
  let q := Ieee.roundDiv .nearest false x rightAngle
  let r := Extended.distance x (q * rightAngle)
  let rounded := Extended.distance (Ieee.roundDiv mode negative n grid * grid * eighth) x
  let small := x * y * arctanOver (min x y) (max x y)
  let square := r * r * unit / (one * one) + 24 * min r 1
  let step := fun k rest =>
  let top := whole * ln2 * (high + low) + 2 * (high - low) * artanhOver (high - low) (high + low)
  let whole := Nat.log2 (high / min a b)
  sum false (a * a * unit / (a * a + b * b)) (fun k => 2 * k + 2) (fun k => 2 * k + 3)
  sum false (a * a * unit / (b * b)) (fun k => 2 * k + 1) (fun k => 2 * k + 3)
  | .finite _ u => Ieee.scale 1 unit (Ieee.exactly (sine 1 u))
  | .finite s _, .infinity t => angle s t 0 1
  | .finite s u =>
  | .finite s u => Ieee.div Extended.format (signed s (sine 0 u)) (sine 1 u)
  | .finite s u => Ieee.scale 1 unit (Ieee.exactly (signed s (sine 0 u)))
  | .finite s u, y =>
  | .finite s u, y =>
  | .finite s x, .finite t y => angle s t x y
  | .infinity false, y => Ieee.mul Extended.format y (.infinity false)
  | .infinity s, .finite t _ => angle s t 1 0
  | .infinity s, .infinity t => angle s t 1 1
  | .ratio s a b =>
  | _ => .invalid
  | _ => .invalid
  | _ => .invalid
  | _ => .invalid
  | _ => none
  | _, _ => .invalid
  | _, _ => .invalid
  | _, _ => .invalid
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Below, `x` is the exact magnitude and `eighth` an eighth of a unit in its last place. -/
/-! Transcendental functions, to a relative error near 2 ^ -120. Sums are in fixed point. -/
/-- `arctan z * (1 + z ^ 2) / z`, for `z = a / b` up to one. -/
/-- `artanh z / z`, for `z = a / b` up to a third. -/
/-- `y * log2 (a / b)`. -/
/-- A right angle as argument reduction has it: π is cut to 66 bits. SDM 1 8.3.8. -/
/-- Rounded to a full significand, `n` eighths are within `bound / 20` units of `x`, except where a
/-- The angle of the point with coordinates `± x` and `± y`. -/
/-- The number one, in fixed point. -/
/-- The quarter around `n` eighths is within `slack / 2 ^ 68` of `x`, relatively. If `x` fits a
/-- The series that starts at one and whose term `k + 1` is term `k` times `± x * p k / q k`. -/
/-- The sine of `x / one` plus `turns` right angles, multiplied by `unit`. A tiny square is kept
/-- What a processor may compute in place of a number other than zero, before it rounds: the middle
@[expose] public section
above zero, so that the result falls on the right side of `x` or of one. -/
def angle (left below : Bool) (x y : Nat) : ExactResult :=
def arctanOver (a b : Nat) : Nat :=
def artanhOver (a b : Nat) : Nat :=
def bounded (mode : RoundMode) (negative : Bool) (bound x eighth n : Nat) : Bool :=
def close (x eighth best n slack : Nat) : Bool :=
def cos : FloatValue → ExactResult
def f2xm1 : FloatValue → ExactResult
def fpatan : (x y : FloatValue) → ExactResult
def fyl2x : (x y : FloatValue) → ExactResult
def fyl2xp1 : (x y : FloatValue) → ExactResult
def ln10 : Nat := 3 * ln2 + 2 * artanhOver 1 9 / 9
def ln2 : Nat := 2 * artanhOver 1 3 / 3
def near (mode : RoundMode) (bound : Nat) (slack : Option Nat) (step : Int) :
def pi : Nat := 2 * arctanOver 1 1
def rightAngle : Nat := pi * 2 ^ 64 / unit * one / 2 ^ 65
def signed (negative : Bool) (v : FloatValue) : FloatValue := if negative then Ieee.negate v else v
def sin : FloatValue → ExactResult
def sine (turns x : Nat) : FloatValue :=
def sum (negative : Bool) (x : Nat) (p q : Nat → Nat) : Nat :=
def tan : FloatValue → ExactResult
def timesLog2 (y : FloatValue) (a b : Nat) : ExactResult :=
def unit : Nat := 2 ^ 160
end Series
end X86.Insn
module
namespace Series
namespace X86.Insn
of a quarter of a unit in the last place, `step` quarters away. -/
open Extended (one)
public import X86.Arith.Extended
significand, the quarter touches it and is not above the `best` one. -/
small error crosses a power of two. -/

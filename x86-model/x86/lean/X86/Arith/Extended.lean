



































    (refused : Bits n) : X87Value → Rounded n
    .nan ((store (Ieee.convert t format .initial x).value).setBit quietBit !signaling)
    else some ((Bits.ofLanes 80 4 fun i => Bits.ofNat 4 (k / 10 ^ i % 10)).setBit signBit s)
    else some (if s then -Bits.ofNat n k else Bits.ofNat n k)
    if 10 ^ 18 ≤ᵇ k then none
    if 2 ^ (n - 1) + s.toNat ≤ᵇ k then none
    if down then Ieee.scale 1 factor (Ieee.exactly x) else Ieee.scale factor 1 (Ieee.exactly x)
    let factor := 2 ^ min (k / one) (2 ^ 17)
    let payload := x.field (format.fraction - t.fraction) t.fraction
    let whole := Ieee.roundDiv mode s u one
    match encode s whole with
    Rounded t.width :=
    | none => ⟨refused, [.invalid], false⟩
    | some x => ⟨x, Ieee.raisedIf (whole * one != u) .inexact, u <ᵇ whole * one⟩
    ⟨Ieee.quiet t (Ieee.pack t x.msb (Ieee.infinityCode t + payload)), signals x, false⟩
    ⟨store (Ieee.pack format r.value.msb limit), .inexact :: r.raised, limit != 0⟩
  ((Bits.zext 80 x).splice 64 (x.slice 63 16)).setBit integerBit (x.field 63 15 != 0)
  .number (.finite x.msb ((digits x).foldr (fun d v => d + 10 * v) 0 * one)) false
  .number (.finite x.msb (Int.natAbs x.toInt * one)) false
  else .number v false
  else if !x.bit integerBit then .unsupported
  else if Ieee.isNan v then .nan x
  else if traps .underflow then rescaled .underflow 0 (scaled (2 ^ 24576) 1)
  else r
  else { r with raised := cause :: r.raised }
  if r.raised.contains cause then
  if rank x <ᵇ rank y then y else x
  if traps .overflow then rescaled .overflow (Ieee.infinityCode format) (scaled 1 (2 ^ 24576))
  if x.field 64 15 == 0 then .number (.finite x.msb m) (m != 0)
  let encode := fun (s : Bool) (k : Nat) =>
  let encode := fun (s : Bool) (k : Nat) =>
  let fraction := [23, 63, 52].getD c.precision.toNat 63
  let m := x.field 0 64
  let r := Ieee.finish t { Mxcsr.initial with masked := c.masked, mode := c.mode } operands scaled
  let r := roundInRange c operands e
  let r := roundTo ⟨format.exponent, fraction⟩ c operands e
  let rank := fun (z : Bits 80) => 2 * z.field 0 64 + (!z.msb).toNat
  let scaled := fun a b => roundInRange c operands (Ieee.scale a b e)
  let scaled := Ieee.scale 1 (one / Ieee.one t) e
  let traps := fun x => r.raised.contains x && !c.masked.get x
  let v := Ieee.unpack format .initial ((x.zext format.width).splice 63 (x.slice 64 16))
  match Ieee.unpack t .initial x with
  raised : List FloatException
  toWhole mode encode (Bits.ofNat n (2 ^ (n - 1)))
  toWhole mode encode indefinite
  up : Bool
  value : Bits n
  | .finite _ u => if u == 0 then .dividedByZero true else Ieee.logB format u
  | .finite _ u, .ratio _ a b => a <ᵇ u * b
  | .finite s u => .number (.finite s (u * one / Ieee.one t)) (Ieee.subnormal t (.finite s u))
  | .finite s u => .ratio s (u * one) (2 ^ Nat.log2 u)
  | .infinity _, .ratio _ _ _ => true
  | .infinity s => .number (.infinity s) false
  | .nan signaling =>
  | .nan x =>
  | .nan x, .nan y => ⟨(largerNan x y).setBit quietBit true, signals x ++ signals y, false⟩
  | .nan x, .number _ _ | .number _ _, .nan x => ⟨x.setBit quietBit true, signals x, false⟩
  | .number (.finite _ u) _ => tooLarge u
  | .number (.finite _ u) _ => u == 0
  | .number (.finite s u) _ =>
  | .number (.infinity _) _ => true
  | .number v _ => roundTo t c [] (Ieee.exactly v)
  | .unsupported => ⟨Ieee.defaultNan t, [.invalid], false⟩
  | _ => .infinite false
  | _ => false
  | _ => false
  | _ => false
  | _ => ⟨refused, [.invalid], false⟩
  | _, _ => false
  | _, _ => ⟨indefinite, [.invalid], false⟩
  | nan (x : Bits 80)
  | number (v : FloatValue) (denormal : Bool)
  | unsupported
  | v => Ieee.exactly v
  | x, .finite down k =>
  | x, .infinity true => Ieee.div format x (.infinity false)
  | x, y => Ieee.mul format x y
  ⟨r.value, r.raised, exceeds (Ieee.unpack t .initial r.value) scaled⟩
  ⟨store (r.value.zext format.width <<< (format.fraction - fraction)), r.raised, r.up⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The numbers of x87. A register stores the leading bit of its significand; arithmetic uses
/-- `t` is no wider than `format`, so the division is exact. -/
/-- `up` says that rounding increased the magnitude. -/
/-- A finite number whose magnitude in units is `tooLarge`. -/
/-- After an unmasked overflow or underflow the register holds the result scaled back into range,
/-- An operand of arithmetic, in the units of the register format. -/
/-- Counts past 2 ^ 17 all give the same result. -/
/-- Eighteen decimal digits and a sign. SDM 1 4.7. -/
/-- Precision control narrows the fraction and keeps the range of exponents. The reserved
/-- Round to a whole number, which `encode` may refuse. -/
/-- The larger significand wins, and then the positive sign. SDM 1 4.8.3.5. -/
/-- The leading bit counts at exponent zero and must be set elsewhere. SDM 1 8.2.2. -/
/-- The result of an operation with an operand that is not a number. -/
@[expose] public section
`format`, which leaves that bit out like every other format. SDM 1 4.2.2 and 8.2. -/
abbrev integerBit : Nat := 63
abbrev quietBit : Nat := 62
abbrev signBit : Nat := 79
def digits (x : Bits 80) : List Nat := (List.range 18).map fun i => x.field (4 * i) 4
def distance (a b : Nat) : Nat := max a b - min a b
def exceeds : FloatValue → ExactResult → Bool
def exponent : FloatValue → ExactResult
def format : FloatFormat := ⟨15, 63⟩
def indefinite : Bits 80 := store (Ieee.defaultNan format)
def largerNan (x y : Bits 80) : Bits 80 :=
def ofDecimal (x : Bits 80) : X87Value :=
def ofFloat (t : FloatFormat) (x : Bits t.width) : X87Value :=
def ofSigned {n : Nat} (x : Bits n) : X87Value :=
def one : Nat := Ieee.one format
def propagate : X87Value → X87Value → Rounded 80
def rescaled (cause : FloatException) (limit : Nat) (r : Rounded 80) : Rounded 80 :=
def round (c : X87Control) (operands : List FloatException) (e : ExactResult) : Rounded 80 :=
def roundInRange (c : X87Control) (operands : List FloatException) (e : ExactResult) : Rounded 80 :=
def roundTo (t : FloatFormat) (c : X87Control) (operands : List FloatException) (e : ExactResult) :
def scale : FloatValue → FloatValue → ExactResult
def signals (x : Bits 80) : List FloatException := Ieee.raisedIf (!x.bit quietBit) .invalid
def significand : FloatValue → ExactResult
def store (x : Bits format.width) : Bits 80 :=
def toDecimal (mode : RoundMode) : X87Value → Rounded 80 :=
def toFloat (t : FloatFormat) (c : X87Control) : X87Value → Rounded t.width
def toSigned (n : Nat) (mode : RoundMode) : X87Value → Rounded n :=
def toWhole {n : Nat} (mode : RoundMode) (encode : (negative : Bool) → Nat → Option (Bits n))
def unpack (x : Bits 80) : X87Value :=
def X87Value.isBeyond (tooLarge : Nat → Bool) : X87Value → Bool
def X87Value.isInfinite : X87Value → Bool
def X87Value.isZero : X87Value → Bool
end Extended
end X86.Insn
inductive X87Value
module
namespace Extended
namespace X86.Insn
or `limit` if that is not enough. SDM 1 8.5.4 and 8.5.5. -/
public import X86.Arith.Ieee
public import X86.State.X87
setting acts as the widest. SDM 1 8.1.5.2. -/
structure Rounded (n : Nat) where

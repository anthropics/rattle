-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.X87
public import X86.Arith.Ieee

/-! The numbers of x87. A register stores the leading bit of its significand; arithmetic uses
`format`, which leaves that bit out like every other format. SDM 1 4.2.2 and 8.2. -/

@[expose] public section
namespace X86.Insn

/-- An operand of arithmetic, in the units of the register format. -/
inductive X87Value
  | number (v : FloatValue) (denormal : Bool)
  | nan (x : Bits 80)
  | unsupported

def X87Value.isZero : X87Value → Bool
  | .number (.finite _ u) _ => u == 0
  | _ => false

def X87Value.isInfinite : X87Value → Bool
  | .number (.infinity _) _ => true
  | _ => false

/-- A finite number whose magnitude in units is `tooLarge`. -/
def X87Value.isBeyond (tooLarge : Nat → Bool) : X87Value → Bool
  | .number (.finite _ u) _ => tooLarge u
  | _ => false

/-- `up` says that rounding increased the magnitude. -/
structure Rounded (n : Nat) where
  value : Bits n
  raised : List FloatException
  up : Bool

namespace Extended

def format : FloatFormat := ⟨15, 63⟩

def one : Nat := Ieee.one format

abbrev quietBit : Nat := 62
abbrev integerBit : Nat := 63
abbrev signBit : Nat := 79

def store (x : Bits format.width) : Bits 80 :=
  ((Bits.zext 80 x).splice 64 (x.slice 63 16)).setBit integerBit (x.field 63 15 != 0)

def indefinite : Bits 80 := store (Ieee.defaultNan format)

/-- The leading bit counts at exponent zero and must be set elsewhere. SDM 1 8.2.2. -/
def unpack (x : Bits 80) : X87Value :=
  let m := x.field 0 64
  let v := Ieee.unpack format .initial ((x.zext format.width).splice 63 (x.slice 64 16))
  if x.field 64 15 == 0 then .number (.finite x.msb m) (m != 0)
  else if !x.bit integerBit then .unsupported
  else if Ieee.isNan v then .nan x
  else .number v false

def ofFloat (t : FloatFormat) (x : Bits t.width) : X87Value :=
  match Ieee.unpack t .initial x with
  | .finite s u => .number (.finite s (u * one / Ieee.one t)) (Ieee.subnormal t (.finite s u))
  | .infinity s => .number (.infinity s) false
  | .nan signaling =>
    .nan ((store (Ieee.convert t format .initial x).value).setBit quietBit !signaling)

def ofSigned {n : Nat} (x : Bits n) : X87Value :=
  .number (.finite x.msb (Int.natAbs x.toInt * one)) false

def digits (x : Bits 80) : List Nat := (List.range 18).map fun i => x.field (4 * i) 4

def ofDecimal (x : Bits 80) : X87Value :=
  .number (.finite x.msb ((digits x).foldr (fun d v => d + 10 * v) 0 * one)) false

def distance (a b : Nat) : Nat := max a b - min a b

def signals (x : Bits 80) : List FloatException := Ieee.raisedIf (!x.bit quietBit) .invalid

/-- The larger significand wins, and then the positive sign. SDM 1 4.8.3.5. -/
def largerNan (x y : Bits 80) : Bits 80 :=
  let rank := fun (z : Bits 80) => 2 * z.field 0 64 + (!z.msb).toNat
  if rank x <ᵇ rank y then y else x

/-- The result of an operation with an operand that is not a number. -/

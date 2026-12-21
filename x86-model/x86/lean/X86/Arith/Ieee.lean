-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Mxcsr

/-! Binary floating point. An operation unpacks its operands, computes the exact rational result,
and rounds it once. SDM 1 4.8 and 4.9. -/

@[expose] public section
namespace X86

/-- Widths of the exponent and fraction fields. -/
structure FloatFormat where
  (exponent fraction : Nat)

abbrev FloatFormat.width (t : FloatFormat) : Nat := 1 + t.exponent + t.fraction

/-- A result with the exceptions that computing it raised. -/
structure FloatResult (n : Nat) where
  value : Bits n
  raised : List FloatException

/-- A finite magnitude is a number of units; the unit is the smallest subnormal. -/
inductive FloatValue
  | finite (negative : Bool) (units : Nat)
  | infinity (negative : Bool)
  | nan (signaling : Bool)
  deriving DecidableEq

/-- The exact result of an operation on operands that are not NaN. A ratio counts units. -/
inductive ExactResult
  | ratio (negative : Bool) (numerator denominator : Nat)
  | infinite (negative : Bool)
  | dividedByZero (negative : Bool)
  | invalid

inductive FloatOrder | less | equal | greater | unordered
  deriving DecidableEq

namespace Ieee

abbrev half : FloatFormat := ⟨5, 10⟩
abbrev bfloat16 : FloatFormat := ⟨8, 7⟩
abbrev single : FloatFormat := ⟨8, 23⟩
abbrev double : FloatFormat := ⟨11, 52⟩

def raisedIf (b : Bool) (e : FloatException) : List FloatException := if b then [e] else []

/-- The number one, in units. -/
def one (t : FloatFormat) : Nat := 2 ^ (2 ^ (t.exponent - 1) - 2 + t.fraction)
def smallestNormal (t : FloatFormat) : Nat := 2 ^ t.fraction
/-- The encoding of infinity without its sign. -/
def infinityCode (t : FloatFormat) : Nat := (2 ^ t.exponent - 1) * 2 ^ t.fraction

def pack (t : FloatFormat) (negative : Bool) (code : Nat) : Bits t.width :=
  Bits.setBit (Bits.ofNat t.width code) (t.width - 1) negative

def isInfinity (t : FloatFormat) (x : Bits t.width) : Bool :=
  Bits.field x 0 (t.width - 1) == infinityCode t

def quiet (t : FloatFormat) (x : Bits t.width) : Bits t.width := Bits.setBit x (t.fraction - 1) true

/-- The result of a masked invalid operation. -/
def defaultNan (t : FloatFormat) : Bits t.width := quiet t (pack t true (infinityCode t))

def unpack (t : FloatFormat) (c : Mxcsr) (x : Bits t.width) : FloatValue :=
  let e := Bits.field x t.fraction t.exponent
  let m := Bits.field x 0 t.fraction
  if e == 0 then .finite (Bits.msb x) (if c.denormalsAreZero then 0 else m)
  else if e + 1 != 2 ^ t.exponent then .finite (Bits.msb x) ((smallestNormal t + m) * 2 ^ (e - 1))
  else if m == 0 then .infinity (Bits.msb x)
  else .nan (!Bits.bit x (t.fraction - 1))

def subnormal (t : FloatFormat) : FloatValue → Bool
  | .finite _ units => units != 0 && units <ᵇ smallestNormal t
  | _ => false

/-- `x`, or zero if it is a denormal that is read as zero. -/
def asRead (t : FloatFormat) (c : Mxcsr) (x : Bits t.width) : Bits t.width :=
  if c.denormalsAreZero && Bits.field x t.fraction t.exponent == 0 then pack t (Bits.msb x) 0 else x

def isNan : FloatValue → Bool
  | .nan _ => true
  | _ => false

def isSignaling : FloatValue → Bool
  | .nan signaling => signaling
  | _ => false

/-- The mode rounds every inexact magnitude of this sign up. -/
def away (negative : Bool) : RoundMode → Bool
  | .down => negative
  | .up => !negative
  | _ => false

/-- `a / b` rounded to a whole number. -/
def roundDiv (mode : RoundMode) (negative : Bool) (a b : Nat) : Nat :=
  let twice := 2 * (a % b)
  let up := match mode with
    | .nearest => b <ᵇ twice || (b == twice && a / b % 2 == 1)
    | _ => away negative mode && twice != 0
  if up then a / b + 1 else a / b

/-- How many low bits of `a / b` do not fit in the significand. -/
def excess (t : FloatFormat) (a b : Nat) : Nat := Nat.log2 (a / b) - t.fraction

/-- `a / b` would be exact if the exponent were unbounded. -/
def fitsSignificand (t : FloatFormat) (a b : Nat) : Bool :=
  let scaled := a * 2 ^ (Nat.log2 b + t.fraction + 1)
  scaled % (b * 2 ^ excess t scaled b) == 0

def overflowCode (t : FloatFormat) (negative : Bool) : RoundMode → Nat
  | .nearest => infinityCode t
  | mode => if away negative mode then infinityCode t else infinityCode t - 1

/-- Round `a / b` units. Tininess is detected after rounding. -/
def round (t : FloatFormat) (c : Mxcsr) (negative : Bool) (a b : Nat) : FloatResult t.width :=
  let shift := excess t a b
  let code := shift * smallestNormal t + roundDiv c.mode negative a (b * 2 ^ shift)
  let lost := a % (b * 2 ^ shift) != 0
  let tiny := a != 0 && roundDiv c.mode negative (2 * a) b <ᵇ 2 * smallestNormal t
  if infinityCode t ≤ᵇ code then
    ⟨pack t negative (overflowCode t negative c.mode),
     .overflow :: raisedIf (lost || c.masked.get .overflow) .inexact⟩
  else if tiny && !c.masked.get .underflow then
    ⟨pack t negative code, .underflow :: raisedIf (!fitsSignificand t a b) .inexact⟩
  else if tiny && c.flushToZero then ⟨pack t negative 0, [.underflow, .inexact]⟩
  else ⟨pack t negative code, raisedIf (tiny && lost) .underflow ++ raisedIf lost .inexact⟩

def negate : FloatValue → FloatValue
  | .finite s u => .finite (!s) u
  | .infinity s => .infinity (!s)
  | .nan q => .nan q

/-- The mode decides only the sign of a zero sum. -/
def add (mode : RoundMode) : FloatValue → FloatValue → ExactResult
  | .finite s u, .finite s' v =>
    if s == s' then .ratio s (u + v) 1
    else if u == v then .ratio (away true mode) 0 1
    else if v <ᵇ u then .ratio s (u - v) 1
    else .ratio s' (v - u) 1
  | .infinity s, .infinity s' => if s == s' then .infinite s else .invalid
  | .infinity s, .finite _ _ | .finite _ _, .infinity s => .infinite s
  | _, _ => .invalid

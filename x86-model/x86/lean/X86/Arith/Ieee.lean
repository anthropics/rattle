
























































          raisedIf (u % one t != 0) .inexact⟩
     .overflow :: raisedIf (lost || c.masked.get .overflow) .inexact⟩
     raisedIf (isSignaling v) .invalid⟩
    (indefinite : Bits n) : FloatValue → FloatResult n
    (x y : Bits t.width) : FloatResult t.width :=
    (x y z : Bits t.width) : FloatResult t.width :=
    else .invalid
    else .ratio s (if root * root == 4 * u * one t then 2 * root else 2 * root + 1) 4
    else .ratio s' (v - u) 1
    else if u != 0 then .dividedByZero (s != s')
    else if u == v then .ratio (away true mode) 0 1
    else if v <ᵇ u then .ratio s (u - v) 1
    else ⟨if s then 0#n - Bits.ofNat n whole else Bits.ofNat n whole,
    ExactResult → FloatResult t.width
    finish target c (raisedIf (subnormal source v) .denormal) (inUnitsOf source target (exactly v))
    FloatResult n :=
    FloatResult t.width :=
    FloatResult t.width :=
    FloatResult target.width :=
    if (if s then below else above) <ᵇ whole then ⟨indefinite, [.invalid]⟩
    if s && u != 0 then .invalid
    if s == s' then .ratio s (u + v) 1
    if u == 0 then .invalid else .infinite (s != s')
    if v != 0 then .ratio (s != s') (u * one t) v
    let r := round t c s a b
    let root := Nat.sqrt (4 * u * one t)
    let whole := roundDiv mode s u (one t)
    | .infinite s => if s then .less else .greater
    | .nearest => b <ᵇ twice || (b == twice && a / b % 2 == 1)
    | .ratio s u _ => if u == 0 then .equal else if s then .less else .greater
    | _ => .equal
    | _ => away negative mode && twice != 0
    ⟨pack t negative (overflowCode t negative c.mode),
    ⟨pack t negative code, .underflow :: raisedIf (!fitsSignificand t a b) .inexact⟩
    ⟨quiet target (pack target (Bits.msb x) (infinityCode target + payload)),
    ⟨r.value, operands ++ r.raised⟩
  (exponent fraction : Nat)
  (ternary single Mxcsr.flushing (mulAdd single .nearest) x y z).value
  Bits.field x 0 (t.width - 1) == infinityCode t
  Bits.setBit (Bits.ofNat t.width code) (t.width - 1) negative
  deriving DecidableEq
  deriving DecidableEq
  else
  else .nan (!Bits.bit x (t.fraction - 1))
  else if e + 1 != 2 ^ t.exponent then .finite (Bits.msb x) ((smallestNormal t + m) * 2 ^ (e - 1))
  else if m == 0 then .infinity (Bits.msb x)
  else if tiny && !c.masked.get .underflow then
  else if tiny && c.flushToZero then ⟨pack t negative 0, [.underflow, .inexact]⟩
  else match sub .nearest a b with
  else ⟨pack t negative code, raisedIf (tiny && lost) .underflow ++ raisedIf lost .inexact⟩
  if c.denormalsAreZero && Bits.field x t.fraction t.exponent == 0 then pack t (Bits.msb x) 0 else x
  if e == 0 then .finite (Bits.msb x) (if c.denormalsAreZero then 0 else m)
  if infinityCode t ≤ᵇ code then
  if isNan a || isNan b then .unordered
  if isNan v then
  if up then a / b + 1 else a / b
  let code := shift * smallestNormal t + roundDiv c.mode negative a (b * 2 ^ shift)
  let e := Bits.field x t.fraction t.exponent
  let lost := a % (b * 2 ^ shift) != 0
  let m := Bits.field x 0 t.fraction
  let payload := Bits.field x 0 source.fraction * smallestNormal target / smallestNormal source
  let scaled := a * 2 ^ (Nat.log2 b + t.fraction + 1)
  let shift := excess t a b
  let tiny := a != 0 && roundDiv c.mode negative (2 * a) b <ᵇ 2 * smallestNormal t
  let twice := 2 * (a % b)
  let up := match mode with
  let v := unpack source c x
  let values := operands.map (unpack t c)
  match mul t a b, c with
  match operands.find? fun x => isNan (unpack t c x) with
  operate t c [x, y, z] (op (unpack t c x) (unpack t c y) (unpack t c z))
  operate t c [x, y] (op (unpack t c x) (unpack t c y))
  operate t c [x] (op (unpack t c x))
  raised : List FloatException
  round t c (v <ᵇ Int.ofNat 0) (Int.natAbs v * one t) 1
  scale (one target) (one source)
  scaled % (b * 2 ^ excess t scaled b) == 0
  sub .nearest (.finite false (Nat.log2 u * one t)) (.finite false (Nat.log2 (one t) * one t))
  toInteger t c.mode (2 ^ (n - 1)) (2 ^ (n - 1) - 1) (Bits.ofNat n (2 ^ (n - 1))) (unpack t c x)
  toInteger t c.mode 0 (2 ^ n - 1) (Bits.allOnes n) (unpack t c x)
  value : Bits n
  { r with raised := r.raised.filter fun e => !ignored.contains e }
  | .dividedByZero s => ⟨pack t s (infinityCode t), [.zeroDivide]⟩
  | .down => negative
  | .finite _ units => units != 0 && units <ᵇ smallestNormal t
  | .finite s _, .infinity s' => .ratio (s != s') 0 1
  | .finite s u =>
  | .finite s u =>
  | .finite s u => .finite (!s) u
  | .finite s u => .finite s (roundDiv mode s u step * step)
  | .finite s u => .ratio s u 1
  | .finite s u, .finite s' v =>
  | .finite s u, .finite s' v =>
  | .finite s u, .finite s' v => .ratio (s != s') (u * v) (one t)
  | .infinite s => ⟨pack t s (infinityCode t), operands⟩
  | .infinite s, _ => add mode (.infinity s) c
  | .infinity false => .infinite false
  | .infinity s => .infinite s
  | .infinity s => .infinity (!s)
  | .infinity s, .finite _ _ | .finite _ _, .infinity s => .infinite s
  | .infinity s, .finite s' _ => .infinite (s != s')
  | .infinity s, .finite s' u | .finite s' u, .infinity s =>
  | .infinity s, .infinity s' => .infinite (s != s')
  | .infinity s, .infinity s' => if s == s' then .infinite s else .invalid
  | .invalid => ⟨defaultNan t, [.invalid]⟩
  | .nan _ => .invalid
  | .nan _ => true
  | .nan q => .nan q
  | .nan signaling => signaling
  | .nearest => infinityCode t
  | .ratio _ _ _, _ => exactly c
  | .ratio s a b =>
  | .ratio s u v => .ratio s (u * a) (v * b)
  | .ratio s u v, .finite s' w => scale 1 v (add mode (.finite s u) (.finite s' (w * v)))
  | .up => !negative
  | _ => .invalid
  | _ => false
  | _ => false
  | _ => false
  | _ => false
  | _ => ⟨indefinite, [.invalid]⟩
  | _, _ => .invalid
  | _, _ => .invalid
  | _, _ => .invalid
  | dividedByZero (negative : Bool)
  | e => e
  | e, _ => e
  | finite (negative : Bool) (units : Nat)
  | infinite (negative : Bool)
  | infinity (negative : Bool)
  | invalid
  | mode => if away negative mode then infinityCode t else infinityCode t - 1
  | nan (signaling : Bool)
  | none => finish t c (raisedIf (values.any (subnormal t)) .denormal) result
  | ratio (negative : Bool) (numerator denominator : Nat)
  | some x => ⟨quiet t x, raisedIf (values.any isSignaling) .invalid⟩
  | v => v
  ⟨Bits.zext m r.value, r.raised⟩
  ⟨second.value, first.raised.filter (·.isEarly) ++ second.raised.filter (!·.isEarly)⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Binary floating point. An operation unpacks its operands, computes the exact rational result,
/-- `a * b + c`. -/
/-- `a / b` rounded to a whole number. -/
/-- `a / b` would be exact if the exponent were unbounded. -/
/-- `x * y + z` in single precision, to nearest, with denormal inputs and results taken as zero. -/
/-- `x`, or zero if it is a denormal that is read as zero. -/
/-- A finite magnitude is a number of units; the unit is the smallest subnormal. -/
/-- A NaN keeps its sign and the high bits of its fraction. -/
/-- A result with the exceptions that computing it raised. -/
/-- An irrational root is replaced by a ratio that no rounding can tell from it. -/
/-- An SSE or AVX operation: the first NaN operand wins, and otherwise `result` is rounded. -/
/-- By the sign of `a - b`, which is invalid for equal infinities. -/
/-- Encode a result. Invalid and zero-divide hide the exceptions of operands. SDM 1 4.9.2. -/
/-- How many low bits of `a / b` do not fit in the significand. -/
/-- Multiply by `a / b`. -/
/-- Round `a / b` units. Tininess is detected after rounding. -/
/-- Round to a whole number from `-below` to `above`; anything else gives `indefinite`. -/
/-- The encoding of infinity without its sign. -/
/-- The exact result of an operation on operands that are not NaN. A ratio counts units. -/
/-- The exponent of `u` units, as a number. -/
/-- The mode decides only the sign of a zero sum. -/
/-- The mode rounds every inexact magnitude of this sign up. -/
/-- The multiple of `step` units that the mode rounds to. -/
/-- The number one, in units. -/
/-- The result `second`, but with the operand exceptions of `first`. -/
/-- The result of a masked invalid operation. -/
/-- The same number in the units of another format. -/
/-- Widths of the exponent and fraction fields. -/
@[expose] public section
abbrev bfloat16 : FloatFormat := ⟨8, 7⟩
abbrev double : FloatFormat := ⟨11, 52⟩
abbrev FloatFormat.width (t : FloatFormat) : Nat := 1 + t.exponent + t.fraction
abbrev half : FloatFormat := ⟨5, 10⟩
abbrev single : FloatFormat := ⟨8, 23⟩
and rounds it once. SDM 1 4.8 and 4.9. -/
def add (mode : RoundMode) : FloatValue → FloatValue → ExactResult
def asRead (t : FloatFormat) (c : Mxcsr) (x : Bits t.width) : Bits t.width :=
def away (negative : Bool) : RoundMode → Bool
def binary (t : FloatFormat) (c : Mxcsr) (op : FloatValue → FloatValue → ExactResult)
def compare (a b : FloatValue) : FloatOrder :=
def convert (source target : FloatFormat) (c : Mxcsr) (x : Bits source.width) :
def defaultNan (t : FloatFormat) : Bits t.width := quiet t (pack t true (infinityCode t))
def div (t : FloatFormat) : FloatValue → FloatValue → ExactResult
def exactly : FloatValue → ExactResult
def excess (t : FloatFormat) (a b : Nat) : Nat := Nat.log2 (a / b) - t.fraction
def finish (t : FloatFormat) (c : Mxcsr) (operands : List FloatException) :
def fitsSignificand (t : FloatFormat) (a b : Nat) : Bool :=
def FloatResult.after {w : Nat} (second first : FloatResult w) : FloatResult w :=
def FloatResult.resize {n : Nat} (m : Nat) (r : FloatResult n) : FloatResult m :=
def FloatResult.without {n : Nat} (r : FloatResult n) (ignored : List FloatException) :
def flushedMulAdd (x y z : Bits 32) : Bits 32 :=
def infinityCode (t : FloatFormat) : Nat := (2 ^ t.exponent - 1) * 2 ^ t.fraction
def inUnitsOf (source target : FloatFormat) : ExactResult → ExactResult :=
def isInfinity (t : FloatFormat) (x : Bits t.width) : Bool :=
def isNan : FloatValue → Bool
def isSignaling : FloatValue → Bool
def logB (t : FloatFormat) (u : Nat) : ExactResult :=
def mul (t : FloatFormat) : FloatValue → FloatValue → ExactResult
def mulAdd (t : FloatFormat) (mode : RoundMode) (a b c : FloatValue) : ExactResult :=
def negate : FloatValue → FloatValue
def ofInt (t : FloatFormat) (c : Mxcsr) (v : Int) : FloatResult t.width :=
def one (t : FloatFormat) : Nat := 2 ^ (2 ^ (t.exponent - 1) - 2 + t.fraction)
def operate (t : FloatFormat) (c : Mxcsr) (operands : List (Bits t.width)) (result : ExactResult) :
def overflowCode (t : FloatFormat) (negative : Bool) : RoundMode → Nat
def pack (t : FloatFormat) (negative : Bool) (code : Nat) : Bits t.width :=
def quiet (t : FloatFormat) (x : Bits t.width) : Bits t.width := Bits.setBit x (t.fraction - 1) true
def raisedIf (b : Bool) (e : FloatException) : List FloatException := if b then [e] else []
def round (t : FloatFormat) (c : Mxcsr) (negative : Bool) (a b : Nat) : FloatResult t.width :=
def roundDiv (mode : RoundMode) (negative : Bool) (a b : Nat) : Nat :=
def roundToMultiple (mode : RoundMode) (step : Nat) : FloatValue → FloatValue
def scale (a b : Nat) : ExactResult → ExactResult
def smallestNormal (t : FloatFormat) : Nat := 2 ^ t.fraction
def sqrt (t : FloatFormat) : FloatValue → ExactResult
def sub (mode : RoundMode) (a b : FloatValue) : ExactResult := add mode a (negate b)
def subnormal (t : FloatFormat) : FloatValue → Bool
def ternary (t : FloatFormat) (c : Mxcsr) (op : FloatValue → FloatValue → FloatValue → ExactResult)
def toInteger {n : Nat} (t : FloatFormat) (mode : RoundMode) (below above : Nat)
def toSigned (t : FloatFormat) (c : Mxcsr) (n : Nat) (x : Bits t.width) : FloatResult n :=
def toUnsigned (t : FloatFormat) (c : Mxcsr) (n : Nat) (x : Bits t.width) : FloatResult n :=
def unary (t : FloatFormat) (c : Mxcsr) (op : FloatValue → ExactResult) (x : Bits t.width) :
def unpack (t : FloatFormat) (c : Mxcsr) (x : Bits t.width) : FloatValue :=
end Ieee
end X86
inductive ExactResult
inductive FloatOrder | less | equal | greater | unordered
inductive FloatValue
module
namespace Ieee
namespace X86
public import X86.State.Mxcsr
structure FloatFormat where
structure FloatResult (n : Nat) where

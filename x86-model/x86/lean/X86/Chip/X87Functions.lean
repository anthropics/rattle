-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Series
public import X86.Config.ChipResult

/-! What the fitted x87 functions of all chips share: exact fractions, the reduction of angles,
and the answer that makes the model round as the chip does. -/

@[expose] public section
namespace X86
open Insn
open Extended (one)

structure Ratio where
  top : Int
  bottom : Nat

namespace Ratio

def signed (negative : Bool) (a b : Nat) : Ratio :=
  ⟨if negative then Int.negOfNat a else Int.ofNat a, b⟩

def plus (a places : Nat) : Ratio := signed false a (2 ^ places)
def minus (a places : Nat) : Ratio := signed true a (2 ^ places)

def size (x : Ratio) : Nat := Int.natAbs x.top
def negative (x : Ratio) : Bool := Int.toNat x.top != x.size
def flip (s : Bool) (x : Ratio) : Ratio := signed (x.negative != s) x.size x.bottom

def add (x y : Ratio) : Ratio :=
  ⟨x.top * Int.ofNat y.bottom + y.top * Int.ofNat x.bottom, x.bottom * y.bottom⟩

def mul (x y : Ratio) : Ratio := ⟨x.top * y.top, x.bottom * y.bottom⟩

def div (x y : Ratio) : Ratio :=
  signed (x.negative != y.negative) (x.size * y.bottom) (x.bottom * y.size)

def sub (x y : Ratio) : Ratio := x.add (y.flip true)

/-- Round the magnitude to `bits` bits, over a power of two. -/
def round (mode : RoundMode) (bits : Nat) (x : Ratio) : Ratio :=
  let up := Nat.log2 x.bottom + bits
  let down := Nat.log2 (x.size * 2 ^ up / x.bottom) - (bits - 1)
  let kept := Ieee.roundDiv mode false (x.size * 2 ^ up) (x.bottom * 2 ^ down)
  signed x.negative (kept * 2 ^ (down - up)) (2 ^ (up - down))

def exact (x : Ratio) : ExactResult := .ratio x.negative (x.size * one) x.bottom

/-- Exact for significands of up to 68 bits, which covers every x87 operand. -/
def ofUnits (s : Bool) (u : Nat) : Ratio := (signed s u one).round .nearest 68

end Ratio

/-- The values that a chip rounds. Angles are at most half a right angle, and `low ≤ high`. -/
structure X87Functions where
  sinCos : Ratio → Ratio × Ratio
  /-- The same for FSINCOS. -/
  pairedSinCos : Ratio → Ratio × Ratio
  /-- The tangent is the quotient of the two. -/
  tanParts : Ratio → Ratio × Ratio
  arctan : (low high : Nat) → Ratio
  /-- The rounding of an arctangent before it is added to right angles. -/
  roundAngle : Ratio → Ratio
  f2xm1 : Ratio → Ratio
  log2 : Ratio → Ratio
  log2p1 : Ratio → Ratio
  /-- Whether FSINCOS takes C1 from the cosine rather than the sine. -/
  cosineSetsC1 : Bool

namespace X87Functions
open Ratio (signed plus ofUnits)


-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Arith.Scalar
public import X86.Syntax.Simd

/-! Comparison of two strings, each held in 128 bits. SDM 2B 4.1. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {w : Nat} {α : Type}

abbrev StrCompare.width (c : StrCompare) : Nat := c.char.size.bits

def StrCompare.capacity (c : StrCompare) : Nat := 128 / c.width

/-- An odd last element is dropped. -/
def inPairs : List α → List (α × α)
  | a :: b :: rest => (a, b) :: inPairs rest
  | _ => []

def Sign.between (sign : Sign) (x : Bits w) (range : Bits w × Bits w) : Bool :=
  sign.toInt range.1 ≤ᵇ sign.toInt x && sign.toInt x ≤ᵇ sign.toInt range.2

/-- The test at position `i`. Positions past both strings are equal, and a substring may run past
the last position. -/
def Aggregation.holds (capacity : Nat) (left right : List (Bits w)) (i : Nat) : Aggregation → Bool
  | .equalAny => right[i]?.any left.contains
  | .ranges sign => right[i]?.any fun x => (inPairs left).any (sign.between x)
  | .equalEach => left[i]? == right[i]?
  | .equalOrdered =>
    let visible := left.take (capacity - i)
    (right.drop i).take visible.length == visible

def Polarity.negates (rightLength i : Nat) : Polarity → Bool
  | .positive => false
  | .negative => true
  | .maskedNegative => i <ᵇ rightLength

def StrCompare.hits (c : StrCompare) (left right : List (Bits c.width)) : List Nat :=
  (List.range c.capacity).filter fun i =>
    c.aggregation.holds c.capacity left right i != c.polarity.negates right.length i


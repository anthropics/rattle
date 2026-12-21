-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Convert
public import X86.Arith.Fp8
public import X86.Syntax.VecShape

/-! Products of tiles, and conversions of their rows. -/

@[expose] public section
namespace X86

/-- Exact on sums of FP8 products, which are whole numbers of units. -/
def ExactResult.whole : ExactResult → FloatValue
  | .ratio s a b => .finite s (a / b)
  | .infinite s | .dividedByZero s => .infinity s
  | .invalid => .nan false

namespace Insn

def tileAdd (x y : Bits 32) : Bits 32 :=
  (Ieee.binary Ieee.single Mxcsr.flushing (Ieee.add .nearest) x y).value

/-- The sum of the products, rounded after each one. -/
def sumProducts (terms : List (Bits 32 × Bits 32)) : Bits 32 :=
  terms.foldl (fun sum p => Ieee.flushedMulAdd p.1 p.2 sum) 0#32

/-- The even and the odd halves of the elements are summed separately. -/
def pairProducts (format : Format16) (old : Bits 32) (terms : List (Bits 32 × Bits 32)) : Bits 32 :=
  let sum := fun i => sumProducts (terms.map fun p =>
    (format.toSingle (p.1.lane 16 i), format.toSingle (p.2.lane 16 i)))
  tileAdd old (tileAdd (sum 0) (sum 1))

def conjugate (x : Bits 32) : Bits 32 := x.setBit 31 (!x.msb)

def swapParts (x : Bits 32) : Bits 32 := x.lane 16 0 ++ x.lane 16 1

def unpackSingle : Bits 32 → FloatValue := Ieee.unpack Ieee.single Mxcsr.flushing

def roundSingle (e : ExactResult) : Bits 32 := (Ieee.finish Ieee.single Mxcsr.flushing [] e).value

def Format8.value (format : Format8) (x : Bits 8) : FloatValue :=

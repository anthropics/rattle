-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Polynomial
public import X86.Syntax.Simd

/-! AES, FIPS 197. The state is a 4 by 4 matrix of bytes; each 32-bit lane is a column. -/

@[expose] public section
namespace X86.Insn
namespace Aes

variable {n : Nat}

/-- Bytes are polynomials modulo `x ^ 8 + x ^ 4 + x ^ 3 + x + 1`. -/
def modulus : Byte := 0x1B#8

def mul (a b : Byte) : Byte := Polynomial.mulReduce modulus a b

def inverse (a : Byte) : Byte := Polynomial.inverse modulus a

/-- The rotations and the constant are the affine map of FIPS 197 5.1.1. -/
def subBytes (x : Bits n) : Bits n :=
  mapLanes 8 (fun b => xorLeftRotations [0, 1, 2, 3, 4] (inverse b) ^^^ 0x63#8) x

def invSubBytes (x : Bits n) : Bits n :=
  mapLanes 8 (fun b => inverse (xorLeftRotations [1, 3, 6] (b ^^^ 0x63#8))) x

/-- Row `r` turns left by `r * step` columns. -/
def turnRows (step : Nat) (x : Bits 128) : Bits 128 :=

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Words
public import X86.Arith.Lanes

/-! Polynomials over the field of two elements. Bit `i` of a word is the coefficient of `x ^ i`,
so addition is exclusive or. A modulus `x ^ d + low` is given by `low`. -/

@[expose] public section
namespace X86.Insn
namespace Polynomial

variable {n d : Nat}

def mul (a b : Bits n) : Bits (2 * n) :=
  xorAll ((Bits.onePositions b).map fun i => Bits.zext (2 * n) a <<< i)

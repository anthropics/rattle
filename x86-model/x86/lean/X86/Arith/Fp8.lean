-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Ieee
public import X86.Syntax.Simd

/-! The 8-bit floats. HF8 has no infinity: its top exponent holds numbers, and one NaN.
AVX10.2 3.2 and 5.1. -/

@[expose] public section
namespace X86.Insn
open Ieee

def Format8.fields : Format8 → FloatFormat
  | .bf8 => ⟨5, 2⟩
  | .hf8 => ⟨4, 3⟩

/-- The largest number, without its sign. The next code is infinity or the NaN. -/
def Format8.largest : Format8 → Nat
  | .bf8 => 0x7B
  | .hf8 => 0x7E

/-- Exact. -/
def Format8.toHalf (x : Bits 8) : Format8 → Bits 16
  | .bf8 => x ++ 0#8
  | .hf8 =>
    let e := x.field 3 4
    let units := if e == 0 then x.field 0 3 else (8 + x.field 0 3) * 2 ^ (e - 1)
    if Format8.hf8.largest <ᵇ x.field 0 7 then pack half (Bits.msb x) 0x7F80

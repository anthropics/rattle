











      let shift := excess f.fields u unit
      min (shift * smallestNormal f.fields + divide u (unit * 2 ^ shift)) (tooLarge.code f)
    Bits 8 :=
    else (round half Mxcsr.initial (Bits.msb x) (units * one half) (one Format8.hf8.fields)).value
    if Format8.hf8.largest <ᵇ x.field 0 7 then pack half (Bits.msb x) 0x7F80
    let e := x.field 3 4
    let units := if e == 0 then x.field 0 3 else (8 + x.field 0 3) * 2 ^ (e - 1)
    | .finite _ u =>
    | .infinity _ => tooLarge.code f
    | .nan _ => f.nanCode x
  Bits.setBit (Bits.ofNat 8 code) 7 (Bits.msb x)
  f.ofHalf tooLarge (roundDiv .nearest false)
  f.ofHalf tooLarge fun a b => (256 * a + bias.toNat * b) / (256 * b)
  let code := match unpack half Mxcsr.initial x with
  let unit := one half / one f.fields
  | .bf8 => 0x7B
  | .bf8 => Bits.field (quiet half x) 8 7
  | .bf8 => x ++ 0#8
  | .bf8 => ⟨5, 2⟩
  | .hf8 =>
  | .hf8 => 0x7E
  | .hf8 => 0x7F
  | .hf8 => ⟨4, 3⟩
  | .largest => f.largest
  | .notFinite => f.largest + 1
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The 8-bit floats. HF8 has no infinity: its top exponent holds numbers, and one NaN.
/-- `divide` rounds a ratio to a whole number. -/
/-- Add `bias / 256` of the last place, then truncate. -/
/-- Exact. -/
/-- The largest number, without its sign. The next code is infinity or the NaN. -/
@[expose] public section
AVX10.2 3.2 and 5.1. -/
def Format8.biased (f : Format8) (tooLarge : TooLarge) (bias : Bits 8) : Bits 16 → Bits 8 :=
def Format8.fields : Format8 → FloatFormat
def Format8.largest : Format8 → Nat
def Format8.nanCode (x : Bits 16) : Format8 → Nat
def Format8.nearest (f : Format8) (tooLarge : TooLarge) : Bits 16 → Bits 8 :=
def Format8.ofHalf (f : Format8) (tooLarge : TooLarge) (divide : Nat → Nat → Nat) (x : Bits 16) :
def Format8.toHalf (x : Bits 8) : Format8 → Bits 16
def TooLarge.code (f : Format8) : TooLarge → Nat
end X86.Insn
module
namespace X86.Insn
open Ieee
public import X86.Arith.Ieee
public import X86.Syntax.Simd

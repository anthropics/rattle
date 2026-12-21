-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatArith
public import X86.Arith.Packed
public import X86.Syntax.LaneSize

/-! Results of conversions between number formats. -/

@[expose] public section
namespace X86.Insn
variable {n : Nat}

def Conversion.reporting (encoded : Rounding) : Conversion → Rounding
  | .toByte _ src _ => src.rounding encoded
  | .float _ _ | .fromInt _ _ _ | .toInt _ _ _ _ | .toSaturated _ _ _ => encoded

/-- The wider of source and result fills the vector length. -/
def Conversion.count (k : Conversion) (bits : Nat) : Nat := bits / max k.source.bits k.target.bits

def Fraction.control (c : Mxcsr) : Fraction → Mxcsr
  | .rounded => c
  | .truncated => { c with mode := .towardZero }

/-- The source format decides how denormals are read, and the target how they are written. -/
def convertFloat (src dst : Precision) (c : Mxcsr) (x : Bits n) : FloatResult dst.format.width :=
  Ieee.convert src.format dst.format
    { src.control c with flushToZero := (dst.control c).flushToZero } (Bits.zext src.format.width x)

def floatToInt (t : FloatFormat) (c : Mxcsr) (m : Nat) (x : Bits n) : Sign → FloatResult m
  | .signed => Ieee.toSigned t c m (Bits.zext t.width x)
  | .unsigned => Ieee.toUnsigned t c m (Bits.zext t.width x)

/-- The result for a number out of range. -/
def Sign.limit (sign : Sign) (m : Nat) : FloatValue → Bits m
  | .finite false _ | .infinity false => sign.saturate m (Int.ofNat (2 ^ m))
  | .finite true _ | .infinity true => sign.saturate m (-Int.ofNat (2 ^ m))

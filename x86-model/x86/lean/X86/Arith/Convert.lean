















    (floatToSaturated src.format (fraction.control (src.control c)) 8 x sign).resize m
    FloatResult m :=
    floatToInt src.precision.format (fraction.control (src.precision.control c)) m x sign
    floatToSaturated src.precision.format (Fraction.truncated.control c) m x sign
    if r.raised.contains .overflow then { r with raised := .inexact :: r.raised } else r
    let r := (Ieee.ofInt dst.precision.format c (sign.toInt x)).resize m
    { src.control c with flushToZero := (dst.control c).flushToZero } (Bits.zext src.format.width x)
  (Ieee.convert Ieee.single Ieee.bfloat16 Mxcsr.flushing x).value
  Bits.ofLanes m 16 fun i => toBfloat16 (x.lane 32 i)
  Ieee.convert src.format dst.format
  let limit := sign.limit m (Ieee.unpack t c (Bits.zext t.width x))
  let r := floatToInt t c m x sign
  | .bfloat16 => toBfloat16 x
  | .bfloat16 => x ++ 0#16
  | .finite false _ | .infinity false => sign.saturate m (Int.ofNat (2 ^ m))
  | .finite true _ | .infinity true => sign.saturate m (-Int.ofNat (2 ^ m))
  | .float _ _ | .fromInt _ _ _ | .toInt _ _ _ _ | .toSaturated _ _ _ => encoded
  | .float src dst => (convertFloat src.precision dst.precision c x).resize m
  | .fromInt sign _ dst =>
  | .half => (convertFloat .single .half Mxcsr.flushing x).value
  | .half => (Ieee.convert Ieee.half Ieee.single Mxcsr.initial x).value
  | .nan _ => 0#m
  | .rounded => c
  | .signed => Ieee.toSigned t c m (Bits.zext t.width x)
  | .toByte _ src _ => src.rounding encoded
  | .toByte fraction src sign =>
  | .toInt fraction src sign _ =>
  | .toSaturated src sign _ =>
  | .truncated => { c with mode := .towardZero }
  | .unsigned => Ieee.toUnsigned t c m (Bits.zext t.width x)
  ⟨if r.raised.contains .invalid then limit else r.value, r.raised⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Results of conversions between number formats. -/
/-- From a lane of `n` bits to one of `m` bits. An integer that overflows is also inexact.
/-- The result for a number out of range. -/
/-- The source format decides how denormals are read, and the target how they are written. -/
/-- The wider of source and result fills the vector length. -/
/-- Widening a bfloat16 only appends zeros, so even a signaling NaN is kept. -/
@[expose] public section
def Conversion.apply (c : Mxcsr) (m : Nat) (x : Bits n) : Conversion → FloatResult m
def Conversion.count (k : Conversion) (bits : Nat) : Nat := bits / max k.source.bits k.target.bits
def Conversion.reporting (encoded : Rounding) : Conversion → Rounding
def convertFloat (src dst : Precision) (c : Mxcsr) (x : Bits n) : FloatResult dst.format.width :=
def floatToInt (t : FloatFormat) (c : Mxcsr) (m : Nat) (x : Bits n) : Sign → FloatResult m
def floatToSaturated (t : FloatFormat) (c : Mxcsr) (m : Nat) (x : Bits n) (sign : Sign) :
def Format16.ofSingle (x : Bits 32) : Format16 → Bits 16
def Format16.toSingle (x : Bits 16) : Format16 → Bits 32
def Fraction.control (c : Mxcsr) : Fraction → Mxcsr
def Sign.limit (sign : Sign) (m : Nat) : FloatValue → Bits m
def toBfloat16 (x : Bits 32) : Bits 16 :=
def toBfloat16Lanes (m : Nat) (x : Bits n) : Bits m :=
end X86.Insn
module
namespace X86.Insn
public import X86.Arith.FloatArith
public import X86.Arith.Packed
public import X86.Syntax.LaneSize
SDM 2 VCVTSI2SH. -/
variable {n : Nat}

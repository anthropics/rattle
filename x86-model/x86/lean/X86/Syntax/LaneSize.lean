




















  | .b16 => .b16
  | .b32 | .single => .b32
  | .b32 | .single => .b32
  | .b64 | .double => .b64
  | .b64 | .double => .b64
  | .b8 => .b8
  | .bd | .wd => .b32
  | .bq | .wq | .dq => .b64
  | .bw => .b16
  | .bw | .bd | .bq => .b8
  | .double => .b64
  | .double => .double
  | .double => .double
  | .dq => .b32
  | .dw => .b16
  | .dw => .b32
  | .float _ dst | .fromInt _ _ dst => dst.precision.lane
  | .float src _ | .toInt _ src _ _ => src.precision.lane
  | .fromInt _ src _ => src.size
  | .half => .half
  | .half | .bfloat16 => .b16
  | .phaddd | .phsubd => .b32
  | .phaddw | .phaddsw | .phsubw | .phsubsw => .b16
  | .pmaddubsw => .b16
  | .pmaddwd => .b32
  | .pshufd | .vpermilps => .b32
  | .pshuflw | .pshufhw => .b16
  | .single => .b32
  | .single => .single
  | .single => .single
  | .toByte _ src _ => src.lane
  | .toByte _ src _ => src.lane
  | .toInt _ _ _ dst => dst.size
  | .toSaturated _ _ dst => dst.size
  | .toSaturated src _ _ => src.precision.lane
  | .vpermilpd | .vpermq | .vpermpd => .b64
  | .wb => .b16
  | .wb => .b8
  | .wd | .wq => .b16
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Lane sizes and precisions that the syntax implies. -/
/-- The width of the narrow operand when the wide one has `n` bits. -/
@[expose] public section
abbrev IeeePrecision.precision : IeeePrecision → Precision
abbrev Lane.bits (lane : Lane) : Nat := lane.size.bits
abbrev Lane.size : Lane → Size
abbrev Lane32Up.size : Lane32Up → Size
abbrev PackSize.narrow : PackSize → Size
abbrev PackSize.wide : PackSize → Size
abbrev Precision.lane : Precision → Size
abbrev SsePrecision.ieee : SsePrecision → IeeePrecision
abbrev SsePrecision.precision (p : SsePrecision) : Precision := p.ieee.precision
def Conversion.source : Conversion → Size
def Conversion.target : Conversion → Size
def PairwiseOp.lane : PairwiseOp → Size
def PmaddOp.lane : PmaddOp → Size
def ShuffleOp.lane : ShuffleOp → Size
def Widths.narrow : Widths → Size
def Widths.narrowBits (widths : Widths) (n : Nat) : Nat := n / widths.wide.bits * widths.narrow.bits
def Widths.wide : Widths → Size
end X86.Insn
module
namespace X86.Insn
public import X86.Syntax.Simd

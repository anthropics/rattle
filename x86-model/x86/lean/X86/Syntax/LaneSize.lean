-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Simd

/-! Lane sizes and precisions that the syntax implies. -/

@[expose] public section
namespace X86.Insn

abbrev Lane.size : Lane → Size
  | .b8 => .b8
  | .b16 => .b16
  | .b32 | .single => .b32
  | .b64 | .double => .b64

abbrev Lane.bits (lane : Lane) : Nat := lane.size.bits

abbrev Lane32Up.size : Lane32Up → Size
  | .b32 | .single => .b32
  | .b64 | .double => .b64

abbrev Precision.lane : Precision → Size
  | .half | .bfloat16 => .b16
  | .single => .b32
  | .double => .b64

abbrev IeeePrecision.precision : IeeePrecision → Precision
  | .half => .half
  | .single => .single
  | .double => .double

abbrev SsePrecision.ieee : SsePrecision → IeeePrecision
  | .single => .single
  | .double => .double

abbrev SsePrecision.precision (p : SsePrecision) : Precision := p.ieee.precision

def Conversion.source : Conversion → Size
  | .float src _ | .toInt _ src _ _ => src.precision.lane
  | .toSaturated src _ _ => src.precision.lane
  | .toByte _ src _ => src.lane

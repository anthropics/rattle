-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Ieee
public import X86.Syntax.Simd

/-! Formats by name, and what a comparison raises and sets. -/

@[expose] public section
namespace X86
namespace Insn

abbrev Precision.format : Precision → FloatFormat
  | .half => Ieee.half
  | .single => Ieee.single
  | .double => Ieee.double
  | .bfloat16 => Ieee.bfloat16

def CompareKind.invalidOn : CompareKind → FloatValue → Bool
  | .quiet => Ieee.isSignaling
  | .signaling => Ieee.isNan

/-- The exceptions of comparing `a` with `b`. -/
def CompareKind.raises (kind : CompareKind) (t : FloatFormat) (a b : FloatValue) :
    List FloatException :=
  if Ieee.isNan a || Ieee.isNan b then Ieee.raisedIf (kind.invalidOn a || kind.invalidOn b) .invalid
  else Ieee.raisedIf (Ieee.subnormal t a || Ieee.subnormal t b) .denormal

/-- `x` if it compares to `y` as `wanted`, and otherwise `y`, even if that is a NaN. -/
def pickFloat (wanted : FloatOrder) (t : FloatFormat) (c : Mxcsr) (x y : Bits t.width) :














           af := false, sf := false, of := false }
    FloatResult 1 :=
    FloatResult t.width :=
    List FloatException :=
    zf := order == .equal, of := order != .greater, sf := order == .equal || order == .unordered }
   CompareKind.signaling.raises t a b⟩
  else Ieee.raisedIf (Ieee.subnormal t a || Ieee.subnormal t b) .denormal
  if Ieee.isNan a || Ieee.isNan b then Ieee.raisedIf (kind.invalidOn a || kind.invalidOn b) .invalid
  let a := Ieee.unpack t c x
  let a := Ieee.unpack t c x
  let b := Ieee.unpack t c y
  let b := Ieee.unpack t c y
  let nan := order == .unordered
  { f with cf := nan || order == .less, pf := nan, zf := nan || order == .equal
  { order.flags f with
  | .bfloat16 => Ieee.bfloat16
  | .double => Ieee.double
  | .equal => q.equal
  | .greater => q.greater
  | .half => Ieee.half
  | .less => q.less
  | .quiet => Ieee.isSignaling
  | .signaling => Ieee.isNan
  | .single => Ieee.single
  | .unordered => q.unordered
  ⟨Bits.ofBool 1 (q.answer (Ieee.compare a b)), q.kind.raises t a b⟩
  ⟨Ieee.asRead t c (if Ieee.compare a b == wanted then x else y),
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Formats by name, and what a comparison raises and sets. -/
/-- `x` if it compares to `y` as `wanted`, and otherwise `y`, even if that is a NaN. -/
/-- The exceptions of comparing `a` with `b`. -/
/-- Unsigned conditions test for greater and signed ones for less; both fail on a NaN. -/
@[expose] public section
abbrev Precision.format : Precision → FloatFormat
def CompareKind.invalidOn : CompareKind → FloatValue → Bool
def CompareKind.raises (kind : CompareKind) (t : FloatFormat) (a b : FloatValue) :
def FloatOrder.extendedFlags (order : FloatOrder) (f : Flags) : Flags :=
def FloatOrder.flags (order : FloatOrder) (f : Flags) : Flags :=
def FloatPredicate.answer (q : FloatPredicate) : FloatOrder → Bool
def FloatPredicate.bit (q : FloatPredicate) (t : FloatFormat) (c : Mxcsr) (x y : Bits t.width) :
def pickFloat (wanted : FloatOrder) (t : FloatFormat) (c : Mxcsr) (x y : Bits t.width) :
end Insn
end X86
module
namespace Insn
namespace X86
public import X86.Arith.Ieee
public import X86.Syntax.Simd

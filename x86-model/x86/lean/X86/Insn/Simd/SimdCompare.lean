








      conflicts lane.bits x
      predicate.holds (a.lane lane.bits i) (b.lane lane.bits i)
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ _ _ x =>
    let (a, b) ← readPair (.whole .evex length lane.size) left right
    let (a, b) ← readPair (.whole .vex length.length lane.size) left right.source
    let (a, b) ← readPair (form.shape Empty.elim .b64) left right.source
    let (a, b) ← readPair (v.shape lane) v.left v.right
    setTestFlags (signBits lane.bits a) (signBits lane.bits b)
    setTestFlags a b
    writeBits (v.shape lane) v.dst fun i =>
    writeMask ⟨pair ++ 0#1⟩ (occursIn lane.bits a b)
    writeMask ⟨pair ++ 1#1⟩ (occursIn lane.bits b a)
    zipLanes lane.bits (fun x y => filled lane.bits (predicate.holds x y)) a b
    { f with zf, cf, pf := false, af := false, sf := false, of := false }
  setFlags fun f =>
  v.run (Packed.operands Empty.elim lane) Shape.faultSuppression fun _ _ a b =>
  | .pcmpeq lane v => compareLanes .equal lane v
  | .pcmpgt lane v => compareLanes .greater lane v
  | .pcmpstr encoding left right control => control.run encoding left right
  | .ptest form left right => do
  | .vp2intersect lane length pair left right => do
  | .vpcmp predicate lane v => do  -- VPCMP VPTESTM VPTESTNM
  | .vpconflict lane v =>
  | .vtest lane length left right => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Comparison of integer lanes and strings. -/
/-- ZF: no bit of `b` is in `a`. CF: every bit of `b` is in `a`. -/
@[expose] public section
def compareLanes (predicate : IntPredicate) (lane : Size) (v : OrMmx (Packed Empty)) : Sem Unit :=
def setTestFlags (a b : Bits n) : Sem Unit := setZeroCarry (a &&& b == 0#n) (a &&& b == b)
def setZeroCarry (zf cf : Bool) : Sem Unit :=
def SimdCompare.run : SimdCompare → Sem Unit
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Packed
public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.StrCompare
variable {n : Nat}

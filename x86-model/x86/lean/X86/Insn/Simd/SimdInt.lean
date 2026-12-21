-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Syntax.Simd
public import X86.Arith.Packed
public import X86.Syntax.LaneSize

/-! Integer arithmetic and logic on lanes. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- Inactive words of memory are not read, except under `wordShiftReadsAll`. -/
def Shifted.source : Shifted → Size16Up → Sem (Shape → Shape)
  | .evex _ (.merge _) _ (.mem _), .b16 | .evex _ (.zero _) _ (.mem _), .b16 => do
    pure (if ← shows .wordShiftReadsAll then Shape.noFaultSuppression else Shape.faultSuppression)
  | _, _ => pure Shape.faultSuppression

/-- A shift count is 128 bits at every vector length, and is read whatever the mask. -/
def Shape.mem128 (s : Shape) : Shape := { s.noFaultSuppression with length := .v128 }

/-- `f` takes a lane of the old destination and of each source. -/
def runTernary (lane : Size) (v : Packed VecSource)
    (f : (old left right : Bits lane.bits) → Bits lane.bits) : Sem Unit :=
  (v.operands id lane).run Shape.faultSuppression fun _ => zipLanes3 lane.bits f

def SimdInt.run : SimdInt → Sem Unit
  | .binary op lane v =>
    v.run (Packed.operands id lane) Shape.faultSuppression fun _ _ =>
      zipLanes lane.bits fun a b => op.apply a b
  | .floatLogic op p v =>
    (v.operands id p.precision.lane).run Shape.faultSuppression fun _ _ =>

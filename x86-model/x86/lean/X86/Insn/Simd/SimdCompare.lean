-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.StrCompare
public import X86.Arith.Packed

/-! Comparison of integer lanes and strings. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

def setZeroCarry (zf cf : Bool) : Sem Unit :=
  setFlags fun f =>
    { f with zf, cf, pf := false, af := false, sf := false, of := false }

/-- ZF: no bit of `b` is in `a`. CF: every bit of `b` is in `a`. -/
def setTestFlags (a b : Bits n) : Sem Unit := setZeroCarry (a &&& b == 0#n) (a &&& b == b)

def compareLanes (predicate : IntPredicate) (lane : Size) (v : OrMmx (Packed Empty)) : Sem Unit :=
  v.run (Packed.operands Empty.elim lane) Shape.faultSuppression fun _ _ a b =>

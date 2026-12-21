-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.SimdCompare
public import X86.Arith.Shuffle

/-! Mask registers. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

def readLowMask (m : Nat) (k : KReg) : Sem (Bits m) := do return Bits.zext m (← readMask k)

def writeLowMask (k : KReg) (x : Bits n) : Sem Unit := writeMask k (Bits.zext 64 x)

def MaskMove.run (size : Size) : MaskMove → Sem Unit
  | .copy dst src => do writeLowMask dst (← readLowMask size.bits src)
  | .fromGpr dst src => do writeLowMask dst (← readGpr size src)
  | .toGpr dst src => do writeGprZx dst (← readLowMask size.bits src)
  | .fromMem dst src => do writeLowMask dst (← readMem size src)
  | .toMem dst src => do writeMem size dst (← readLowMask size.bits src)


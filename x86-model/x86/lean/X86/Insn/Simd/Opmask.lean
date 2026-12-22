








    let k ← readMask src
    let x := (← readLowMask size.bits left) ||| (← readLowMask size.bits right)
    setTestFlags (← readLowMask size.bits left) (← readLowMask size.bits right)
    setZeroCarry (x == 0#size.bits) (x == Bits.allOnes size.bits)
    writeLowMask dst ((← readLowMask half.size.bits high) ++ (← readLowMask half.size.bits low))
    writeLowMask dst (direction.shift (← readLowMask size.bits src) count.toNat)
    writeLowMask dst (op.apply (← readLowMask size.bits left) (← readLowMask size.bits right))
    writeMask dst (signBits lane.bits (← readVec length.bits src))
    writeVec .evex dst (Bits.ofLanes length.bits lane.bits fun i => filled lane.bits (k.bit i))
    writeVec .evex dst (replicate length.bits (Bits.zext 32 (← readLowMask 16 src)))
    writeVec .evex dst (replicate length.bits (Bits.zext 64 (← readLowMask 8 src)))
  | .binary op size dst left right => do
  | .copy dst src => do writeLowMask dst (← readLowMask size.bits src)
  | .fromGpr dst src => do writeLowMask dst (← readGpr size src)
  | .fromMem dst src => do writeLowMask dst (← readMem size src)
  | .kmov size operands => operands.run size
  | .knot size dst src => do writeLowMask dst (~~~(← readLowMask size.bits src))
  | .kortest size left right => do
  | .kshift direction size dst src count => do
  | .ktest size left right => do
  | .kunpck half dst high low => do
  | .maskToLanes lane length dst src => do
  | .signsToMask lane length dst src => do
  | .toGpr dst src => do writeGprZx dst (← readLowMask size.bits src)
  | .toMem dst src => do writeMem size dst (← readLowMask size.bits src)
  | .vpbroadcastmb2q length dst src => do
  | .vpbroadcastmw2d length dst src => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Mask registers. -/
@[expose] public section
def MaskMove.run (size : Size) : MaskMove → Sem Unit
def Opmask.run : Opmask → Sem Unit
def readLowMask (m : Nat) (k : KReg) : Sem (Bits m) := do return Bits.zext m (← readMask k)
def writeLowMask (k : KReg) (x : Bits n) : Sem Unit := writeMask k (Bits.zext 64 x)
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Shuffle
public import X86.Insn.Simd.SimdCompare
variable {n : Nat}

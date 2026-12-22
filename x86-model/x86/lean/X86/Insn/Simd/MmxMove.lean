






    (unlessShown .mmxFaultKeepsTop (persist resetTop))
    dst.write size.size (Bits.zext size.bits (← readMmx src))
    streamSelectedBytes seg addressSize (← readMmx src) (← readMmx mask)
    writeMmx dst (Bits.zext 64 (← loadForMmx (src.read size.size)))
    writeMmx dst (setLaneAt index.toNat (← readMmx dst) (← loadForMmx (src.read .b16)))
  instr.beforeStore
  match instr with
  when ((← quirk .mmxStoreResetsTopFirst) && (← startRegs).x87.status.top != 0#3)
  | .maskmovq _ _ _ _ => unlessShown .maskmovqFaultKeepsX87 (persist enterMmx)
  | .maskmovq seg addressSize src mask => do
  | .movdq2q dst src => do writeMmx dst (← readVec 64 src)
  | .movFromInt size dst src => do  -- MOVD MOVQ
  | .movntq dst src => do streamTo dst (← readMmx src)
  | .movq dst src => do writeMmx dst (← readMmx src)
  | .movq2dq dst src => do writeVec .legacy dst (Bits.zext 128 (← readMmx src))
  | .movToInt _ (.mem _) _ | .movntq _ _ => resetTopFirst
  | .movToInt size dst src => do  -- MOVD MOVQ
  | .pextrw dst src index => do writeGprZx dst (laneAt 16 index.toNat (← readMmx src))
  | .pinsrw dst src index => do
  | .pmovmskb dst src => do setGpr dst (signBits 8 (← readMmx src))
  | _ => pure ()
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Moves to and from MMX registers. -/
/-- Changes to x87 state that outlast a fault of the store. -/
@[expose] public section
def MmxMove.beforeStore : MmxMove → Sem Unit
def MmxMove.run (instr : MmxMove) : Sem Unit := do
def resetTopFirst : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.SimdMove

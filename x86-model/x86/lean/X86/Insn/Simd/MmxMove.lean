-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.SimdMove

/-! Moves to and from MMX registers. -/

@[expose] public section
namespace X86.Insn
open Sem

def resetTopFirst : Sem Unit := do
  when ((← quirk .mmxStoreResetsTopFirst) && (← startRegs).x87.status.top != 0#3)
    (unlessShown .mmxFaultKeepsTop (persist resetTop))

/-- Changes to x87 state that outlast a fault of the store. -/
def MmxMove.beforeStore : MmxMove → Sem Unit
  | .movToInt _ (.mem _) _ | .movntq _ _ => resetTopFirst
  | .maskmovq _ _ _ _ => unlessShown .maskmovqFaultKeepsX87 (persist enterMmx)

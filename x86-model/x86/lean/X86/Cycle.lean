-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Decoder
public import X86.Decode.Extent
public import X86.Insn.Instr
public import X86.Insn.StepTrap
public import X86.Fetch

/-! One instruction cycle: fetch bytes at the instruction pointer, decode them, and run. -/

@[expose] public section
namespace X86
open Decode Sem

/-- A virtual interrupt is both pending and enabled. SDM 3A 2.3, 3B 23.3.2 and 23.4 and APM 2 8.10
differ on when this faults, so the test is wide. -/
def virtualInterruptDue (r : Regs) : Bool :=
  r.systemFlags.vif && r.systemFlags.vip && r.inUserMode
    && (r.cr4.pvi || (r.cr4.vme && !r.in64BitMode))

def virtualInterruptChoice (r : Regs) : Choice :=
  if r.inV86Mode && !r.cr4.vme then .pviCoversV86
  else if !r.inV86Mode && !r.cr4.pvi then .vmeCoversProtectedMode
  else .vipFaults

/-- The fault for a virtual interrupt comes after a trap that is due. -/
def beforeFetch (r : Regs) : Sem Unit := do
  let trapFirst := r.trapDue && r.interruptShadow == .none
  whenShownIf (virtualInterruptChoice r) (virtualInterruptDue r && !trapFirst) gp
  checkBreakpoints


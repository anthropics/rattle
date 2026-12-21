-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Insn.X87.Wait

/-! MMX operands. An MMX instruction marks every x87 register in use and resets the stack top.
SDM 3A 15.2, APM 1 5.12. -/

@[expose] public section
namespace X86.Insn
open Sem

def resetTop (r : Regs) : Regs :=
  { r with x87.status.top := 0#3 }

def enterMmx (r : Regs) : Regs :=
  resetTop { r with x87.inUse := Table.const true }

/-- SSSE3 acts as if CR0.NE were set (SDM 1 12.8.2). Here any MMX instruction may. -/
def beginMmx : Sem Unit := do
  let r ← regs
  udIf r.cr0.em
  nmIf r.cr0.ts
  whenShownIf .errorSignalFree (r.x87.pending && !r.cr0.ne) (raise .x87Error)
  x87Wait
  modifyRegs enterMmx

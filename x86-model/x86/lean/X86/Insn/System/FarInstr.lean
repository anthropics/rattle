-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.KernelEntry

/-! Far transfers, software interrupts and system calls. -/

@[expose] public section
namespace X86.Insn
open Sem

def FarInstr.run : FarInstr → Sem Unit
  | .jmpFar _ target => target.follow farJump
  | .callFar size target => target.follow (farCall size.size)
  | .retFar size popBytes => farReturn size.size popBytes
  | .int vector => execInt (.software .interrupt vector)

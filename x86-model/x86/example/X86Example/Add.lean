-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86

/-! One instruction: its meaning, and its bytes. -/

open X86

/-- `add rax, rcx` -/
def add : Instr :=
  .arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rax) (.reg (.low .rcx)))) .set)


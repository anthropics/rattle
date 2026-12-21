-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Arith.Scalar

/-! Correcting a binary result to decimal digits. -/

@[expose] public section
namespace X86.Insn
open Sem

def lowDigitCarries : Sem Bool := do
  pure (9 <ᵇ Bits.field (← gpr .rax) 0 4 || (← regs).flags.af)

def Adjusted.carries : Adjusted → Sem Bool
  | .sum => lowDigitCarries

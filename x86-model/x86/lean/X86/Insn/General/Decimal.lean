







    let low ← lowDigitCarries
    pure (low || (← showsIf .aasTestsByte (!low && 9 <ᵇ Bits.field (← gpr .rax) 0 8)))
  let apart := x.splice 8 (result.apply (← readReg (.high .ah)) (Bits.ofBool 8 carry))
  let old ← readGpr .b16 .rax
  let x := result.apply (← readGpr .b16 .rax) (if carry then 0x106#16 else 0#16)
  pure (9 <ᵇ Bits.field (← gpr .rax) 0 4 || (← regs).flags.af)
  pure (if ← showsIf .digitsApart (apart != x) then apart else x)
  setFlags (resultFlags low)
  undefine u [old, Bits.zext 16 base] [.cf, .af, .of]
  writeGpr .b16 .rax (high ++ low)
  | .difference => do
  | .sum => lowDigitCarries
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Correcting a binary result to decimal digits. -/
/-- AX after AAA or AAS, before the upper digit of AL is cleared. -/
/-- The flags follow the low digit. -/
@[expose] public section
def Adjusted.carries : Adjusted → Sem Bool
def Adjusted.digits (result : Adjusted) (carry : Bool) : Sem (Bits 16) := do
def lowDigitCarries : Sem Bool := do
def setDigits (u : ChipResult) (base high low : Bits 8) : Sem Unit := do
end X86.Insn
module
namespace X86.Insn
open Sem
public import X86.Arith.Scalar
public import X86.Insn.ReadWrite

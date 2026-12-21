-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.FlagChange

/-! Shifts and rotates. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {size : Size}

/-- CF and OF after a shift or rotate of `a` to `x` by a count other than zero. -/
def movedFlags (a x : Bits n) (carry : Bool) (f : Flags) : Flags :=
  { f with cf := carry, of := Bits.msb a != Bits.msb x }

def rotateFlags (u : ChipResult) (a x : Bits n) (k : Nat) (carry : Bool) : FlagChange :=
  if k == 1 then .exact (movedFlags a x carry)
  else .leaving (movedFlags a x carry) [.of] u [a, x, Bits.ofNat n k]

/-- AF is undefined, and so are CF and OF if said so. OF is defined for a count of one. -/
def shiftFlags (u : ChipResult) (a x : Bits n) (k : Nat) (carry : Bool)
    (freeCarry freeOverflow : Bool) : FlagChange :=
  let cf := if freeCarry then [Flag.cf] else []
  let of := if freeOverflow && k != 1 then [Flag.of] else []
  .leaving (fun f => resultFlags x (movedFlags a x carry f)) (.af :: cf ++ of) u
    [a, x, Bits.ofNat n k]

/-- Whether the processor leaves one more flag undefined: CF after a long shift, OF after SAR. -/
def ShiftOp.loose (n k : Nat) : ShiftOp → Sem Bool
  | .rol | .ror => pure false
  | .shl | .shr => do return n ≤ᵇ k && (← quirk .longShiftFreesCarry)
  | .sar => shows .sarFreesOverflow

/-- A `direct` shift is of a register by a constant. -/
def ShiftOp.flags (a x : Bits n) (k : Nat) (carry direct loose : Bool) : ShiftOp → FlagChange
  | .rol => rotateFlags (if direct then .rolImm else .rol) a x k carry
  | .ror => rotateFlags (if direct then .rorImm else .ror) a x k carry
  | .shl => shiftFlags .shl a x k carry loose true
  | .shr => shiftFlags .shr a x k carry loose true
  | .sar => shiftFlags .sar a x k carry false loose

def ShiftCount.masked (count : ShiftCount) (size : Size) : Sem Nat := do
  pure (Bits.field (← count.read) 0 (countBits size))

def ShiftCount.isDirect : ShiftCount → Ndd (RegMem size) (RegMem size) → Bool
  | .imm _, .inPlace (.reg _) | .imm _, .into _ (.reg _) => true
  | _, _ => false

def ShiftCount.isConstant : ShiftCount → Bool

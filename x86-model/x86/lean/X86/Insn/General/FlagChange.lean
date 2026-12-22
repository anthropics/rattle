








      (operands : List (Bits n))
    setFlags set
    undefine u operands undefined
  .leaving id [.cf, .pf, .af, .zf, .sf, .of] u operands
  /-- Some flags are undefined; `u` is the processor's function from the operands to them. -/
  | .exact set => setFlags set
  | .keep => pure ()
  | .leaving set undefined u operands => do
  | .set => change.write
  | exact (set : Flags → Flags)
  | leaving (set : Flags → Flags) (undefined : List Flag) (u : ChipResult) {n : Nat}
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Setting flags, some of them undefined. -/
/-- What an operation does to the flags. -/
@[expose] public section
def FlagChange.write : FlagChange → Sem Unit
def FlagEffect.write (change : FlagChange) : FlagEffect → Sem Unit
def undefinedFlags (u : ChipResult) (operands : List (Bits n)) : FlagChange :=
end X86.Insn
inductive FlagChange
module
namespace X86.Insn
open Sem
public import X86.Arith.Scalar
public import X86.Insn.ReadWrite
variable {n : Nat}

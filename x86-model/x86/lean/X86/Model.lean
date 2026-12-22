





  machine (isaWithin subset) cfg
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The model: the machine of `Machine/Step` over the instruction set of `Isa`. `Reset` and
/-- The machine that is stuck on encodings outside `subset`. -/
/-- The machine that runs every modelled instruction. -/
@[expose] public section
`Machine/Fresh` say where runs begin, `Machine/Outcome` how they end, `Machine/Fair` which are fair,
`Theory/Theorems` what is proved, and `Chip/Claim` what is claimed of real systems. -/
def x86 {n : Nat} (cfg : Config n) : Lts (Label n) (X86Machine n) := machine x86Isa cfg
def x86Within {n : Nat} (subset : InstrSet) (cfg : Config n) : Lts (Label n) (X86Machine n) :=
end X86
module
namespace X86
public import X86.Decode.Encodable
public import X86.Isa
public import X86.Machine.Outcome
public import X86.Reset

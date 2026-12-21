-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Encodable
public import X86.Isa
public import X86.Machine.Outcome
public import X86.Reset

/-! The model: the machine of `Machine/Step` over the instruction set of `Isa`. `Reset` and
`Machine/Fresh` say where runs begin, `Machine/Outcome` how they end, `Machine/Fair` which are fair,
`Theory/Theorems` what is proved, and `Chip/Claim` what is claimed of real systems. -/

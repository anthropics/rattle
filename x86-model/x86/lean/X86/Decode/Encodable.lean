-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Decoder

/-! The decoder as a function of bytes. Not every `Instr` has an encoding. -/

@[expose] public section
namespace X86

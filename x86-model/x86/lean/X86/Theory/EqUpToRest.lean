-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Outcome

/-! States that differ only in what is left of the instructions under way. -/

@[expose] public section
namespace X86

/-- Equal, or running with different remains of an instruction. -/
inductive Processor.EqUpToRest (c : Processor) : Processor → Prop

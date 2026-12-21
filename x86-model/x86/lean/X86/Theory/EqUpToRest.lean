





      EqUpToRest c { c with status := .running entry other }
  mem : s.mem = t.mem
  outcome : s.outcome = t.outcome
  platform : s.platform = t.platform
  processors : ∀ i, (s.processors.get i).EqUpToRest (t.processors.get i)
  | running {entry : EntryPoint} {rest other : Prog Regs} (busy : c.status = .running entry rest) :
  | same : EqUpToRest c c
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! States that differ only in what is left of the instructions under way. -/
/-- Equal but for what remains of unfinished instructions, and with the same outcome. -/
/-- Equal, or running with different remains of an instruction. -/
@[expose] public section
end X86
inductive Processor.EqUpToRest (c : Processor) : Processor → Prop
module
namespace X86
public import X86.Machine.Outcome
structure Machine.EqUpToRest {n : Nat} (s t : X86Machine n) : Prop where








    ∀ i, (t.threads.get i).EqUpToRest (s.threads.get i)
  t = { s with machine := t.machine } ∧ t.machine.EqUpToRest s.machine
  t = { s with threads := t.threads } ∧ t.threads.length = s.threads.length ∧
  | running (r : Regs) (d : Bool) (t u : Prog Regs) : EqUpToRest (.running r d t) (.running r d u)
  | same (t : Thread I κ) : EqUpToRest t t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! States that differ only in what is left of the instructions under way. -/
@[expose] public section
def Closed.EqUpToRest (t s : Closed I κ ω) : Prop :=
def UserMachine.EqUpToRest (t s : UserMachine I κ) : Prop :=
end X86.User
inductive Thread.EqUpToRest : Thread I κ → Thread I κ → Prop
module
namespace X86.User
public import X86User.Machine.Closed
variable {I : Interface} {κ ω : Type}

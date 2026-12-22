





    (W : World I ω) (s : Closed I κ ω)
  able : ∀ w task, W.willMove w task → ∃ w', W.Moves w task none w'
  Defined isa h K W s ∧ Lts.Always (Closed.Step isa h K W) s fun t => allowed t.world t.trace
  still : ∀ w task a w', ¬ W.Moves w task (some a) w'
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What the program logic proves of a process, and what it needs of the world. -/
/-- `Defined`, and every world and trace so far is allowed. -/
/-- It never acts on the process, and can take the steps it owes. -/
@[expose] public section
def Always (allowed : ω → List (Event I) → Prop) : Prop :=
end X86.User
module
namespace X86.User
public import X86User.Machine.Properties
structure World.Passive (W : World I ω) : Prop where
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)

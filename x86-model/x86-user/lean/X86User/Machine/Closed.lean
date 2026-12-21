-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Step
public import X86User.Machine.World

/-! A machine in a world. A step with an event is taken by both, any other step by one. -/

@[expose] public section
namespace X86.User

/-- A machine, the state of its world, and what passed between them. -/
structure Closed (I : Interface) (κ ω : Type) extends machine : UserMachine I κ where
  world : ω
  /-- The events so far, oldest first. -/
  trace : List (Event I)

/-- What the step counts as for fairness, and the task of the world that takes it, if any. -/
structure Closed.Label where

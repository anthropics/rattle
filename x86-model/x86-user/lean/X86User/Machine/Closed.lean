







      (machine : User.Step isa h K s.machine (l, some e) p)
      (step : User.Step isa h K s.machine (l, none) p) :
      (step : W.Step s.world (task, none) w) : Step ⟨.background, task⟩ { s with world := w }
      (world : W.Step s.world (task, some e) w) :
      Step ⟨l, none⟩ { s with machine := p }
      Step ⟨l, task⟩ ⟨p, w, s.trace ++ [e]⟩
    (W : World I ω) (s : Closed I κ ω)
  /-- Only until the last process ends. -/
  /-- The events so far, oldest first. -/
  /-- The machine shows no event after the last process ends. -/
  activity : Activity
  task : Option Nat
  trace : List (Event I)
  world : ω
  | ofMachine {l : Activity} {p : UserMachine I κ}
  | ofWorld {task : Option Nat} {w : ω} (running : s.status = none)
  | sync {l : Activity} {task : Option Nat} {e : Event I} {p : UserMachine I κ} {w : ω}
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A machine in a world. A step with an event is taken by both, any other step by one. -/
/-- A machine, the state of its world, and what passed between them. -/
/-- What the step counts as for fairness, and the task of the world that takes it, if any. -/
@[expose] public section
end X86.User
inductive Closed.Step : Closed.Label → Closed I κ ω → Prop
module
namespace X86.User
public import X86User.Machine.Step
public import X86User.Machine.World
structure Closed (I : Interface) (κ ω : Type) extends machine : UserMachine I κ where
structure Closed.Label where
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)

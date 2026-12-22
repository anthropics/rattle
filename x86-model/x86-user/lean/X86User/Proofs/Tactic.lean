




  goal.assign (← Meta.mkExpectedTypeHint proof (← goal.getType))
  let proof ← Meta.mkAppM ``eagerReduce #[← Meta.mkEqRefl a]
  let_expr Eq _ a _ := ← goal.getType' | throwError "the goal is not an equation"
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A tactic for equations that hold by evaluation. -/
/-- Closes `a = b` with `Eq.refl a`. Only the kernel checks it, by evaluating both sides. -/
@[expose] public section
elab "kernel_rfl" : tactic => liftMetaFinishingTactic fun goal => do
end X86.User
module
namespace X86.User
open Lean Elab Tactic in
public meta import Lean.Elab.Tactic.Basic

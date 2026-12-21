-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.State

/-! When the process of a thread is the current one. -/

@[expose] public section
namespace X86.User.Linux
variable {i : Nat} {x y : State}

def runsIn (i : Nat) (space : Space) : Bool := space.users.any (·.threads.contains i)

theorem switchTo_own (own : x.threads.contains i = true) : switchTo i x = x := by
  simp only [switchTo, onProcessOf, onProcess, State.focus, State.spaces, List.find?_cons,
    List.any_cons, own, Bool.true_or, bind, Option.bind_some, List.eraseP_cons, cond_true]
  rfl

theorem switchTo_none (none : x.spaces.find? (runsIn i) = none) : switchTo i x = x := by
  erw [switchTo, onProcessOf, onProcess, State.focus, none]
  rfl

theorem switchTo_found {space} (found : x.spaces.find? (runsIn i) = some space) :

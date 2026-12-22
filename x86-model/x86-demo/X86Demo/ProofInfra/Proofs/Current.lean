









      sharers, others, threads] using found
    (List.find?_isSome.2 (List.any_eq_true.1 (List.find?_some found :)))
    (switchTo i x).threads.contains i = true := by
    (threads : y.threads = x.threads) (current : switchTo i x = x) : switchTo i y = y := by
    List.any_cons, own, Bool.true_or, bind, Option.bind_some, List.eraseP_cons, cond_true]
    refine switchTo_none ?_
    simpa only [State.spaces, List.find?_eq_none, List.forall_mem_cons, runsIn, List.any_cons,
  case true => exact switchTo_own own
  cases found : x.spaces.find? (runsIn i) with
  cases own : x.threads.contains i
  erw [switchTo, onProcessOf, onProcess, State.focus, found]
  erw [switchTo, onProcessOf, onProcess, State.focus, none]
  exact (List.find?_some user :)
  exact switchTo_none (by simp_all [-List.contains_eq_mem, State.alone, State.spaces, runsIn])
  have ⟨_, user⟩ := Option.isSome_iff_exists.1
  rfl
  rfl
  simp only [bind, Option.bind_some, user]
  simp only [switchTo, onProcessOf, onProcess, State.focus, State.spaces, List.find?_cons,
  | none =>
  | some => exact switchTo_own (threads ▸ current ▸ switchTo_found found)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! When the process of a thread is the current one. -/
/-- The process stays current if no process gains or loses a thread. -/
@[expose] public section
def runsIn (i : Nat) (space : Space) : Bool := space.users.any (·.threads.contains i)
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.State
theorem switchTo_alone (alone : x.alone = true) : switchTo i x = x := by
theorem switchTo_found {space} (found : x.spaces.find? (runsIn i) = some space) :
theorem switchTo_kept (sharers : y.sharers = x.sharers) (others : y.otherSpaces = x.otherSpaces)
theorem switchTo_none (none : x.spaces.find? (runsIn i) = none) : switchTo i x = x := by
theorem switchTo_own (own : x.threads.contains i = true) : switchTo i x = x := by
variable {i : Nat} {x y : State}

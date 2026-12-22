






      (dropPrefetched m drops).prefetched :=
      (fun p => .ofPatched (p.1.refill (dropPrefetched m drops).prefetched.get))
      fun p q _ => (refill_drop m drops p).trans (refill_drop m drops q).symm }
    (p : { p : Patched _ _ // p.get = m.prefetched.lookup }) :
    cases a
    have empty : m.prefetched.get a = [] := (congrFun p.2 a).symm.trans empty
    prefetched := Quot.liftOn m.prefetched.stored
    Table.ofPatched (p.1.refill (dropPrefetched m drops).prefetched.get) =
    · exact congrArg (List.filter _) empty
    · exact empty
  exact congrArg ({ m with prefetched := · }) (refill_drop m drops p).symm
  funext m drops
  obtain ⟨p⟩ := m.prefetched.stored
  rw [drop]
  Table.ext _ _ fun a => p.1.get_refill _ a fun empty => by
  { m with
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What compiled code runs in place of `dropPrefetched`. Lean only. -/
@[csimp] theorem dropPrefetched_eq : @dropPrefetched = @drop := by
@[expose] public section
def drop (m : Memory Nat) (drops : Nat → Nat → Bool) : Memory Nat :=
end X86.User.Compiled
module
namespace X86.User.Compiled
public import X86User.Machine.Step
theorem refill_drop (m : Memory Nat) (drops)

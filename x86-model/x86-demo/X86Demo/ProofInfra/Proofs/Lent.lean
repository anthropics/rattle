-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Queue

/-! More about bytes pinned to the kernel. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type} {K : Kernel I κ} {s : UserMachine I κ} {i : Nat} {a : PAddr}

theorem UserMachine.Unknown.lends {kind loc} (free : s.Unknown K a)
    (covers : (s.space K).Permits kind loc) (inside : a ∈ loc) : s.Pins a :=
  free.elim mem_lent.1 fun lacks => (covers a inside).elim fun la e => (lacks.1 kind la e).elim

theorem unpinned (none : ∀ j, (s.threads.get j).pinned = []) : ¬ s.Pins a :=
  fun ⟨j, _, held, _⟩ => nomatch none j ▸ held

theorem not_contests {j x} (absent : s.threads.get j = .absent)
    (drained : s.mem.drained (.processor j) = true) : s.contests K j a x = false := by
  simp [UserMachine.contests, absent, Thread.updates, Thread.pinnedForWrite, Thread.pinned,

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Invariant

/-! A lone thread that follows a plan is safe. It ends if the plan does and it may not wait. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ σ ω : Type} {s t : Closed I κ ω}

theorem overlap_nil (loc : Loc) : overlap loc [] = false := by simp [overlap]

theorem not_races {K : Kernel I κ} {s : UserMachine I κ} {j junk loan}
    (absent : s.threads.get j = .absent) (drained : s.mem.drained (.processor j) = true) :
    s.racesWith K j junk loan = false := by
  simp [UserMachine.racesWith, absent, Thread.accesses, Thread.updates, overlap_nil, Memory.avoids,
    Memory.pending, Memory.drained_iff.1 drained]

namespace Follower
variable {T : Follower I κ σ ω} {x : σ} {d : Bool} {seen : Contents}

theorem Owes.covered {v thread} (owes : T.Owes x d v thread) :
    thread.Modelled T.K (T.K.viewOf T.i v.kernel) T.i := by
  cases thread with
  | absent => trivial
  | ready => trivial
  | running _ _ rest =>
    rw [owes.1]
    cases rest with
    | ret => exact owes.2.1
    | exit x => cases x <;> first | exact owes.2 | trivial
    | ask => exact .inl owes.2.1
  | inKernel _ rest =>
    rw [owes.2.1.2]
    have intact := Kernel.all_intact_reach owes.2.1.1
    cases rest with
    | ret => exact intact
    | exit how =>
      cases how with
      | fail | unmodelled => exact owes.2.2
      | thread => exact intact
    | ask q =>
      cases q with
      | choose => exact ⟨T.follows.answers _, intact⟩
      | rmw | exec => exact owes.2.2.elim
      | pinRead | pin | pinLoose | load | store =>
        exact Bool.and_eq_true_iff.2 ⟨(Bool.and_true _).trans
          (Kernel.accessible_reach (Bool.and_eq_true_iff.1 owes.2.2.1).1), intact⟩
      | _ => exact intact

theorem Holds.covered (holds : T.Holds x d s seen) : s.Modelled T.K T.W where
  machine.threads j := by
    by_cases own : j = T.i
    · exact own ▸ holds.owes.covered
    · exact holds.others j own ▸ trivial
  machine.raceFree i j _ apart := by
    by_cases own : j = T.i
    · rw [holds.others i (own ▸ apart)]
      rfl
    · have drained := holds.mem.drained (.processor j) fun e => own (Agent.processor.inj e)
      simp [not_races (holds.others j own) drained]
  describes j _ _ _ _ _ e := by
    cases holds.only e nofun
    exact ((holds.owing e).2.2.2 _ holds.after).1.1
  describesChange _ _ _ e := nomatch (holds.undisturbed _).symm.trans e
  promises.replies j _ _ _ _ _ e _ := by
    cases holds.only e nofun
    rw [UserMachine.seenBy_eq (holds.owing e).2.1.2]
    exact ((holds.owing e).2.2.2 _ holds.after).2.1
  promises.samples j _ _ x _ e := by
    cases holds.only e nofun
    cases x <;> exact (holds.owing e).2.2.elim

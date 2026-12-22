
















          (Kernel.accessible_reach (Bool.and_eq_true_iff.1 owes.2.2.1).1), intact⟩
        exact Bool.and_eq_true_iff.2 ⟨(Bool.and_true _).trans
      cases how with
      cases q with
      rfl
      simp [not_races (holds.others j own) drained]
      | _ => exact intact
      | choose => exact ⟨T.follows.answers _, intact⟩
      | fail | unmodelled => exact owes.2.2
      | pinRead | pin | pinLoose | load | store =>
      | rmw | exec => exact owes.2.2.elim
      | thread => exact intact
    (absent : s.threads.get j = .absent) (drained : s.mem.drained (.processor j) = true) :
    (inv : T.Inv x d (r.state t)) : ∃ u, (r.state u).status.isSome = true := by
    by_cases own : j = T.i
    by_cases own : j = T.i
    cases holds.only e nofun
    cases holds.only e nofun
    cases holds.only e nofun
    cases rest with
    cases rest with
    cases x <;> exact (holds.owing e).2.2.elim
    exact ((holds.owing e).2.2.2 _ holds.after).1.1
    exact ((holds.owing e).2.2.2 _ holds.after).1.2.resolve_right fun due => by simp [due] at waits
    exact ((holds.owing e).2.2.2 _ holds.after).2.1
    exact (holds.owing e).2.2.1.resolve_right (by simpa using waits)
    exact .inr (holds.idle step other)
    exact .inr ⟨y, true, next, seen, { holds with owes := ready ▸ owes }⟩
    have intact := Kernel.all_intact_reach owes.2.1.1
    intro d s l t ⟨_, holds⟩ step other
    intro s l t ⟨x, _, _, holds⟩ step
    Memory.pending, Memory.drained_iff.1 drained]
    obtain (finished | ⟨y, d, -, inv⟩) | ⟨d, inv⟩ := holds.step step
    obtain ⟨u, finished | ⟨y, _, next, inv⟩⟩ := (progress eager _).passes fair inv
    rw [owes.1]
    rw [owes.2.1.2]
    rw [UserMachine.seenBy_eq (holds.owing e).2.1.2]
    rw [UserMachine.seenBy_eq (holds.owing e).2.1.2] at waits
    s.racesWith K j junk loan = false := by
    T.goal.mayWait := by
    T.Past x s := by
    thread.Modelled T.K (T.K.viewOf T.i v.kernel) T.i := by
    | ask => exact .inl owes.2.1
    | ask q =>
    | exit how =>
    | exit x => cases x <;> first | exact owes.2 | trivial
    | ret => exact intact
    | ret => exact owes.2.1
    · exact .inl finished
    · exact .inr ⟨x, d, inv⟩
    · exact .inr ⟨y, d, inv⟩
    · exact holds.others j own ▸ trivial
    · exact ih y next inv
    · exact own ▸ holds.owes.covered
    · exact ⟨u, finished.ended⟩
    · have drained := holds.mem.drained (.processor j) fun e => own (Agent.processor.inj e)
    · rw [holds.others i (own ▸ apart)]
    ⟨none, (T.follows.quiet.able _ _ owes).imp fun _ moves => ⟨moves, rfl⟩⟩
    ⟨seen, alone.others, alone.running, alone.mem, allowed, after, ready ▸ owes⟩
  allowed := fun ⟨_, _, _, holds⟩ => holds.allowed
  cases alone.kernel
  cases alone.trace
  cases thread with
  covered := fun ⟨_, _, _, holds⟩ => holds.covered
  defined _ _ _ _ moves := absurd moves (T.follows.quiet.still _ _ _ _)
  delay := fun ⟨_, holds⟩ => holds.delay
  describes j _ _ _ _ _ e := by
  describesChange _ _ _ e := nomatch (holds.undisturbed _).symm.trans e
  eager := fun ⟨_, holds⟩ waits => eager (holds.waits waits)
  exact fun r fair => T.finishes eager fair ends (t := 0) (r.first.symm ▸ inv)
  have inv : T.Inv x true s :=
  have owes : T.Owes x true _ (.ready u) := .inr ⟨rfl, here⟩
  have partially := T.preserved.partially ⟨x, true, inv⟩
  induction ends generalizing d t with
  intro I κ σ ω isa h f K W goal p s i x u ⟨_, seen, _⟩ follows alone ready here allowed after
  Inv := T.Inv x
  let T : Follower I κ σ ω := ⟨isa, h, f, K, W, goal, i, p, follows⟩
  machine.raceFree i j _ apart := by
  machine.threads j := by
  next => cases waits
  next e =>
  next e =>
  next e => exact holds.owing e
  obtain ⟨y, next, here⟩ | ⟨delayed, -⟩ := holds.owing ready
  other := by
  Past := T.Past x
  promises.acts _ _ owes :=
  promises.replies j _ _ _ _ _ e _ := by
  promises.samples j _ _ x _ e := by
  refine ⟨T.preserved.always ⟨x, true, inv⟩, partially, fun eager ends => ⟨partially, ?_⟩⟩
  retire := fun ⟨_, holds⟩ => holds.retire
  retired := fun ⟨_, holds⟩ => holds.retired
  running := fun ⟨_, _, _, holds⟩ => holds.running
  simp [UserMachine.racesWith, absent, Thread.accesses, Thread.updates, overlap_nil, Memory.avoids,
  split at waits
  step := by
  unfold Closed.blocked at waits
  work := fun ⟨_, holds⟩ => holds.work
  worldRaceFree _ _ _ _ moves := absurd moves (T.follows.quiet.still _ _ _ _)
  | absent => trivial
  | inKernel _ rest =>
  | ready => trivial
  | running _ _ rest =>
  | step _ ih =>
  · cases delayed
  · have owes : T.Owes y true _ (.ready u) := .inr ⟨rfl, here⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A lone thread that follows a plan is safe. It ends if the plan does and it may not wait. -/
@[expose] public section
def progress (x : σ) : Progress T.isa T.h T.K T.W T.i where
end Follower
end X86.User
include eager
module
namespace Follower
namespace X86.User
public import X86Demo.ProofInfra.Proofs.Invariant
theorem adequate : Adequate := by
theorem finishes {r : Run T.isa T.h T.K T.W s} (fair : r.Fair) (ends : T.p.Ends x) {t}
theorem Holds.covered (holds : T.Holds x d s seen) : s.Modelled T.K T.W where
theorem Holds.retired {u} (holds : T.Holds x false s seen) (ready : s.threads.get T.i = .ready u) :
theorem Holds.waits (holds : T.Holds x d s seen) (waits : s.blocked T.K T.W T.i = true) :
theorem not_races {K : Kernel I κ} {s : UserMachine I κ} {j junk loan}
theorem overlap_nil (loc : Loc) : overlap loc [] = false := by simp [overlap]
theorem Owes.covered {v thread} (owes : T.Owes x d v thread) :
theorem preserved : Preserved T.isa T.h T.K T.W T.goal fun s => ∃ x d, T.Inv x d s where
variable (eager : ¬ T.goal.mayWait)
variable {I : Interface} {κ σ ω : Type} {s t : Closed I κ ω}
variable {T : Follower I κ σ ω} {x : σ} {d : Bool} {seen : Contents}

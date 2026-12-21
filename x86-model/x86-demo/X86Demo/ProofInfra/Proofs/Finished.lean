























    (calm : ∀ i, p.disturbed i = none)
    (inside : User.Step isa h K p (.background, some e) q) : ¬ W.Step w (k, some e) w' := by
    (kept.reaches start path).elim (·.allowed) kept.allowed⟩
    (shown : some e = x.map (Event.notice i)) :
    cases step with
    cases step with
    exact post
    W.Reachable trace w → W.Step w (k, none) w' → W.Reachable trace w'
    W.Reachable trace w → W.Step w (k, some e) w' → W.Reachable (trace ++ [e]) w'
    withNotice i trace x = trace ++ [e] := by
    withNotice i trace x = trace := by
    | _ => exact ⟨finished.threads, finished.allowed, finished.post⟩
    | act _ e => exact absurd e finished.over
    | contest _ _ race => cases finished.absent _ ▸ race
    | kernel e => cases (finished.absent _).symm.trans e
    | kernel e => cases (finished.absent _).symm.trans e
    | reread _ _ e => cases (finished.calm _).symm.trans e
    | user e step => cases step <;> cases (finished.absent _).symm.trans e
    | user e step => cases step; cases (finished.absent _).symm.trans e
  allowed : goal.allowed s.trace
  allowed : ∀ {s}, J s → goal.allowed s.trace
  cases inside with
  cases step with
  cases x <;> cases shown
  cases x <;> cases shown
  congrArg Option.isSome ended
  covered : ∀ {s}, J s → s.Modelled K W
  defined _ _ _ e := absurd e finished.over
  describes j _ _ _ _ _ e := nomatch (finished.absent j).symm.trans e
  describesChange j _ _ e := nomatch (finished.calm j).symm.trans e
  fun _ path => (kept.reaches start path).elim (·.covered) kept.covered
  fun e => nomatch ended.symm.trans e
  have ⟨_, ended, _⟩ := finished.post
  have ⟨_, ended, _⟩ := finished.post
  induction reaches with
  machine.raceFree i _ _ _ := finished.absent i ▸ rfl
  machine.threads j := finished.absent j ▸ trivial
  obtain ⟨-, -, _, same, post⟩ | holds := kept.reaches start path
  post : ∃ status, s.status = some status ∧ goal.post s.trace status
  promises.acts _ e := absurd e finished.over
  promises.replies j _ _ _ _ _ e := nomatch (finished.absent j).symm.trans e
  promises.samples j _ _ _ _ e := nomatch (finished.absent j).symm.trans e
  refine ⟨kept.safe start, fun t status path ended => ?_⟩
  rfl
  rfl
  running : ∀ {s}, J s → s.status = none
  step : ∀ {s l t}, J s → Closed.Step isa h K W s l t → goal.Finished t ∨ J t
  threads : s.threads = []
  worldRaceFree i _ _ _ _ _ := finished.absent i ▸ rfl
  {W : World I ω} {goal : TraceSpec I} {s t : Closed I κ ω}
  | act => exact fun | .act moves => quiet.still _ _ _ _ moves
  | ofMachine step =>
  | ofWorld e => exact absurd e finished.over
  | reread _ _ y => cases (calm _).symm.trans y
  | start => exact .inr start
  | step _ step ih => exact ih.elim (fun x => .inl (x.step step)) (kept.step · step)
  | sync step =>
  | user _ step => cases step
  | ⟨id, first, starts, path⟩, step => ⟨id, first, starts, path.event step⟩
  | ⟨id, first, starts, path⟩, step => ⟨id, first, starts, path.silent step⟩
  · cases ended.symm.trans (kept.running holds)
  · cases ended.symm.trans same
  ⟨kept.safe start, fun _ path =>
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! An invariant that holds until the process ends gives `Defined`, `Always` and `Partial`. -/
@[expose] public section
end Preserved
end TraceSpec.Finished
end X86.User
include finished
include kept start
module
namespace Preserved
namespace TraceSpec.Finished
namespace X86.User
public import X86Demo.ProofInfra.Wp
structure Preserved (J : Closed I κ ω → Prop) : Prop where
structure TraceSpec.Finished (goal : TraceSpec I) (s : Closed I κ ω) : Prop where
theorem absent (j) : s.threads.get j = .absent := finished.threads ▸ rfl
theorem always : Always isa h K W s fun _ => goal.allowed :=
theorem calm (j) : s.disturbed j = none := by rw [UserMachine.disturbed, finished.absent]
theorem covered : s.Modelled K W where
theorem ended : s.status.isSome = true :=
theorem over : s.status ≠ none :=
theorem partially : Partial isa h K W s fun _ => goal.post := by
theorem reaches (reaches : Reachable isa h K W s t) : goal.Finished t ∨ J t := by
theorem safe : Defined isa h K W s :=
theorem step {l} (step : Closed.Step isa h K W s l t) : goal.Finished t := by
theorem withNotice_none {i trace} {x : Option I.Notice} (shown : none = x.map (Event.notice i)) :
theorem withNotice_some {i trace e} {x : Option I.Notice}
theorem World.Passive.unheard {p q : UserMachine I κ} {w w' k e} (quiet : W.Passive)
theorem World.Reachable.event {trace w w' k e} :
theorem World.Reachable.silent {trace w w' k} :
variable (finished : goal.Finished s)
variable (isa h K W goal) in
variable {I : Interface} {κ ω : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
variable {J : Closed I κ ω → Prop} (kept : Preserved isa h K W goal J) (start : J s)

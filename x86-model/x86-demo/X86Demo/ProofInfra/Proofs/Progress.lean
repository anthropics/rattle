


















      exact .inr ((P.work inv step).imp_right (⟨·, idle⟩))
      obtain ⟨_, _⟩ := l
      obtain ⟨rfl, idle⟩ := alone.inKernel own now
    (fun u x => (rests x.1 x.2 (r.step u)).elim (.inl ⟨_, ·⟩) (.imp_left (⟨_, ·⟩)))
    (fun u ⟨_, inv⟩ => (step inv (r.step u)).imp_left (⟨_, ·⟩)) ⟨d, inv⟩ later
    (inside : p.threads.get i = .inKernel pins rest) :
    (now : P t) (later : t ≤ u) : G ∨ P u := by
    (P := fun u => P.Inv false (r.state u) ∧ ((r.state u).threads.get i).isRunning = false)
    (P := fun u => ∃ d, P.Inv d (r.state u))
    (p.threads.get i).isRunning = true ∧ (q.threads.get i).isRunning = false := by
    (step : Closed.Step isa h K W s l t) :
    by_cases own : l.1.owner = some i
    cases own
    cases work <;> simp only [UserMachine.get_set, Threads.get_nil, Thread.isRunning, and_self]
    Closed.Step isa h K W (r.state u) ⟨l, (r.label u).task⟩ (r.state (u + 1)) :=
    l = .progress i ∧ (q.threads.get i).isRunning = false := by
    l = .progress i ∨ l = .commit i ∨ l = .delay i := by
    l.owner ≠ some i ∨ l = .progress i ∨ l = .commit i ∨ l = .delay i :=
    P.Past s ∨ P.Past t ∨ P.Inv false t ∧ (t.threads.get i).isRunning = false := by
    P.Past t ∨ ∃ d', P.Inv d' t := by
    p.threads.get i ≠ .absent := by
    Past t ∨ Inv d t ∧ (t.threads.get i).isRunning = (s.threads.get i).isRunning
    {W : World I ω} {i : Nat}
    · exact .inr ((P.other inv step own).imp_right fun ⟨kept, same⟩ => ⟨kept, same ▸ idle⟩)
    · obtain ⟨_, alone⟩ := step.machine
    ∃ e, User.Step isa h K s.machine (l.1, e) t.machine := by
    ⟨P.retire inv first, first.machine.elim fun _ x => x.running.2⟩ later
  (Decidable.em (l.owner = some i)).symm.imp_right of_owner
  cases idle.symm.trans second.running.1
  cases l <;> cases own <;> simp
  cases now : s.threads.get i with
  cases step <;> exact ⟨congrArg _ now, congrArg _ (p.get_set ..)⟩
  cases step with
  cases step with
  cases step with
  congrArg ({ p with kernel := · }) current
  delay : ∀ {d s k t}, Inv d s → Closed.Step isa h K W s ⟨.delay i, k⟩ t → Past t ∨ Inv true t
  eager : ∀ {d s}, Inv d s → ¬ s.blocked K W i = true
  have first := step_of (turn.resolve_right (P.eager inv))
  have ⟨_, second⟩ := (step_of (turn.resolve_right (P.eager inv))).machine
  have ⟨u, later, turn⟩ := fair.runs i t
  have ⟨v, later, turn⟩ := fair.runs i (u + 1)
  induction later with
  Inv : (delayed : Bool) → Closed I κ ω → Prop
  move ▸ r.step u
  obtain other | rfl | rfl | rfl := l.by_cases i
  obtain past | ⟨_, inv⟩ := persists (G := ∃ u, P.Past (r.state u))
  obtain past | ⟨inv, idle⟩ := persists (G := ∃ u, P.Past (r.state u))
  obtain ⟨l, _⟩ := l
  obtain ⟨now, step⟩ := step
  other : ∀ {d s l t}, Inv d s → Closed.Step isa h K W s l t → l.1.owner ≠ some i →
  Past : Closed I κ ω → Prop
  retire : ∀ {d s k t}, Inv d s → Closed.Step isa h K W s ⟨.commit i, k⟩ t → Inv false t
  retired : ∀ {s u}, Inv false s → s.threads.get i = .ready u → Past s
  work : ∀ {d s k t}, Inv d s → Closed.Step isa h K W s ⟨.progress i, k⟩ t → Past t ∨ Inv d t
  {start s t : Closed I κ ω} {p q : UserMachine I κ} {e : Option (Event I)}
  | .progress i | .commit i | .delay i => some i
  | _ => cases own
  | _ => cases own <;> simp [*]
  | _ => none
  | absent => exact absurd (by rw [Closed.blocked, now]) (P.eager inv)
  | inKernel =>
  | kernel _ work =>
  | ofMachine step | sync step => exact ⟨_, step⟩
  | ofWorld => exact ⟨_, .stutter⟩
  | ready => exact .inl (P.retired inv now)
  | refl => exact .inr now
  | running => cases now ▸ idle
  | step _ ih => exact ih.elim .inl (keeps _)
  | user _ step => cases step <;> cases own <;> simp [*]
  | user now step => cases step <;> cases own <;> cases inside.symm.trans now
  · exact (P.delay inv step).imp_right (.intro _)
  · exact (P.other inv step other).imp_right fun kept => ⟨d, kept.1⟩
  · exact (P.work inv step).imp_right (.intro _)
  · exact .inr ⟨_, P.retire inv step⟩
  · exact past
  · exact past
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! A thread that never waits gets past its instruction in a fair run. It ends two instructions,
/-- `Inv` holds until `Past` does, and `Past` holds after the end of an instruction. -/
/-- After the end of an instruction, the next one starts only once `Past` holds. -/
/-- If `P` persists unless `G`, it holds later unless `G`. -/
@[expose] public section
and is ready in between. -/
def Activity.owner : Activity → Option Nat
end Progress
end X86.User
module
namespace Progress
namespace X86.User
public import X86Demo.ProofInfra.Proofs.Lent
public import X86User.Machine.Properties
structure Progress where
theorem Activity.by_cases (l : Activity) (i) :
theorem Activity.of_owner {l : Activity} (own : l.owner = some i) :
theorem Closed.Step.machine {l} (step : s.Step isa h K W l t) :
theorem passes (fair : r.Fair) {t} (inv : P.Inv d (r.state t)) : ∃ u, P.Past (r.state u) := by
theorem persists {P : Nat → Prop} {G : Prop} (keeps : ∀ t, P t → G ∨ P (t + 1)) {t u}
theorem rests {l} (inv : P.Inv false s) (idle : (s.threads.get i).isRunning = false)
theorem step {l} (inv : P.Inv d s) (step : Closed.Step isa h K W s l t) :
theorem Step.inKernel {l pins rest} (step : Step isa h K p (l, e) q) (own : l.owner = some i)
theorem Step.present {l} (step : Step isa h K p (l, e) q) (own : l.owner = some i) :
theorem Step.running (step : Step isa h K p (.commit i, e) q) :
theorem step_of {u l} (move : (r.label u).activity = l) :
theorem UserMachine.seenBy_eq (current : K.viewOf i p.kernel = p.kernel) : p.seenBy K i = p :=
variable (isa h K W i) in
variable {I : Interface} {κ ω : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
variable {P : Progress isa h K W i} {r : Run isa h K W start} {d : Bool}

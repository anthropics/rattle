-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Properties
public import X86Demo.ProofInfra.Proofs.Lent

/-! A thread that never waits gets past its instruction in a fair run. It ends two instructions,
and is ready in between. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
    {W : World I ω} {i : Nat}
  {start s t : Closed I κ ω} {p q : UserMachine I κ} {e : Option (Event I)}

def Activity.owner : Activity → Option Nat
  | .progress i | .commit i | .delay i => some i
  | _ => none

theorem Activity.of_owner {l : Activity} (own : l.owner = some i) :
    l = .progress i ∨ l = .commit i ∨ l = .delay i := by
  cases l <;> cases own <;> simp

theorem Activity.by_cases (l : Activity) (i) :
    l.owner ≠ some i ∨ l = .progress i ∨ l = .commit i ∨ l = .delay i :=
  (Decidable.em (l.owner = some i)).symm.imp_right of_owner

theorem Closed.Step.machine {l} (step : s.Step isa h K W l t) :
    ∃ e, User.Step isa h K s.machine (l.1, e) t.machine := by
  cases step with
  | ofMachine step | sync step => exact ⟨_, step⟩
  | ofWorld => exact ⟨_, .stutter⟩

theorem Step.present {l} (step : Step isa h K p (l, e) q) (own : l.owner = some i) :
    p.threads.get i ≠ .absent := by
  cases step with
  | user _ step => cases step <;> cases own <;> simp [*]
  | _ => cases own <;> simp [*]

theorem UserMachine.seenBy_eq (current : K.viewOf i p.kernel = p.kernel) : p.seenBy K i = p :=
  congrArg ({ p with kernel := · }) current

theorem Step.running (step : Step isa h K p (.commit i, e) q) :
    (p.threads.get i).isRunning = true ∧ (q.threads.get i).isRunning = false := by
  obtain ⟨now, step⟩ := step
  cases step <;> exact ⟨congrArg _ now, congrArg _ (p.get_set ..)⟩

theorem Step.inKernel {l pins rest} (step : Step isa h K p (l, e) q) (own : l.owner = some i)
    (inside : p.threads.get i = .inKernel pins rest) :
    l = .progress i ∧ (q.threads.get i).isRunning = false := by
  cases step with
  | user now step => cases step <;> cases own <;> cases inside.symm.trans now
  | kernel _ work =>
    cases own
    cases work <;> simp only [UserMachine.get_set, Threads.get_nil, Thread.isRunning, and_self]
  | _ => cases own

/-- If `P` persists unless `G`, it holds later unless `G`. -/
theorem persists {P : Nat → Prop} {G : Prop} (keeps : ∀ t, P t → G ∨ P (t + 1)) {t u}
    (now : P t) (later : t ≤ u) : G ∨ P u := by
  induction later with
  | refl => exact .inr now
  | step _ ih => exact ih.elim .inl (keeps _)

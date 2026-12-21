-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Subset
public import X86User.Proofs.Lent
public import X86User.Theorems

/-! `SubsetSuffices`. A `Defined` process with fewer instructions follows one with more. -/

@[expose] public section
namespace X86.User
namespace Subset

variable {I : Interface} {κ ω : Type} {small large : Isa} {h : UserConfig}
    {K : Kernel I κ} {W : World I ω}

section
variable {B : Closed I κ ω → Closed I κ ω → Prop} {s : Closed I κ ω}

variable (small large h K W B) in
/-- While it is modelled, `small` follows each step of `large`. -/
structure Mimics : Prop where
  refl : ∀ s, B s s
  step : ∀ {l s s' t}, Closed.Step large h K W s l s' → B t s → t.Modelled K W →
    ∃ t', t.Step small h K W l t' ∧ B t' s'
  covered : ∀ {s t}, B t s → t.Modelled K W → s.Modelled K W
  fair : ∀ {f g label}, (∀ k, B (f k) (g k)) → Closed.Fair K W g label → Closed.Fair K W f label

theorem Mimics.reaches {u} (m : Mimics small large h K W B) (safe : Defined small h K W s)
    (y : Reachable large h K W s u) : ∃ t, Reachable small h K W s t ∧ B t u := by
  induction y with
  | start => exact ⟨s, .start, m.refl s⟩
  | step _ y ih =>
    have ⟨t, r, b⟩ := ih
    have ⟨_, y, b⟩ := m.step y b (safe t r)
    exact ⟨_, .step r y, b⟩

theorem Mimics.follows {R} (m : Mimics small large h K W B) (alike : ∀ {s t}, B t s → R t s)
    (safe : Defined small h K W s) :
    Defined large h K W s ∧ Closed.Simulates small h K W s large R := by
  refine ⟨fun u r => ?_, fun u r => (m.reaches safe r).imp fun _ => .imp_right alike, fun r => ?_⟩
  · have ⟨t, r, b⟩ := m.reaches safe r
    exact m.covered b (safe t r)
  · let At k := { t // Reachable small h K W s t ∧ B t (r.state k) }
    have next k (t : At k) := m.step (r.step k) t.2.2 (safe _ t.2.1)
    let state : ∀ k, At k := Nat.rec ⟨s, .start, r.first.symm ▸ m.refl s⟩
      fun k t => ⟨_, .step t.2.1 (next k t).choose_spec.1, (next k t).choose_spec.2⟩
    exact ⟨⟨⟨fun k => (state k).1, r.label, fun k => (next k (state k)).choose_spec.1⟩, rfl⟩,
      rfl, fun k => alike (state k).2.2, m.fair fun k => (state k).2.2⟩

end

inductive Under : Thread I κ → Thread I κ → Prop
  | refl (t) : Under t t
  | running {r d} {t u : Prog Regs} (rest : t.Below u) : Under (.running r d t) (.running r d u)

structure AllUnder (x y : Threads I κ) : Prop where
  length : x.length = y.length
  each : ∀ i, Under (x.get i) (y.get i)

def Below (t s : UserMachine I κ) : Prop := ∃ x, t = { s with threads := x } ∧ AllUnder x s.threads

def busy : Thread I κ → Bool
  | .running .. => true
  | _ => false

theorem Under.pins {t u : Thread I κ} (b : Under t u) : t.pinned = u.pinned := by cases b <;> rfl

theorem Under.absent {t u : Thread I κ} (b : Under t u) : t.isAbsent = u.isAbsent := by
  cases b <;> rfl

theorem Under.runs {t u : Thread I κ} (b : Under t u) : t.isRunning = u.isRunning := by
  cases b <;> rfl

theorem Under.lent {t u : Thread I κ} (b : Under t u) : t.pinnedForWrite =
    u.pinnedForWrite := by cases b <;> rfl

theorem Under.contested {t u : Thread I κ} (b : Under t u) : t.contested = u.contested := by
  cases b <;> rfl

theorem Under.contest {t u : Thread I κ} {loc} (b : Under t u) :
    Under (t.contest loc) (u.contest loc) := by
  cases b with
  | refl => exact .refl _
  | running b => exact .running b

theorem Under.same {t u v : Thread I κ} (b : Under t v) (e : v = u) (no : busy u = false) :
    t = u := by
  subst e
  cases b
  · rfl
  · cases no

/-- A modelled thread is not stuck, so its tree starts as the larger one does. -/
def Starts (t : Thread I κ) (r : Regs) (d : Bool) : Prog Regs → Prop
  | .ask q k => ∃ j, t = .running r d (.ask q j) ∧ ∀ a, (j a).Below (k a)
  | u => t = .running r d u

theorem Under.starts {t v : Thread I κ} {r d u x i} (b : Under t v) (e : v = .running r d u)
    (live : t.Modelled K x i) : Starts t r d u := by
  subst e
  cases b with
  | refl => cases u <;> first | rfl | exact ⟨_, rfl, fun _ => .refl _⟩
  | running b =>
    cases b with
    | stuck => exact live.elim
    | ask _ rest => exact ⟨_, rfl, rest⟩
    | _ => rfl

theorem set {x y : Threads I κ} (b : AllUnder x y) {t u} (z : Under t u) (i) :
    AllUnder (x.set i t) (y.set i u) := by
  refine ⟨by simp only [Threads.length_set, b.length], fun j => ?_⟩
  rw [Threads.get_set, Threads.get_set]
  split
  · exact z
  · exact b.each j

variable {s s' : UserMachine I κ} {x : Threads I κ}

theorem lent (b : AllUnder x s.threads) :
    UserMachine.pinnedForWrite { s with threads := x } = s.pinnedForWrite :=
  Threads.flatMap_congr b.length fun i => (b.each i).lent

theorem yields (b : AllUnder x s.threads) :
    UserMachine.yields { s with threads := x } = s.yields :=
  funext fun _ => by simp only [UserMachine.yields, b.length, fun i => (b.each i).absent]

theorem input (b : AllUnder x s.threads) {i} :
    UserMachine.input { s with threads := x } i = s.input i := by
  have := lent (s := s.setThread i .absent) (set b (.refl _) i)
  funext junk pins
  simp only [UserMachine.input, ← this]
  rfl

theorem disturbed (b : AllUnder x s.threads) {i} :
    UserMachine.disturbed { s with threads := x } i = s.disturbed i := by
  have := b.each i
  unfold UserMachine.disturbed
  dsimp only
  generalize x.get i = p, s.threads.get i = q at this
  cases this <;> rfl

theorem answer (b : AllUnder x s.threads) {i r q a r' m}
    (y : UserAnswer h K s i r q a r' m) : UserAnswer h K { s with threads := x } i r q a r' m := by
  cases y with
  | load free any served =>
    exact .load free (by simpa only [UserMachine.Unknown, lent b, UserMachine.space] using any)
      served
  | rmw _ served known =>
    exact .rmw _ served (by simpa only [UserMachine.holdsUnpinned, lent b] using known)
  | translate => exact .translate
  | _ => constructor <;> assumption

theorem kernelAnswer (b : AllUnder x s.threads) {i q a e}
    (y : KernelAnswer h K s i q a e s') :
    ∃ t', KernelAnswer h K { s with threads := x } i q a e t' ∧ Below t' s' := by
  cases y with
  | spawn can => exact ⟨_, .spawn ⟨can.1.trans b.length.symm, can.2⟩, _, rfl, set b (.refl _) _⟩
  | noSpawn cannot =>
    exact ⟨_, .noSpawn (b.length.symm ▸ cannot :), x, rfl, b⟩
  | fork junk inModel can pinned =>
    exact ⟨_, .fork junk inModel ⟨can.1.trans b.length.symm, can.2⟩ (lent b ▸ pinned), _, rfl,
      set b (.refl _) _⟩
  | noFork inModel cannot =>
    exact ⟨_, .noFork inModel (b.length.symm ▸ cannot :), x, rfl, b⟩

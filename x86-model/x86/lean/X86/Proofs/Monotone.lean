-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Theory.Theorems
public import X86.Proofs.GuestPaging

/-! `ProfileMonotone`, rule by rule. -/

@[expose] public section
namespace X86
variable {n : Nat} {p q : Profile}

theorem and_mono {a b c d : Bool} (l : a = true → b = true) (r : c = true → d = true)
    (h : (a && c) = true) : (b && d) = true :=
  Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp l r)

theorem or_mono {a b c d : Bool} (l : a = true → b = true) (r : c = true → d = true)
    (h : (a || c) = true) : (b || d) = true :=
  Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp l r)

theorem BufferEntry.passes_mono (le : p.Le q) {a b : BufferEntry} : a.passes p b =
    true → a.passes q b = true := by
  refine and_mono ?_ id
  unfold unordered
  split <;> first | exact le _ _ | exact id

theorem BufferEntry.all_passes_mono (le : p.Le q) {e : BufferEntry} {older : List BufferEntry}
    (h : older.all (e.passes p) = true) : older.all (e.passes q) = true :=
  List.all_eq_true.2 fun o m => passes_mono le (List.all_eq_true.1 h o m)

theorem Memory.canUpdate_mono {π : Type} [DecidableEq π] (le : p.Le q) {m : Memory π} {i loc who} :
    m.canRmw p i loc who = true → m.canRmw q i loc who = true :=
  match who with
  | .lock => id
  | .implicit => or_mono id (and_mono (le _ _) id)

theorem Memory.Serve.mono {π : Type} [DecidableEq π] (le : p.Le q) {m m' : Memory π} {i e}
    (h : m.Serve p i e m') :
    m.Serve q i e m' := by
  cases h
  case load r c => exact .load _ (and_mono id (or_mono (le _ _) id) r) c
  case rmw r c => exact .rmw _ _ (canUpdate_mono le r) c
  case walkUpdate r c =>
    exact .walkUpdate _ (or_mono id (and_mono (le _ _) (or_mono id (and_mono (le _ _) id))) r) c
  case fetchKeeping a => exact .fetchKeeping _ (le _ _ a)
  case fetchPatched a c => exact .fetchPatched _ (le _ _ a) c
  case fetchRewritten a c => exact .fetchRewritten _ (le _ _ a) c
  case fetchUnsettled a c => exact .fetchUnsettled _ (le _ _ a) c
  case walkReadPastBuffer a c => exact .walkReadPastBuffer _ (le _ _ a) c
  all_goals constructor <;> assumption

theorem Memory.Internal.mono {π : Type} [DecidableEq π] (le : p.Le q) {m m' : Memory π} {i}
    (h : m.Internal p i m') :
    m.Internal q i m' := by
  cases h with
  | propagate _ _ _ a b => exact .propagate _ _ _ a (BufferEntry.all_passes_mono le b)
  | repeatStore _ _ _ a b c d =>
    exact .repeatStore _ _ _ a (BufferEntry.all_passes_mono le b) (le _ _ c) d

theorem Processor.Answer.mono (le : p.Le q) {cpu ram r a e} {c c' : Processor}
    (h : Answer p cpu ram c r a e c') : Answer q cpu ram c r a e c' := by
  cases h with
  | choice d => exact .choice (le _ _ d)

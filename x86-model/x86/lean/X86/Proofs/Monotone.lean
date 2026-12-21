















      exact .receive _ _ y (by simpa [Platform.mayArrive, or_assoc] using x.imp_left (le _ _))
      simp only [Platform.mayArrive, Bool.or_assoc, Bool.or_eq_true] at x
    (h : (a && c) = true) : (b && d) = true :=
    (h : (a || c) = true) : (b || d) = true :=
    (h : Answer p cpu ram c r a e c') : Answer q cpu ram c r a e c' := by
    (h : m.Internal p i m') :
    (h : m.Serve p i e m') :
    (h : older.all (e.passes p) = true) : older.all (e.passes q) = true :=
    (h : ShootdownOrdered cfg (x86Memory cfg.profile) s x i) :
    (h : ShootdownPrefetch cfg (x86Memory cfg.profile) m i t) :
    (h : Step isa p cpu ram c e c') : Step isa q cpu ram c e c' := by
    cases d with
    exact .repeatStore _ _ _ a (BufferEntry.all_passes_mono le b) (le _ _ c) d
    exact .walkUpdate _ (or_mono id (and_mono (le _ _) (or_mono id (and_mono (le _ _) id))) r) c
    exact b.imp_left (.imp_left (le _ _))
    m.canRmw p i loc who = true → m.canRmw q i loc who = true :=
    m.Internal q i m' := by
    m.Serve q i e m' := by
    refine .prefetch (le _ _ a) ?_
    refine .processor (c.mono le) ?_
    ShootdownOrdered { cfg with profile := q } (x86Memory q) s x i := by
    ShootdownPrefetch { cfg with profile := q } (x86Memory q) m i t := by
    simp only [Mmu.mayHoldCode, Bool.or_eq_true, Bool.and_eq_true] at b ⊢
    true → a.passes q b = true := by
    | alone a => exact .alone a
    | memory x a => exact .memory x (Memory.Serve.mono le a)
    | platform a => refine .platform ?_; cases a <;> constructor
    | receive _ _ y x =>
  all_goals constructor <;> assumption
  Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp l r)
  Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp l r)
  case fetchKeeping a => exact .fetchKeeping _ (le _ _ a)
  case fetchPatched a c => exact .fetchPatched _ (le _ _ a) c
  case fetchRewritten a c => exact .fetchRewritten _ (le _ _ a) c
  case fetchUnsettled a c => exact .fetchUnsettled _ (le _ _ a) c
  case load r c => exact .load _ (and_mono id (or_mono (le _ _) id) r) c
  case rmw r c => exact .rmw _ _ (canUpdate_mono le r) c
  case walkReadPastBuffer a c => exact .walkReadPastBuffer _ (le _ _ a) c
  case walkUpdate r c =>
  cases h
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  intro n isa cfg q le s l t h
  List.all_eq_true.2 fun o m => passes_mono le (List.all_eq_true.1 h o m)
  match who with
  refine and_mono ?_ id
  split <;> first | exact le _ _ | exact id
  unfold unordered
  | .implicit => or_mono id (and_mono (le _ _) id)
  | .lock => id
  | _ => constructor <;> assumption
  | answer a b => exact .answer a (b.mono le)
  | answerEarly a b c => exact .answerEarly a b c
  | choice d => exact .choice (le _ _ d)
  | commit a => exact .commit a
  | device a => exact .device (Memory.Serve.mono le a)
  | deviceInterrupt => exact .deviceInterrupt
  | drained a => exact .drained (Memory.Serve.mono le a)
  | dropped a => exact .dropped (Memory.Serve.mono le a)
  | evict a => exact .evict a
  | interrupt a b => exact .interrupt a (b.mono (le _ _))
  | kept a => exact .kept (le _ _ a)
  | lease a => exact .lease a
  | lose a b => exact .lose (le _ _ a) b
  | memory a => exact .memory (Memory.Internal.mono le a)
  | prefetch a b =>
  | processor c d =>
  | propagate _ _ _ a b => exact .propagate _ _ _ a (BufferEntry.all_passes_mono le b)
  | raise a => exact .raise a
  | readAhead a b c => exact .readAhead (le _ _ a) b (c.mono le)
  | receive => exact .receive
  | repeatStore _ _ _ a b c d =>
  | resume a => exact .resume a
  | setDirty a b h => exact .setDirty a (b.mono le) h
  | shootdown x y a b c d e => exact .shootdown x y a b (c.mono le) (d.mono le) (e.mono le)
  | skipped a => exact .skipped (le _ _ a)
  | skipShootdown x y a b c d => exact .skipShootdown x y a (le _ _ b) c (d.mono le)
  | splitShootdown x y a b c d => exact .splitShootdown x y a (le _ _ b) c (d.mono le)
  | start a => exact .start a
  | stop a => exact .stop a
  | tick => exact .tick
  | timer => exact .timer
  | translate a => exact .translate (a.mono le)
  | translatePhysical a => exact .translatePhysical (a.mono le)
  | wake a => exact .wake a
  | walk a => exact .walk (a.mono le)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `ProfileMonotone`, rule by rule. -/
@[expose] public section
end X86
module
namespace X86
public import X86.Proofs.GuestPaging
public import X86.Theory.Theorems
theorem and_mono {a b c d : Bool} (l : a = true → b = true) (r : c = true → d = true)
theorem BufferEntry.all_passes_mono (le : p.Le q) {e : BufferEntry} {older : List BufferEntry}
theorem BufferEntry.passes_mono (le : p.Le q) {a b : BufferEntry} : a.passes p b =
theorem Machine.ShootdownOrdered.mono {cfg : Config n} (le : cfg.profile.Le q) {s x i}
theorem Machine.ShootdownPrefetch.mono {cfg : Config n} (le : cfg.profile.Le q) {m i t}
theorem Memory.canUpdate_mono {π : Type} [DecidableEq π] (le : p.Le q) {m : Memory π} {i loc who} :
theorem Memory.Internal.mono {π : Type} [DecidableEq π] (le : p.Le q) {m m' : Memory π} {i}
theorem Memory.Serve.mono {π : Type} [DecidableEq π] (le : p.Le q) {m m' : Memory π} {i e}
theorem or_mono {a b c d : Bool} (l : a = true → b = true) (r : c = true → d = true)
theorem Processor.Answer.mono (le : p.Le q) {cpu ram r a e} {c c' : Processor}
theorem Processor.Step.mono (le : p.Le q) {isa cpu ram e} {c c' : Processor}
theorem profileMonotone : Theorems.ProfileMonotone := by
variable {n : Nat} {p q : Profile}

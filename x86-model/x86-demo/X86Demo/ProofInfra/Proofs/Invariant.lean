-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Finished
public import X86Demo.ProofInfra.Proofs.Holds
public import X86Demo.ProofInfra.Proofs.Progress
public import X86Demo.ProofInfra.Proofs.Sees

/-! What holds at every step of a lone thread that follows a plan. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ σ ω : Type}

/-- A thread that follows a plan. -/
structure Follower (I : Interface) (κ σ ω : Type) where
  isa : Isa
  h : UserConfig
  f : Footprint
  K : Kernel I κ
  W : World I ω
  goal : TraceSpec I
  i : Nat
  p : Spec I κ σ
  follows : Refines isa h f K W goal i p

namespace Follower
variable (T : Follower I κ σ ω)

abbrev Step := Closed.Step T.isa T.h T.K T.W

/-- What is left of the step from `x` ends well. -/
def Owes (x : σ) (delayed : Bool) (v : View I κ) : Thread I κ → Prop
  | .absent => T.goal.mayWait
  | .ready u => T.p.After x delayed u v
  | .running saved delayed rest => v.Current T.K T.i ∧
    Wp T.h (T.K.space v.kernel) T.f (T.p.Done T.f T.K T.W T.goal T.i x v)
      (T.p.Raised T.f T.K T.W T.goal T.i x v) rest ⟨saved, v.mem, delayed⟩
  | .inKernel pins rest =>
    (T.f.Writes pins.written ∧ pins.contested = []) ∧
      (v.Intact T.K pins.held ∧ v.Current T.K T.i) ∧
      KernelProgWp T.f T.K T.W T.goal T.i (T.p.After x delayed) rest pins.held v

structure Holds (x : σ) (delayed : Bool) (s : Closed I κ ω) (seen : Contents) : Prop where
  others : ∀ j, j ≠ T.i → s.threads.get j = .absent
  running : s.status = none
  mem : Sees T.f s.mem (.processor T.i) seen
  allowed : T.goal.allowed s.trace
  after : T.W.Reachable s.trace s.world
  owes : T.Owes x delayed ⟨s.kernel, seen, s.trace⟩ (s.threads.get T.i)

def Inv (x : σ) (delayed : Bool) (s : Closed I κ ω) : Prop := ∃ seen, T.Holds x delayed s seen

/-- The step from `x` is over. -/
def Past (x : σ) (s : Closed I κ ω) : Prop :=
  T.goal.Finished s ∨ ∃ y delayed, T.p.Next x y ∧ T.Inv y delayed s

end Follower

theorem Footprint.Writes.zip {f : Footprint} {loc : Loc} (writes : f.Writes loc)
    (bytes : List Byte) : f.Writes (Bytes.loc (loc.zip bytes)) :=
  List.forall_mem_map.2 fun x inside => writes x.1 (List.of_mem_zip inside).1

theorem View.Intact.filter {K : Kernel I κ} {v : View I κ} {xs kept} (all : v.Intact K xs) :
    v.Intact K (xs.filter kept) :=
  List.all_eq_true.2 fun x e => List.all_eq_true.1 all x (List.mem_filter.1 e).1

theorem ReqWp.answer {h : UserConfig} {K : Kernel I κ} {s : UserMachine I κ}
    {f i seen r r' d q a m Q} (valid : f.Valid) (sees : Sees f s.mem (.processor i) seen)
    (none : ∀ j, (s.threads.get j).pinned = [])
    (wp : ReqWp h (s.space K) f ⟨r, seen, d⟩ q Q) (answer : UserAnswer h K s i r q a r' m) :
    ∃ seen', Sees f m (.processor i) seen' ∧ Q a ⟨r', seen', d⟩ := by
  cases answer with
  | any within => exact ⟨_, sees, wp _ within⟩
  | choice allowed => exact ⟨_, sees, wp _ allowed⟩
  | translate => exact ⟨_, sees, wp.1⟩
  | unpromised strays => exact ⟨_, sees, wp.2.2 _ strays.1⟩
  | fetch served =>
    obtain ⟨rfl, after⟩ := sees.fetch valid wp.1 served
    exact ⟨_, after, wp.2⟩
  | load _ any served =>
    obtain ⟨covers, wp⟩ | wp := wp
    · obtain ⟨rfl, after⟩ := sees.load rfl (without_free none any covers _ ▸ served)
      exact ⟨_, after, wp _ sees.same⟩
    · cases served
      exact ⟨_, sees, wp _⟩
  | store served => exact ⟨_, sees.store valid wp.1 served, wp.2⟩
  | rmw _ served known =>
    cases served.exact known fun _ _ => unpinned none
    obtain ⟨rfl, after⟩ := sees.update valid wp.1 served
    exact ⟨_, after, wp.2 _ sees.same⟩
  | fence served => exact ⟨_, sees.fence valid served, wp⟩
  | persist => exact ⟨_, sees, wp⟩
  | changeTlb => exact ⟨_, sees, wp _⟩
  | readMsr known => exact ⟨_, sees, wp _ known⟩

namespace Follower.Holds
variable {T : Follower I κ σ ω} {x : σ} {d : Bool} {s t : Closed I κ ω} {seen : Contents}
  (holds : T.Holds x d s seen)
include holds

theorem owing {thread} (e : s.threads.get T.i = thread) :
    T.Owes x d ⟨s.kernel, seen, s.trace⟩ thread :=
  e ▸ holds.owes

theorem uncontested (j) : (s.threads.get j).contested = [] := by
  by_cases own : j = T.i
  · subst own
    cases e : s.threads.get T.i <;> try rfl
    rw [Thread.contested, (holds.owing e).1.2]; rfl
  · exact holds.others j own ▸ rfl

theorem undisturbed (j) : s.disturbed j = none := s.undisturbed (holds.uncontested j)

theorem change {y d' thread k m seen' trace w} (mem : Sees T.f m (.processor T.i) seen')
    (allowed : T.goal.allowed trace) (after : T.W.Reachable trace w)
    (owes : T.Owes y d' ⟨k, seen', trace⟩ thread) :
    T.Inv y d' ⟨⟨s.threads.set T.i thread, k, m, s.status⟩, w, trace⟩ := by
  refine ⟨seen', fun j other => ?_, holds.running, mem, allowed, after, ?_⟩
  · rw [Threads.get_set', if_neg other, holds.others j other]
  · rwa [Threads.get_set', if_pos rfl]

theorem set {y d' thread k} (owes : T.Owes y d' ⟨k, seen, s.trace⟩ thread) :
    T.Inv y d' ⟨⟨s.threads.set T.i thread, k, s.mem, s.status⟩, s.world, s.trace⟩ :=
  holds.change holds.mem holds.allowed holds.after owes

theorem background {k} (step : T.Step s ⟨.background, k⟩ t) : T.Inv x d t := by
  have keep {m} (mem : Sees T.f m (.processor T.i) seen) : T.Inv x d { s with mem := m } :=
    ⟨seen, { holds with mem }⟩
  cases step with
  | ofWorld _ step => exact ⟨seen, { holds with after := holds.after.silent step }⟩
  | sync step heard =>
    exact absurd heard (T.follows.quiet.unheard holds.undisturbed step)
  | ofMachine step =>
    cases step with
    | user _ step => cases step
    | @contest i j _ other race =>
      by_cases own : j = T.i
      · cases holds.others i (own ▸ other) ▸ race
      · have drained := holds.mem.drained (.processor j) fun e => own (Agent.processor.inj e)
        simp [not_contests (holds.others j own) drained] at race
    | memory step => exact keep (holds.mem.internal step)
    | prefetch => exact keep (holds.mem.addCopy T.follows.valid)
    | forget => exact keep (holds.mem.setPrefetched nofun)
    | stutter => exact ⟨seen, holds⟩

/-- Leaving `ready`, from whichever point of the plan holds. -/
theorem begin {u d' thread} (ready : s.threads.get T.i = .ready u)
    (owes : ∀ y, T.p.Inv y u ⟨s.kernel, seen, s.trace⟩ →
      T.Owes y d' ⟨s.kernel, seen, s.trace⟩ thread) :
    T.Past x { s with machine := s.setThread T.i thread } ∨
      T.Inv x d' { s with machine := s.setThread T.i thread } := by
  obtain ⟨y, next, here⟩ | ⟨-, here⟩ := holds.owing ready
  · exact .inl (.inr ⟨y, d', next, holds.set (owes y here)⟩)
  · exact .inr (holds.set (owes x here))

theorem retire {k} (step : T.Step s ⟨.commit T.i, k⟩ t) : T.Inv x false t := by
  cases step with
  | sync step => obtain ⟨_, ⟨⟩⟩ := step
  | ofMachine step =>
    obtain ⟨finished, step⟩ := step
    cases step with
    | commit user =>
      have retired := (holds.owing finished).2.2
      rw [user] at retired
      exact holds.set retired
    | syscall entered =>
      have retired := (holds.owing finished).2.2
      rw [entered] at retired
      exact holds.set ⟨⟨nofun, rfl⟩, ⟨rfl, (holds.owing finished).1⟩, retired⟩
    | fault => exact holds.set ⟨⟨nofun, rfl⟩, (holds.owing finished).imp_left (.intro rfl)⟩


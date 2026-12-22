































            (by rwa [UserMachine.seenBy_eq current] at mode) settled⟩
          have current := T.follows.current y _ _ here
          if own : j = T.i then own ▸ now ▸ rfl else holds.others j own ▸ rfl
          simp [UserMachine.setThread, Threads.get_set', Thread.pinned, own, holds.others]
          ⟨current, T.follows.instruction y _ _ j here
        by_cases own : j = T.i <;>
        exact .inr (holds.change mem holds.allowed holds.after ⟨current, wp⟩)
        exact holds.begin now fun y here =>
        exact holds.change holds.mem wp.1.1 after ⟨filled, wp.1.2.imp_right (· granted.2), wp.2⟩
        exact nomatch due.symm.trans (T.follows.calm _ _ _ here)
        have none j : (s.threads.get j).pinned = [] :=
        have wp := (wp.2 _ holds.after).2.2 _ _ _ fitting replies
        have ⟨_, mem, wp⟩ := wp.answer T.follows.valid holds.mem none answer
        have ⟨current, _, wp⟩ := holds.owing now
        rw [UserMachine.seenBy_eq (T.follows.current _ _ _ here)] at due
        rw [UserMachine.seenBy_eq current] at answer
        simp [not_contests (holds.others j own) drained] at race
        ⟨filled, granted, wp⟩)
        ⟨filled.imp_right (congrArg (List.filter _)), more wp.1, wp.2 _ holds.mem.same⟩)
        ⟨⟨nofun, rfl⟩, ⟨rfl, T.follows.current y _ _ here⟩, T.follows.interrupt y _ _ here⟩
      ((s.fills_same (holds.uncontested _) same).symm ▸ holds.mem.same.write _)
      (fun a inside => writes a (s.fills_within same inside).2)
      (goesOn ▸ wp.2 : T.goal.Ended _ none))
      (T.p.Raised T.f T.K T.W T.goal T.i x v) rest ⟨saved, v.mem, delayed⟩
      (v.Intact T.K pins.held ∧ v.Current T.K T.i) ∧
      all_goals
      by_cases own : j = T.i
      cases heard with
      cases holds.only ready nofun
      cases step with
      cases step with
      exact .inr (holds.change holds.mem.dropCopies holds.allowed holds.after
      exact .inr (holds.change mem holds.allowed holds.after ⟨filled, granted, wp.2.2⟩)
      exact .inr (holds.set
      exact .inr (holds.set (keeps (wp.2 _ holds.mem.same)))
      exact .inr (holds.set ⟨filled, more wp.1, wp.2 _ holds.mem.same⟩)
      exact .inr (holds.set ⟨filled, more wp.1, wp.2⟩)
      exact holds.begin now fun y here =>
      exact holds.change holds.mem wp.1.1 after ⟨filled, wp.1.2.imp_right (· granted.2), wp.2⟩
      exact holds.set retired
      exact holds.set ⟨⟨nofun, rfl⟩, ⟨rfl, (holds.owing finished).1⟩, retired⟩
      exact ⟨_, after, wp _ sees.same⟩
      exact ⟨_, sees, wp _⟩
      have mem := holds.mem.store T.follows.valid (wp.2.1.zip _) served
      have none j : ((s.setThread T.i .absent).threads.get j).pinned = [] := by
      have retired := (holds.owing finished).2.2
      have retired := (holds.owing finished).2.2
      have size := Buffer.size_loc (Bool.and_eq_true_iff.1 wp.1).1
      KernelProgWp T.f T.K T.W T.goal T.i (T.p.After x delayed) rest pins.held v
      obtain ⟨_, -, here⟩ | ⟨-, here⟩ := holds.owing ready
      obtain ⟨rfl, -⟩ := holds.mem.load (congrArg (8 * ·) size).symm served
      rw [entered] at retired
      rw [s.input_one fun _ _ => unpinned none]
      rw [user] at retired
      simp only [KernelReq.pinsAfter, KernelReq.pinnedAfter, Buffer.pin, place wp.1]
      simp only [KernelReq.pinsAfter, KernelReq.pinnedAfter, Buffer.pin, place wp.1]
      simp only [KernelReq.pinsAfter, KernelReq.pinnedAfter, Buffer.pin, place wp.1]
      simp only [place wp.1] at served
      simp only [place wp.1] at served
      T.Inv x d' { s with machine := s.setThread T.i thread } := by
      T.Owes y d' ⟨s.kernel, seen, s.trace⟩ thread) :
      x.loc (s.reach T.K) = x.loc (T.K.space s.kernel) :=
      | @sample _ _ x => cases x <;> exact (holds.owing asking).2.2.elim
      | answer answer =>
      | reply replies =>
      | start j mode settled =>
      · cases holds.others i (own ▸ other) ▸ race
      · have drained := holds.mem.drained (.processor j) fun e => own (Agent.processor.inj e)
      ⟨rfl, withNotice_some shown ▸ wp.1 holds.allowed, _, rfl, withNotice_some shown ▸ ended⟩
    (allowed : T.goal.allowed trace) (after : T.W.Reachable trace w)
    (bytes : List Byte) : f.Writes (Bytes.loc (loc.zip bytes)) :=
    (heard : T.W.Step s.world (k, some e) w) :
    (none : ∀ j, (s.threads.get j).pinned = [])
    (owes : T.Owes y d' ⟨k, seen', trace⟩ thread) :
    (owes : ∀ y, T.p.Inv y u ⟨s.kernel, seen, s.trace⟩ →
    (T.f.Writes pins.written ∧ pins.contested = []) ∧
    (work : KernelStep T.h T.K (s.seenBy T.K T.i) T.i pins rest (some e) p)
    (work : KernelStep T.h T.K (s.seenBy T.K T.i) T.i pins rest none p) :
    (wp : ReqWp h (s.space K) f ⟨r, seen, d⟩ q Q) (answer : UserAnswer h K s i r q a r' m) :
    And.intro filled (wp.imp_left (And.imp_right (· granted.2)))
    cases answer with
    cases answer with
    cases e : s.threads.get T.i <;> try rfl
    cases served.exact known fun _ _ => unpinned none
    cases step with
    cases step with
    cases step with
    cases step with
    cases step with
    cases step with
    cases target.trans (place wp.1)
    exact .inl
    exact .inl ⟨rfl, holds.allowed, _, rfl, (withNotice_none shown ▸ ended :)⟩
    exact .inr (holds.change holds.mem (withNotice_some shown ▸ wp.1 holds.allowed) after
    exact .inr (holds.change mem holds.allowed holds.after ⟨⟨writes, filled.2⟩, granted, wp.2.2⟩)
    exact absurd heard (T.follows.quiet.unheard holds.undisturbed step)
    exact ⟨_, after, wp.2 _ sees.same⟩
    exact ⟨_, after, wp.2⟩
    exact ⟨holds.background step, by rw [e]; cases s.threads.get T.i <;> rfl⟩
    have ended : T.goal.Ended _ (some _) := over ▸ wp.2
    have ended : T.goal.Ended _ (some _) := over ▸ wp.2
    have mem := holds.mem.enqueueAll T.follows.valid
    have writes := List.forall_mem_append.2 ⟨wp.2.1, filled.1⟩
    have ⟨_, e⟩ := alone.threads T.i
    Kernel.loc_reach (Bool.and_eq_true_iff.1 wp).1
    obtain ⟨covers, wp⟩ | wp := wp
    obtain ⟨finished, step⟩ := step
    obtain ⟨now, step⟩ := step
    obtain ⟨ready, step⟩ := step
    obtain ⟨rfl, after⟩ := sees.fetch valid wp.1 served
    obtain ⟨rfl, after⟩ := sees.update valid wp.1 served
    refine .inr ?_
    rw [Thread.contested, (holds.owing e).1.2]; rfl
    subst shown
    subst shown
    T.goal.Finished { s with machine := p } ∨ T.Inv x d { s with machine := p } := by
    T.goal.Finished ⟨p, w, s.trace ++ [e]⟩ ∨ T.Inv x d ⟨p, w, s.trace ++ [e]⟩ := by
    T.Inv x d t ∧ (t.threads.get T.i).isRunning = (s.threads.get T.i).isRunning := by
    T.Inv y d' ⟨⟨s.threads.set T.i thread, k, m, s.status⟩, w, trace⟩ := by
    T.Inv y d' ⟨⟨s.threads.set T.i thread, k, s.mem, s.status⟩, s.world, s.trace⟩ :=
    T.Owes x d ⟨s.kernel, seen, s.trace⟩ thread :=
    T.Past x { s with machine := s.setThread T.i thread } ∨
    v.Intact K (xs.filter kept) :=
    Wp T.h (T.K.space v.kernel) T.f (T.p.Done T.f T.K T.W T.goal T.i x v)
    {f i seen r r' d q a m Q} (valid : f.Valid) (sees : Sees f s.mem (.processor i) seen)
    | @contest i j _ other race =>
    | choose allowed => exact .inr (holds.set ⟨filled, granted, wp _ allowed⟩)
    | commit user =>
    | delayedFault => exact .inr (holds.set ⟨⟨nofun, rfl⟩, (holds.owing now).imp_left (.intro rfl)⟩)
    | drain | drainOther => exact .inr (holds.set ⟨filled, granted, wp⟩)
    | fault => exact holds.set ⟨⟨nofun, rfl⟩, (holds.owing finished).imp_left (.intro rfl)⟩
    | flushCode =>
    | forget => exact keep (holds.mem.setPrefetched nofun)
    | fork _ inModel => exact nomatch inModel.symm.trans wp.1.1
    | forkOutside => exact holds.change holds.mem wp.1.2 after ⟨filled, granted, wp.2⟩
    | getModify => exact .inr (holds.set (keeps wp))
    | interrupt =>
    | kernel inside work => exact (holds.exchange inside work heard).imp_left .inl
    | kernel inside work => exact (holds.kernel inside work).imp_left .inl
    | load served =>
    | memory step => exact keep (holds.mem.internal step)
    | noFork inModel => exact nomatch inModel.symm.trans wp.1.1
    | noReply released => exact nomatch released.symm.trans wp.1
    | notify => exact holds.change holds.mem wp.1 after ⟨filled, granted, wp.2⟩
    | pageFault => exact .inr (holds.set ((holds.owing now).imp_right (·.2.2.1 _)))
    | peek | rmw | noSpawn => exact wp.elim
    | pin =>
    | pinLoose =>
    | pinRead =>
    | prefetch => exact keep (holds.mem.addCopy T.follows.valid)
    | receive fitting =>
    | scanNonzero => exact .inr (holds.set (keeps (wp _)))
    | send =>
    | signal due =>
    | spawn | exec => exact wp.elim
    | store served =>
    | stutter => exact ⟨seen, holds⟩
    | syscall entered =>
    | unpin => exact .inr (holds.set ⟨filled, granted.imp_left (·.filter), wp⟩)
    | user _ step => cases step
    | user asking step =>
    | user now step =>
    | wake => exact .inr (holds.set ⟨filled, granted, wp.2⟩)
    · cases served
    · obtain ⟨rfl, after⟩ := sees.load rfl (without_free none any covers _ ▸ served)
    ∃ seen', Sees f m (.processor i) seen' ∧ Q a ⟨r', seen', d⟩ := by
    ⟨seen, { holds with mem }⟩
  (holds : T.Holds x d s seen)
  after : T.W.Reachable s.trace s.world
  allowed : T.goal.allowed s.trace
  by_cases own : j = T.i
  cases answer with
  cases l with
  cases step with
  cases step with
  cases step with
  cases step with
  cases step with
  cases work with
  cases work with
  Decidable.byContradiction fun other => present (e ▸ holds.others j other)
  e ▸ holds.owes
  f : Footprint
  follows : Refines isa h f K W goal i p
  generalize shown : none = e at work
  generalize shown : some e = e' at work
  goal : TraceSpec I
  h : UserConfig
  have after := holds.after.event heard
  have keep {m} (mem : Sees T.f m (.processor T.i) seen) : T.Inv x d { s with mem := m } :=
  have keeps {x rest} (wp : View.Keeps T.K T.i _ x pins.held ∧ rest) :=
  have more {x} (wp : View.Grants T.K _ [x]) := granted.imp_left wp.pin
  have place {x} (wp : View.Grants T.K ⟨s.kernel, seen, s.trace⟩ [x]) :
  have ⟨_, alone⟩ := step.machine
  have ⟨filled, granted, wp⟩ := holds.owing inside
  have ⟨filled, granted, wp⟩ := holds.owing inside
  holds.change holds.mem holds.allowed holds.after owes
  i : Nat
  intro step
  isa : Isa
  K : Kernel I κ
  List.all_eq_true.2 fun x e => List.all_eq_true.1 all x (List.mem_filter.1 e).1
  List.forall_mem_map.2 fun x inside => writes x.1 (List.of_mem_zip inside).1
  mem : Sees T.f s.mem (.processor T.i) seen
  obtain other | rfl | rfl | rfl := l.by_cases T.i
  obtain ⟨l, _⟩ := l
  obtain ⟨l, _⟩ := l
  obtain ⟨y, next, here⟩ | ⟨-, here⟩ := holds.owing ready
  others : ∀ j, j ≠ T.i → s.threads.get j = .absent
  owes : T.Owes x delayed ⟨s.kernel, seen, s.trace⟩ (s.threads.get T.i)
  p : Spec I κ σ
  refine ⟨seen', fun j other => ?_, holds.running, mem, allowed, after, ?_⟩
  running : s.status = none
  rw [UserMachine.seenBy_eq granted.2] at work
  rw [UserMachine.seenBy_eq granted.2] at work
  T.goal.Finished s ∨ ∃ y delayed, T.p.Next x y ∧ T.Inv y delayed s
  W : World I ω
  | .absent => T.goal.mayWait
  | .inKernel pins rest =>
  | .ready u => T.p.After x delayed u v
  | .running saved delayed rest => v.Current T.K T.i ∧
  | _ => exact absurd (congrArg some (holds.only rfl (alone.present rfl))) other
  | answer answer =>
  | answer answer =>
  | any within => exact ⟨_, sees, wp _ within⟩
  | background =>
  | changeTlb => exact ⟨_, sees, wp _⟩
  | choice allowed => exact ⟨_, sees, wp _ allowed⟩
  | copyOut _ target _ same =>
  | endAll over =>
  | endAll over =>
  | endThread goesOn =>
  | endThread goesOn => exact .inr (holds.set (goesOn ▸ wp.2 : T.goal.Ended _ none))
  | fence served => exact ⟨_, sees.fence valid served, wp⟩
  | fetch served =>
  | load _ any served =>
  | ofMachine step =>
  | ofMachine step =>
  | ofMachine step =>
  | ofMachine step =>
  | ofMachine step =>
  | ofWorld _ step => exact ⟨seen, { holds with after := holds.after.silent step }⟩
  | persist => exact ⟨_, sees, wp⟩
  | readMsr known => exact ⟨_, sees, wp _ known⟩
  | resume => exact .inr (holds.set wp)
  | resume | copyOut => cases shown
  | rmw _ served known =>
  | signal => exact absurd step holds.calm
  | store served => exact ⟨_, sees.store valid wp.1 served, wp.2⟩
  | sync step => obtain ⟨_, ⟨⟩⟩ := step
  | sync step => obtain ⟨_, ⟨⟩⟩ := step
  | sync step => obtain ⟨_, ⟨⟩⟩ := step
  | sync step heard =>
  | sync step heard =>
  | translate => exact ⟨_, sees, wp.1⟩
  | unpromised strays => exact ⟨_, sees, wp.2.2 _ strays.1⟩
  · exact (holds.delay step).imp_right (.intro _)
  · exact (holds.work step).imp_right (.intro _)
  · exact .inl (.inr ⟨y, d', next, holds.set (owes y here)⟩)
  · exact .inr (holds.set (owes x here))
  · exact .inr ⟨_, (holds.idle step other).1⟩
  · exact .inr ⟨_, holds.retire step⟩
  · exact holds.others j own ▸ rfl
  · rw [Threads.get_set', if_neg other, holds.others j other]
  · rwa [Threads.get_set', if_pos rfl]
  · subst own
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What holds at every step of a lone thread that follows a plan. -/
/-- A thread that follows a plan. -/
/-- Leaving `ready`, from whichever point of the plan holds. -/
/-- The step from `x` is over. -/
/-- What is left of the step from `x` ends well. -/
@[expose] public section
abbrev Step := Closed.Step T.isa T.h T.K T.W
def Inv (x : σ) (delayed : Bool) (s : Closed I κ ω) : Prop := ∃ seen, T.Holds x delayed s seen
def Owes (x : σ) (delayed : Bool) (v : View I κ) : Thread I κ → Prop
def Past (x : σ) (s : Closed I κ ω) : Prop :=
end Follower
end Follower.Holds
end X86.User
include holds
module
namespace Follower
namespace Follower.Holds
namespace X86.User
public import X86Demo.ProofInfra.Proofs.Finished
public import X86Demo.ProofInfra.Proofs.Holds
public import X86Demo.ProofInfra.Proofs.Progress
public import X86Demo.ProofInfra.Proofs.Sees
structure Follower (I : Interface) (κ σ ω : Type) where
structure Holds (x : σ) (delayed : Bool) (s : Closed I κ ω) (seen : Contents) : Prop where
theorem background {k} (step : T.Step s ⟨.background, k⟩ t) : T.Inv x d t := by
theorem begin {u d' thread} (ready : s.threads.get T.i = .ready u)
theorem calm {j k} : ¬ T.Step s ⟨.signal j, k⟩ t := by
theorem change {y d' thread k m seen' trace w} (mem : Sees T.f m (.processor T.i) seen')
theorem delay {k} (step : T.Step s ⟨.delay T.i, k⟩ t) : T.Past x t ∨ T.Inv x true t := by
theorem exchange {pins rest e p k w} (inside : s.threads.get T.i = .inKernel pins rest)
theorem Footprint.Writes.zip {f : Footprint} {loc : Loc} (writes : f.Writes loc)
theorem idle {l} (step : T.Step s l t) (other : l.1.owner ≠ some T.i) :
theorem kernel {pins rest p} (inside : s.threads.get T.i = .inKernel pins rest)
theorem only {j thread} (e : s.threads.get j = thread) (present : thread ≠ .absent) : j = T.i :=
theorem owing {thread} (e : s.threads.get T.i = thread) :
theorem ReqWp.answer {h : UserConfig} {K : Kernel I κ} {s : UserMachine I κ}
theorem retire {k} (step : T.Step s ⟨.commit T.i, k⟩ t) : T.Inv x false t := by
theorem set {y d' thread k} (owes : T.Owes y d' ⟨k, seen, s.trace⟩ thread) :
theorem step {l} (step : T.Step s l t) : T.Past x t ∨ ∃ d', T.Inv x d' t := by
theorem uncontested (j) : (s.threads.get j).contested = [] := by
theorem undisturbed (j) : s.disturbed j = none := s.undisturbed (holds.uncontested j)
theorem View.Intact.filter {K : Kernel I κ} {v : View I κ} {xs kept} (all : v.Intact K xs) :
theorem work {k} (step : T.Step s ⟨.progress T.i, k⟩ t) : T.Past x t ∨ T.Inv x d t := by
variable (T : Follower I κ σ ω)
variable {I : Interface} {κ σ ω : Type}
variable {T : Follower I κ σ ω} {x : σ} {d : Bool} {s t : Closed I κ ω} {seen : Contents}

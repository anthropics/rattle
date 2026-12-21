










































        fun _ => by cases q <;> rfl⟩⟩
        set b (.running (rest _)) _⟩
        UserMachine.seenBy] using ok
      (by simpa only [UserMachine.drained, fun j => (b.each j).runs] using done),
      by simp [b.length], fun i => ?_⟩
      exact ⟨_, .kernel inside (.answer a) free, _, rfl, set b (.refl _) _⟩
      exact ⟨_, .user (same now rfl) (.start j mode settled), _, rfl, set b (.running (isas ..)) _⟩
      exact ⟨_, .user (starts now) (by constructor), _, rfl, set b (.refl _) _⟩
      exact ⟨_, .user e (.answer (answer (s := s.seenBy K _) b a)), _, rfl,
      exact ⟨_, .user e (.pageFault cause), _, rfl, set b (.running (rest _)) _⟩
      exact ⟨_, .user e (.sample a), _, rfl, set b (.running (rest _)) _⟩
      exact ⟨live, fun _ => ⟨funext fun kind => by cases q <;> cases kind <;> rfl,
      fun k t => ⟨_, .step t.2.1 (next k t).choose_spec.1, (next k t).choose_spec.2⟩
      funext fun _ => by simp only [UserMachine.nonzero, lent b]
      have ⟨_, e, rest⟩ := starts now
      have ⟨_, e, rest⟩ := starts now
      have ⟨_, e, rest⟩ := starts now
      obtain ⟨_, a, _, rfl, b⟩ := kernelAnswer (s := s.seenBy K i) b a
      refine ⟨_, .kernel inside (.copyOut pieces target copy ?_) free, _, rfl, set b (.refl _) _⟩
      rfl
      rfl, fun k => alike (state k).2.2, m.fair fun k => (state k).2.2⟩
      served
      set b (.refl _) _⟩
      simp only [UserMachine.peek, lent b]
      simpa only [UserMachine.copyingTo, (b.each i).lent, (b.each i).contested,
      t.world = s.world := by
      UserMachine.reach, UserMachine.seenBy] using race
      using this
      x, rfl, b⟩
      ∀ seen, t.updates space seen = u.updates space seen := by
    (b.each i).same e no
    (b.each i).same e no
    (live : t.Modelled K x i) : Starts t r d u := by
    (live : ∀ i, (t.threads.get i).Modelled K (t.seenBy K i).kernel i) :
    (safe : Defined small h K W s) :
    (y : Closed.Step large h K W s l s') (b : Behind t s) (live : t.Modelled K W) :
    (y : KernelAnswer h K s i q a e s') :
    (y : Reachable large h K W s u) : ∃ t, Reachable small h K W s t ∧ B t u := by
    (y : UserAnswer h K s i r q a r' m) : UserAnswer h K { s with threads := x } i r q a r' m := by
    admits ▸ live.promises.acts⟩
    AllUnder (x.set i t) (y.set i u) := by
    cases b with
    cases b with
    cases fair
    cases w with
    cases y with
    constructor <;> simpa only [Often, parts, UserMachine.seenBy]
    Defined large h K W s ∧ Closed.Simulates small h K W s large R := by
    exact .load free (by simpa only [UserMachine.Unknown, lent b, UserMachine.space] using any)
    exact .rmw _ served (by simpa only [UserMachine.holdsUnpinned, lent b] using known)
    exact live.promises.samples i _ _ _ _ e
    exact m.covered b (safe t r)
    exact same ▸ ⟨_, .peek, x, rfl, b⟩
    exact same ▸ ⟨_, .scanNonzero, x, rfl, b⟩
    exact ⟨_, .drainOther
    exact ⟨_, .fork junk inModel ⟨can.1.trans b.length.symm, can.2⟩ (lent b ▸ pinned), _, rfl,
    exact ⟨_, .noFork inModel (b.length.symm ▸ cannot :), x, rfl, b⟩
    exact ⟨_, .noSpawn (b.length.symm ▸ cannot :), x, rfl, b⟩
    exact ⟨_, .ofMachine y, z, b.2⟩
    exact ⟨_, .ofWorld running (b.2.1.symm ▸ y :), b.1, rfl, b.2.2⟩
    exact ⟨_, .step r y, b⟩
    exact ⟨_, .sync y (b.2.1 ▸ w), z, rfl, b.2.2 ▸ rfl⟩
    exact ⟨_, input b ▸ (b.each i).pins ▸ .reread i junk (disturbed b ▸ y), _, rfl, b⟩
    exact ⟨⟨⟨fun k => (state k).1, r.label, fun k => (next k (state k)).choose_spec.1⟩, rfl⟩,
    fun i _ _ _ _ _ e => live.describes i _ _ _ _ _ (same e rfl),
    fun i _ _ _ _ _ e => live.promises.replies i _ _ _ _ _ (same e rfl), fun i _ _ _ _ e => ?_,
    fun i _ _ y => live.describesChange i _ _ (disturbed b ▸ y),
    funext fun _ => by simp only [UserMachine.accepts, UserMachine.holdsUnpinned, lent b]
    have inside := same inside rfl
    have next k (t : At k) := m.step (r.step k) t.2.2 (safe _ t.2.1)
    have parts k := (b k).parts (K := K) (W := W)
    have running := (congrArg UserMachine.status e).trans running
    have same : s.nonzero i = UserMachine.nonzero { s with threads := x } i :=
    have same : s.peek K i buffer = UserMachine.peek K { s with threads := x } i buffer := by
    have ⟨_, e, _⟩ := b.1
    have ⟨_, y, b⟩ := m.step y b (safe t r)
    have ⟨_, y, z⟩ := step isas y b.1 live.machine.threads
    have ⟨_, y, z⟩ := step isas y b.1 live.machine.threads
    have ⟨t, r, b⟩ := ih
    let state : ∀ k, At k := Nat.rec ⟨s, .start, r.first.symm ▸ m.refl s⟩
    Mimics small large h K W Behind where
    refine ⟨_, .act (s := { s with threads := x }) once running ?_ hit, _, rfl,
    refine ⟨_, .contest _ other ?_, _, rfl, set b (b.each i).contest _⟩
    s.Modelled K W := by
    simpa only [(b.each i).pins, (b.each j).lent, ((b.each j).covered (live j)).2,
    simpa only [(b.each i).pins, (each j).2, yields b, UserMachine.reach, UserMachine.seenBy]
    t = u := by
    t.blocked K W = s.blocked K W ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.kernel = s.kernel ∧
    u.Modelled K x i ∧ ∀ space, t.accesses space = u.accesses space ∧
    u.pinnedForWrite := by cases b <;> rfl
    Under (t.contest loc) (u.contest loc) := by
    unfold UserMachine.contests at race ⊢
    unfold UserMachine.racesWith at this ⊢
    UserMachine.disturbed { s with threads := x } i = s.disturbed i := by
    UserMachine.input { s with threads := x } i = s.input i := by
    UserMachine.pinnedForWrite { s with threads := x } = s.pinnedForWrite :=
    UserMachine.yields { s with threads := x } = s.yields :=
    {K : Kernel I κ} {W : World I ω}
    | _ => exact ⟨live, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    | _ => rfl
    | answer a =>
    | answer a =>
    | ask _ rest => exact ⟨_, rfl, rest⟩
    | ask q =>
    | commit user => exact ⟨_, .user (starts now) (.commit user), _, rfl, set b (.refl _) _⟩
    | copyOut pieces target copy ok =>
    | endAll y => exact ⟨_, .kernel inside (.endAll y) free, _, rfl, rfl, fun _ => .refl _⟩
    | endThread y z => exact ⟨_, .kernel inside (.endThread y z) free, _, rfl, set b (.refl _) _⟩
    | fault | delayedFault =>
    | interrupt => exact ⟨_, .user (same now rfl) .interrupt, _, rfl, set b (.refl _) _⟩
    | pageFault cause =>
    | resume => exact ⟨_, .kernel inside .resume free, _, rfl, set b (.refl _) _⟩
    | sample a =>
    | signal due => exact ⟨_, .user (same now rfl) (.signal due), _, rfl, set b (.refl _) _⟩
    | start j mode settled =>
    | stuck => exact live.elim
    | stuck => exact live.elim
    | syscall user => exact ⟨_, .user (starts now) (.syscall user), _, rfl, set b (.refl _) _⟩
    · simpa only [Threads.get_contest] using (b.each i).contest
    · simpa only [UserMachine.accepts, UserMachine.holdsUnpinned, lent b] using ok
    ∃ t', Closed.Step small h K W t l t' ∧ Behind t' s' := by
    ∃ t', KernelAnswer h K { s with threads := x } i q a e t' ∧ Below t' s' := by
    ∃ t', Step small h K t l t' ∧ Below t' s' := by
    ∃ t', t.Step small h K W l t' ∧ B t' s'
  (Subset.mimics (isaWithin_below sub)).follows Subset.Behind.alike
  Below t.machine s.machine ∧ t.world = s.world ∧ t.trace = s.trace
  cases b
  cases b <;> rfl
  cases b <;> rfl
  cases b <;> rfl
  cases b with
  cases b with
  cases b with
  cases this <;> constructor
  cases this <;> rfl
  cases this <;> simp
  cases y with
  cases y with
  cases y with
  cases y with
  covered : ∀ {s t}, B t s → t.Modelled K W → s.Modelled K W
  covered := Behind.covered
  dsimp only
  each : ∀ i, Under (x.get i) (y.get i)
  fair : ∀ {f g label}, (∀ k, B (f k) (g k)) → Closed.Fair K W g label → Closed.Fair K W f label
  fair b fair := by
  funext fun _ => by simp only [UserMachine.yields, b.length, fun i => (b.each i).absent]
  funext junk pins
  generalize x.get i = p, s.threads.get i = q at this
  generalize x.get i = p, s.threads.get i = q at this
  generalize x.get i = p, s.threads.get i = q at this ⊢
  have := b.each i
  have := b.each i
  have := b.each i
  have := lent (s := s.setThread i .absent) (set b (.refl _) i)
  have admits : UserMachine.accepts K { s.machine with threads := x } = s.accepts K :=
  have each i := (b.each i).covered (live.machine.threads i)
  have same {i u} (e : s.threads.get i = u) (no : busy u = false) : x.get i = u :=
  have same {i u} (e : s.threads.get i = u) (no : busy u = false) : x.get i = u :=
  have starts {i r d u} (e : s.threads.get i = .running r d u) := (b.each i).starts e (live i)
  induction y with
  length : x.length = y.length
  obtain ⟨t, _, _⟩ := t
  obtain ⟨t, _, _⟩ := t
  obtain ⟨x, rfl, b⟩ := b
  obtain ⟨x, rfl, b⟩ := b
  obtain ⟨⟨x, rfl, b⟩, rfl, rfl⟩ := b
  obtain ⟨⟨x, rfl, b⟩, rfl, rfl⟩ := b
  refine ⟨by simp only [Threads.length_set, b.length], fun j => ?_⟩
  refine ⟨fun u r => ?_, fun u r => (m.reaches safe r).imp fun _ => .imp_right alike, fun r => ?_⟩
  refine ⟨funext fun i => ?_, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, b.length, fun i => ?_⟩
  refine ⟨⟨fun i => (each i).1, fun i j y ne => ?_⟩, fun i task a w m ok => ?_, live.defined,
  refl : ∀ s, B s s
  refl := Behind.refl
  rfl
  rw [Threads.get_set, Threads.get_set]
  simp only [Closed.blocked, UserMachine.seenBy]
  simp only [UserMachine.input, ← this]
  split
  step : ∀ {l s s' t}, Closed.Step large h K W s l s' → B t s → t.Modelled K W →
  step := closedStep isas
  subst e
  subst e
  Threads.flatMap_congr b.length fun i => (b.each i).lent
  unfold UserMachine.disturbed
  | .ask q k => ∃ j, t = .running r d (.ask q j) ∧ ∀ a, (j a).Below (k a)
  | .running .. => true
  | @contest i j _ other race =>
  | @kernel i _ _ _ _ inside w free =>
  | @peek buffer =>
  | _ => constructor <;> assumption
  | _ => exact ⟨_, by constructor <;> assumption, x, rfl, b⟩
  | _ => false
  | act once running ok hit =>
  | drainOther done =>
  | forget i => exact ⟨_, .forget i, _, rfl, b⟩
  | fork junk inModel can pinned =>
  | load free any served =>
  | memory a => exact ⟨_, .memory a, _, rfl, b⟩
  | noFork inModel cannot =>
  | noSpawn cannot =>
  | ofMachine y =>
  | ofWorld running y =>
  | pinLoose junk => exact input b ▸ ⟨_, .pinLoose junk, x, rfl, b⟩
  | prefetch i la a code => exact ⟨_, .prefetch i la a code, _, rfl, b⟩
  | refl (t) : Under t t
  | refl => cases u <;> first | rfl | exact ⟨_, rfl, fun _ => .refl _⟩
  | refl => exact .refl _
  | refl => exact ⟨live, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | reread i junk y =>
  | rmw _ served known =>
  | running b =>
  | running b =>
  | running b => exact .running b
  | running {r d} {t u : Prog Regs} (rest : t.Below u) : Under (.running r d t) (.running r d u)
  | scanNonzero =>
  | spawn can => exact ⟨_, .spawn ⟨can.1.trans b.length.symm, can.2⟩, _, rfl, set b (.refl _) _⟩
  | start => exact ⟨s, .start, m.refl s⟩
  | step _ y ih =>
  | stutter => exact ⟨_, .stutter, _, rfl, b⟩
  | sync y w =>
  | translate => exact .translate
  | u => t = .running r d u
  | user now y =>
  · cases no
  · exact b.each j
  · exact yields b ▸ (b.each i).pins ▸ live.worldRaceFree i task a w m (admits ▸ ok)
  · exact z
  · have := live.machine.raceFree i j y ne
  · have ⟨_, e, _⟩ := (b.each i).starts e (live.machine.threads i)
  · have ⟨t, r, b⟩ := m.reaches safe r
  · let At k := { t // Reachable small h K W s t ∧ B t (r.state k) }
  · rfl
  ⟨b.2.1 ▸ b.2.2 ▸ rfl, b.1.alike⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `SubsetSuffices`. A `Defined` process with fewer instructions follows one with more. -/
/-- A modelled thread is not stuck, so its tree starts as the larger one does. -/
/-- While it is modelled, `small` follows each step of `large`. -/
@[expose] public section
def Behind (t s : Closed I κ ω) : Prop :=
def Below (t s : UserMachine I κ) : Prop := ∃ x, t = { s with threads := x } ∧ AllUnder x s.threads
def busy : Thread I κ → Bool
def Starts (t : Thread I κ) (r : Regs) (d : Bool) : Prog Regs → Prop
end
end Subset
end X86.User
inductive Under : Thread I κ → Thread I κ → Prop
module
namespace Subset
namespace X86.User
public import X86.Proofs.Subset
public import X86User.Proofs.Lent
public import X86User.Theorems
section
structure AllUnder (x y : Threads I κ) : Prop where
structure Mimics : Prop where
theorem answer (b : AllUnder x s.threads) {i r q a r' m}
theorem Behind.alike {t s : Closed I κ ω} (b : Behind t s) : t.EqUpToRest s :=
theorem Behind.covered {s t : Closed I κ ω} (b : Behind t s) (live : t.Modelled K W) :
theorem Behind.parts {s t : Closed I κ ω} (b : Behind t s) :
theorem Behind.refl (s : Closed I κ ω) : Behind s s := ⟨⟨_, rfl, rfl, fun _ => .refl _⟩, rfl, rfl⟩
theorem Below.alike {t s : UserMachine I κ} (b : Below t s) : t.EqUpToRest s := by
theorem closedStep {l} {s s' t : Closed I κ ω} (isas : small.Below large)
theorem disturbed (b : AllUnder x s.threads) {i} :
theorem input (b : AllUnder x s.threads) {i} :
theorem kernelAnswer (b : AllUnder x s.threads) {i q a e}
theorem lent (b : AllUnder x s.threads) :
theorem mimics (isas : small.Below large) :
theorem Mimics.follows {R} (m : Mimics small large h K W B) (alike : ∀ {s t}, B t s → R t s)
theorem Mimics.reaches {u} (m : Mimics small large h K W B) (safe : Defined small h K W s)
theorem set {x y : Threads I κ} (b : AllUnder x y) {t u} (z : Under t u) (i) :
theorem step {l t} (isas : small.Below large) (y : Step large h K s l s') (b : Below t s)
theorem subsetSuffices : Theorems.SubsetSuffices := fun _ _ _ _ _ _ _ _ _ sub =>
theorem Under.absent {t u : Thread I κ} (b : Under t u) : t.isAbsent = u.isAbsent := by
theorem Under.contest {t u : Thread I κ} {loc} (b : Under t u) :
theorem Under.contested {t u : Thread I κ} (b : Under t u) : t.contested = u.contested := by
theorem Under.covered {t u : Thread I κ} {x i} (b : Under t u) (live : t.Modelled K x i) :
theorem Under.lent {t u : Thread I κ} (b : Under t u) : t.pinnedForWrite =
theorem Under.pins {t u : Thread I κ} (b : Under t u) : t.pinned = u.pinned := by cases b <;> rfl
theorem Under.runs {t u : Thread I κ} (b : Under t u) : t.isRunning = u.isRunning := by
theorem Under.same {t u v : Thread I κ} (b : Under t v) (e : v = u) (no : busy u = false) :
theorem Under.starts {t v : Thread I κ} {r d u x i} (b : Under t v) (e : v = .running r d u)
theorem yields (b : AllUnder x s.threads) :
variable (small large h K W B) in
variable {B : Closed I κ ω → Closed I κ ω → Prop} {s : Closed I κ ω}
variable {I : Interface} {κ ω : Type} {small large : Isa} {h : UserConfig}
variable {s s' : UserMachine I κ} {x : Threads I κ}

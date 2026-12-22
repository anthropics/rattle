




















































        .bind (.refl _) fun _ => .ite (.refl _) h
        .bind (.refl _) fun _ => h
      ((h ..).bind fun _ => .refl _).supervise _
      ((q.state t).processors.get i).status.atRest = ((r.state t).processors.get i).status.atRest :=
      ((r.state t).processors.get i).status.runnable ∧
      (Fair r.state r.label → Fair q.state q.label) := by
      Follows ((machine small cfg).closed interrupts) d' t :=
      fun _ => .refl _) fun _ => .refl _
      q.label = r.label ∧ (∀ t, (q.state t).EqUpToRest (r.state t)) ∧
      x, rfl, b⟩
      ⟨_, .shootdown before after sent (eq ▸ h.asking retired) issuer.cores target.cores code, ?_⟩
    (b : d.Below c)
    (b : d.Below c) (live : d.Live) : ∃ d', Step small p cpu ram d e d' ∧ d'.Below c' := by
    (b : t.Below s) (live : ∀ i, (t.processors.get i).Live) :
    (cycleWith run small).Below (cycleWith run large) :=
    (cycleWithin small).Below (cycleWithin large) := cycleWith_below _ sub
    (f : Follows ((machine small cfg).closed interrupts) d s) :
    (f : ∀ t, Follows S (q.state t) (r.state t)) : Fair q.state q.label := by
    (fair : Fair r.state r.label) (label : q.label = r.label)
    (fetch small seen held p).Below (fetch large seen held p) := by
    (h : (machine large cfg).closed interrupts s l t)
    (i) : AllBelow (x.set i d) (y.set i c) := fun j => by
    (if c then x else z).Below (if c then y else w) := by
    (isaWithin small).Below (isaWithin large) := by
    (live : ∀ i, (t.processors.get i).Live) : t.EqUpToRest s := by
    (next : ∀ a, (f a).Below (g a)) : (t.bind f).Below (u.bind g) := by
    (next : ∀ a, (f a).Below (g a)) : (x >>= f).Below (y >>= g) :=
    (r : ((machine large cfg).closed interrupts).Run)
    (s.processors.get i).Live := safe s .start i
    (safe : ((machine small cfg).closed interrupts).Defined (r.state 0)) :
    (sub : ∀ bytes i, small bytes i = true → large bytes i = true) (seen held p) :
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (sub : ∀ r bytes i, small r bytes i = true → large r bytes i = true) :
    (Virt.supervise during t).Below (Virt.supervise during u) := by
    (within a m).Below (within b m) := by
    .bind (.refl _) fun _ => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
    .bind (.refl _) fun _ => .bind (fun _ _ => ((cycle ..).bind fun _ => .refl _).bind
    .bind (.refl _) fun _ => cycleWith_below _ sub
    .bind (fetch_below (sub r) _ _ _) fun _ => .refl _
    Answer p cpu ram { c with status := s } q a e { c' with status := s } := by
    c.CanAccept := by
    cases b with
    cases b with
    cases z with
    cases z with
    cases z with
    cases z with
    cases z with
    cases z with
    cases z with
    cases z with
    d.ignores = c.ignores ∧ d.apic = c.apic := by
    d.status.isWaiting = c.status.isWaiting ∧ d.wakeDue = c.wakeDue := by
    d.status.runnable = c.status.runnable ∧ d.status.atRest = c.status.atRest := by
    exact .bind (.bind (.refl _) (when_below (within_below (sub _ _) _))) fun _ => ih _ _
    exact .bind (.bind (.refl _) fun _ => when_below (within_below (sub _ _) _) _) fun _ => ih _ _
    exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => .bind (.refl _) fun _ => ih _ _
    exact .bind (.refl _) fun | none => .refl _ | some _ => ih _ _ _
    exact ⟨_, .processor h (served.cores x), _, rfl, b.set z i⟩
    exact ⟨_, .skipShootdown before after sent (eq ▸ allowed) (eq ▸ bystander) issuer.cores,
    exact ⟨_, .start rfl, _, rfl, .running (isas ..)⟩
    exact ⟨_, rfl, b.set (by exact ⟨u, rfl, h⟩) _⟩
    exact ⟨_, rfl, b.set (by exact ⟨u, rfl, h⟩) _⟩
    fun t => (alike t).mem, fun t => (alike t).platform, MonitorTriggered,
    fun t => (state t).2.1.alike (state t).2.2.live, (·.follow rfl fun t => (state t).2)⟩
    fun t d => ⟨_, (next t d).choose_spec.2⟩
    fun t i => ((alike t).processors i).canTake, fun t i => ((alike t).processors i).awaits]
    have ⟨_, eq, _⟩ := b y.target
    have ⟨d, h, z⟩ := h.below isas (b i) (live i)
    have ⟨u, eq, h⟩ := b y.target
    have ⟨u, eq, h⟩ := b y.target
    let ⟨_, e, b⟩ := (f t).1
    obtain rfl : s = .ready := by rw [h] at b; cases b; rfl
    obtain ⟨_, status, _⟩ := c
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    obtain ⟨t, rfl, z⟩ := (h ▸ b).tree
    Processor.Below.runnable (e ▸ b i) ((f t).2.live i)
    Processor.MostUrgent,
    refine
    refine .bind (.refl _) fun r => ?_
    refine ⟨_, .splitShootdown before after sent allowed first issuer.cores, ?_⟩
    rw [fetch, fetch]
    Serve cfg M { s with processors := x } i e { s' with processors := x } := by
    ShootdownOrdered cfg M { s with processors := x } y i := by
    simp only [Machine.shootdown, eq]
    simp only [Machine.splitShootdown, eq]
    simp only [quiescent, Processor.ignoresTimer, fun i => (each i).1.ignores]
    split
    split
    split
    unfold isaWithin
    { s with processors := x } ∧ AllBelow x s.processors
    {c c' d : Processor}
    | _ => exact ⟨.running rfl, rfl⟩
    | ask => exact ⟨_, .readAhead allowed rfl a, _, rfl, b⟩
    | ask => exact ⟨_, .setDirty rfl a g, _, rfl, b⟩
    | ask _ rest => exact ⟨_, .answer rfl (a.status _), _, rfl, .running (rest _)⟩
    | ask _ rest => exact ⟨_, .answerEarly rfl held a, _, rfl, .running (rest _)⟩
    | done => exact ⟨_, .commit rfl, .refl _⟩
    | exit => exact ⟨_, .raise rfl, _, rfl, .running (isas ..)⟩
    | exit => exact ⟨_, .resume rfl, .refl _⟩
    | exit => exact ⟨_, .stop rfl, .refl _⟩
    | refl => exact ⟨_, .lease h, .refl _⟩
    | running => cases (useLease_none rfl _).symm.trans h
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    | stuck => exact absurd live Live.tree
    · exact (cycle ..).bind fun _ => .refl _
    · exact (cycleWithin_below sub ..).bind fun _ => .refl _
    · exact (Sem.Below.bind (.refl _) (fun _ => watch (edge fresh)) ..).bind fun _ => .refl _
    · exact .bind (.refl _) fun _ => .ite (.refl _) <| .ite (.refl _) <| .ite (.refl _) <|
    · exact .ite (.refl _) <| .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
    · exact h
    ∃ d', (machine small cfg).closed interrupts d l d' ∧
    ∃ q : ((machine small cfg).closed interrupts).Run, q.state 0 = r.state 0 ∧
    ∃ t', Step small cfg M t l t' ∧ Below t' s' := by
    ∃ t, s = .running x t ∧ t.Below u := by
  .bind (.refl _) fun r => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
  cases a with
  cases e with
  cases fair
  cases h
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  cases h with
  constructor <;> simpa only [Often, Processor.Takes, label, runnable, Processor.MostUrgentIs,
  d.Below s ∧ S.Defined d
  exact ⟨_, rfl, b.set (by exact ⟨u, rfl, h⟩) i⟩
  exact ⟨fun i => (each i).1, rfl, rfl, by simp only [outcome, calm, fun i => (each i).2]⟩
  exact ⟨⟨fun t => (state t).1, r.label, fun t => (next t (state t)).choose_spec.1⟩, rfl, rfl,
  fun _ _ _ _ _ r sub safe => (isaWithin_below sub).follow r safe
  fun c r => (h c r).bind fun z => next z.1 c z.2
  fun h => h gap rfl
  have alike t := (f t).1.alike (f t).2.live
  have calm : quiescent { s with processors := x } = s.quiescent := by
  have cycle : (Virt.cycleWithin small).Below (Virt.cycleWithin large) :=
  have each i := (b i).alike (live i)
  have edge {m m'} (h : Sem.Below m m') : (Virt.boundary none m).Below (Virt.boundary none m') := by
  have fresh : (Virt.afresh (Virt.cycleWithin small)).Below _ := .bind (.refl _) fun _ =>
  have next t (d : At t) := d.2.step isas (r.step t)
  have pulse := b.pulse
  have runnable t i : ((q.state t).processors.get i).status.runnable =
  have watch {s m m'} (h : Sem.Below m m') : (Virt.supervised s m).Below (Virt.supervised s m') :=
  have ⟨u, eq, h⟩ := b i
  induction h generalizing during with
  induction h with
  induction p generalizing seen held with
  induction t with
  intro c r e
  let At t := { d // Follows ((machine small cfg).closed interrupts) d (r.state t) }
  let state : ∀ t, At t := Nat.rec ⟨_, ⟨_, rfl, fun _ => .refl _⟩, safe⟩
  let ⟨d', st, b⟩ := h.1.below isas f.1 f.2.live
  obtain ⟨_, status, _, a, _⟩ := c
  obtain ⟨_, status, _, a, _⟩ := c
  obtain ⟨s, rfl, b⟩ := b
  obtain ⟨s, rfl, h⟩ := h
  obtain ⟨s, rfl, h⟩ := h
  obtain ⟨x, rfl, b⟩ := b
  obtain ⟨x, rfl, b⟩ := b
  obtain ⟨x, rfl, b⟩ := b
  rw [Table.get_set', Table.get_set']
  simp only [Machine.timerStep, eq]
  split
  split <;> assumption
  {M : MemorySystem (Fin n) (Memory (Fin n))} {s s' t : X86Machine n}
  | @processor i _ _ _ h served =>
  | @running x _ _ b => cases b <;> cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd live Live.tree
  | @shootdown before after y _ sent retired issuer target code =>
  | @skipShootdown before after y sent allowed bystander issuer =>
  | @splitShootdown before after y sent allowed first issuer =>
  | _ => constructor
  | accepted e => cases e <;> exact .refl _
  | alone h => exact .alone h
  | answer h a =>
  | answerEarly h held a =>
  | any h => exact .any h
  | ask (q) {j k : q.Ans → Prog α} (rest : ∀ a, Below (j a) (k a)) : Below (.ask q j) (.ask q k)
  | ask _ _ ih =>
  | ask _ _ ih => exact .ask _ ih
  | ask _ _ ih => exact .ask _ ih
  | choice h => exact .choice h
  | commit h =>
  | device h => exact ⟨_, .device h, x, rfl, b⟩
  | deviceInterrupt => exact ⟨_, .deviceInterrupt, x, rfl, b⟩
  | done (a) : Below (.ret a) (.ret a)
  | done => exact next _
  | done | exit => exact .refl _
  | drained a => exact .drained a
  | evict h => exact ⟨_, .evict h, s, rfl, b⟩
  | exception => exact .refl _
  | exit (x) : Below (.exit x) (.exit x)
  | exit => exact .exit _
  | exit => exact .exit _
  | false => .refl _
  | false => exact fun _ _ => .stuck ..
  | instruction =>
  | interrupt h a => cases b.idle h; exact ⟨_, .interrupt h a, _, rfl, .running (isas ..)⟩
  | lease h =>
  | lose x y => exact ⟨_, .lose x y, s, rfl, b⟩
  | mayReject _ _ ih =>
  | memory a h => exact .memory a h
  | memory h => exact ⟨_, .memory h, x, rfl, b⟩
  | next k ih =>
  | platform h => exact .platform h
  | prefetch h x => exact ⟨_, .prefetch h x, s, rfl, b⟩
  | raise h =>
  | readAhead allowed h a =>
  | receive => exact ⟨_, .receive, s, rfl, b⟩
  | receive _ _ h x => exact .receive _ _ h x
  | refl (s) : Below s s
  | refl => exact a
  | refl => exact ⟨.same, rfl⟩
  | refl => exact ⟨rfl, rfl⟩
  | refl => exact ⟨u, rfl, .refl u⟩
  | reserved _ _ ih =>
  | resume h =>
  | ret => exact .done _
  | ret | invalid | tooLong => exact within_below (sub _ _) _
  | running b =>
  | running b => cases b <;> first | rfl | cases a
  | running busy => exact funext fun _ => propext ⟨(nomatch busy ▸ ·.1), (nomatch ·.1)⟩
  | running busy => exact ⟨funext fun m => by simp [Processor.ignores, busy, Status.accepts], rfl⟩
  | running busy => simp [Processor.wakeDue, Status.isWaiting, busy]
  | running h => exact ⟨_, rfl, h⟩
  | running {x} {t u : Prog Regs} (rest : t.Below u) : Below (.running x t) (.running x u)
  | same => exact ⟨rfl, rfl, rfl⟩
  | same => exact ⟨rfl, rfl⟩
  | same => rfl
  | setDirty h a g =>
  | skipped a => exact .skipped a
  | start h =>
  | stop h =>
  | stuck (gap u) : Below (.exit (.stuck gap)) u
  | stuck => exact .stuck ..
  | stuck => exact fun _ _ => .stuck ..
  | tick => exact ⟨_, .tick, x, rfl, b⟩
  | timer => exact ⟨_, .timer, pulse _ _⟩
  | translate h => exact .translate h
  | translatePhysical h => exact .translatePhysical h
  | true => h
  | true => rw [h rfl]; exact .refl _
  | unmodelled => exact .refl _
  | wake h => rw [h] at b; cases b; exact ⟨_, .wake rfl, .refl _⟩
  | walk h => exact ⟨_, .walk h, s, rfl, b⟩
  · cases a
  · exact b
  · exact h j
  · rfl
  ⟨d', ⟨st, h.2⟩, b, fun u r => f.2 u (.head ⟨st, h.2⟩ r)⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `SubsetMonotone`. A machine with more instructions takes the same steps until the smaller one is
/-- The first tree is the second with some subtrees replaced by `stuck`. -/
/-- The smaller machine, in state `d`, keeps up with the larger one in state `s`. -/
@[expose] public section
def AllBelow (x y : Table (Fin n) Processor) : Prop := ∀ i, (x.get i).Below (y.get i)
def Below (d c : Processor) : Prop := ∃ s, d = { c with status := s } ∧ s.Below c.status
def Below (t s : X86Machine n) : Prop := ∃ x, t =
def Follows (S : Lts (Label n) (X86Machine n)) (d s : X86Machine n) : Prop :=
def Isa.Below (small large : Isa) : Prop := ∀ c r entry, (small c r entry).Below (large c r entry)
def Live (c : Processor) : Prop := ∀ gap, c.outcome ≠ .stuck gap
def Sem.Below (x y : Sem α) : Prop := ∀ c r, (x c r).Below (y c r)
end Machine
end Processor
end X86
inductive Prog.Below : Prog α → Prog α → Prop
inductive Status.Below : Status → Status → Prop
module
namespace Machine
namespace Processor
namespace X86
open Decode Sem
public import X86.Proofs.Bare
public import X86.Proofs.Bytes
public import X86.Proofs.Reachable
public import X86.Theory.Theorems
stuck. -/
theorem AllBelow.set {x y : Table (Fin n) Processor} {c d : Processor} (h : AllBelow x y)
theorem Answer.status {q a e} (h : Answer p cpu ram c q a e c') (s) :
theorem Below.alike (h : d.Below c) (live : d.Live) : d.EqUpToRest c ∧ d.outcome = c.outcome := by
theorem Below.pulse (b : t.Below s) (i w) : Below (t.timerStep i w) (s.timerStep i w) := by
theorem Below.refl (c : Processor) : c.Below c := ⟨_, rfl, .refl _⟩
theorem Below.runnable (h : d.Below c) (live : d.Live) :
theorem cycleWith_below {small large : InstrSet} (run)
theorem cycleWithin_below {small large : InstrSet}
theorem Fair.follow {S T : Lts (Label n) (X86Machine n)} {q : S.Run} {r : T.Run}
theorem fetch_below {small large : List Byte → Option Instr → Bool}
theorem Follows.step {d s l t} (isas : small.Below large)
theorem Isa.Below.follow (isas : small.Below large)
theorem isaWithin_below {small large : InstrSet}
theorem Live.tree {x gap} : ¬ Live { c with status := .running x (.exit (.stuck gap)) } :=
theorem Lts.Defined.live {n} {S : Lts (Label n) (X86Machine n)} {s} (safe : S.Defined s) (i) :
theorem Machine.Below.alike {n} {s t : X86Machine n} (b : t.Below s)
theorem Processor.EqUpToRest.awaits {c d : Processor} (h : d.EqUpToRest c) : d.regs = c.regs ∧
theorem Processor.EqUpToRest.canTake {c d : Processor} (h : d.EqUpToRest c) : d.CanAccept =
theorem Processor.EqUpToRest.ignores {c d : Processor} (h : d.EqUpToRest c) :
theorem Prog.Below.bind {t u : Prog α} {f g : α → Prog β} (h : t.Below u)
theorem Prog.Below.refl (t : Prog α) : t.Below t := by
theorem Prog.Below.supervise {t u : Prog Regs} (h : t.Below u) (during) :
theorem Sem.Below.bind {x y : Sem α} {f g : α → Sem β} (h : x.Below y)
theorem Sem.Below.ite {c : Prop} [Decidable c] {x y z w : Sem α} (a : x.Below y) (b : z.Below w) :
theorem Sem.Below.refl (x : Sem α) : x.Below x := fun _ _ => .refl _
theorem Serve.cores {i e} (h : Serve cfg M s i e s') (x) :
theorem ShootdownOrdered.cores {i x y} (h : ShootdownOrdered cfg M s y i) :
theorem Status.Below.asking {s u} (h : Below s u) (a : u.asking = false) : s.asking = false := by
theorem Status.Below.idle {s u e} (h : Below s u) (a : u.accepts e = true) : s = u := by
theorem Status.Below.tree {s x u} (h : Below s (.running x u)) :
theorem Step.below {e} (isas : small.Below large) (h : Step large p cpu ram c e c')
theorem Step.below {l} (isas : small.Below large) (h : Step large cfg M s l s')
theorem subsetMonotone : Theorems.SubsetMonotone :=
theorem when_below {x y : Sem Unit} (h : x.Below y) : ∀ b, (when b x).Below (when b y)
theorem within_below {a b : Bool} (h : a = true → b = true) (m : Sem α) :
variable {n : Nat} {small large : Isa} {cfg : Config n}
variable {n : Nat} {small large : Isa} {cfg : Config n} {interrupts : ApicMessage → Bool}
variable {small large : Isa} {p : Profile} {cpu : CpuModel} {ram : PAddr → Bool}
variable {α β : Type}

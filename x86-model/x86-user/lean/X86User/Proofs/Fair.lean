












































          ((last (s.seenBy K i).kernel).notice.map (.notice i)) p := by
          (congrArg (8 * ·) (size granted).symm)).2 rfl))))
          (safe s reached).promises.replies _ _ _ _ _ _ e released due
        (go _ (kept e) (congrArg _ (s.get_set ..)))
        (go _ (kept e) (congrArg _ (s.get_set ..)))
        (Memory.drained_iff.2 empty) (Loc.oldBytes_change .. ▸ (Contents.holds_place
        (size granted ▸ rfl))))
        .later step ((?_ : LeadsFrom _ _ _ _ _ _ i _) t rfl)
        .later x (ih _ _ (y ▸ Threads.get_set_self ..))
        cases over : (last (s.seenBy K i).kernel).status
        exact meet (.answer (.receive admitted)) (.reply allowed) reached
        fun _ empty => awaits j empty e still next) e
        meet (.answer (.exec y loads (List.isEmpty_iff.2 empty))) .notice
        obtain ⟨_, _, _, admitted, allowed⟩ :=
        · exact go (.answer (.noFork inModel admitted))
        · exact meet (.answer (.fork [] inModel ⟨rfl, admitted⟩ rfl)) .notice
        · exact ⟨_, .endAll over⟩
        · exact ⟨_, .endThread over (Memory.drained_iff.2 empty)⟩
      (ih go (by simp [Memory.setBuffer, Table.get_set']))
      (Loc.oldBytes_change .. ▸ (Contents.holds_place rfl).2 rfl)))
      (s.threads.set j x).get i = .inKernel pins call :=
      (t.threads.get j).isRunning = false → Leads isa h K W start O t)
      .later x (ih _ (y ▸ kept e) _ (y ▸ Threads.get_set_self ..))
      .later x (ih _ _ _ (y ▸ Threads.get_set_self ..))
      case true => exact go (.answer (.noReply released))
      cases admitted : admit s.threads.length (s.seenBy K i).kernel
      cases due : W.willReply s.world i q
      cases h.fixedMsr x <;> simp
      cases inModel : child.inModel
      cases notice : (last (s.seenBy K i).kernel).notice <;> rw [notice] at x
      cases released : ready (s.seenBy K i).kernel
      cases released : ready (s.seenBy K i).kernel
      cases user : u.inUserMode
      cases x <;> simp only [UserMachine.get_set, Threads.get_nil, *]
      cases x with
      exact (faults held).elim fun _ x => .later x (go _ (kept e) (congrArg _ (s.get_set ..)))
      exact .covered safe e fun granted => go (.answer (.load (serves_load empty
      exact .covered safe e fun granted => go (.answer (.rmw (.rmw _ _
      exact .covered safe e fun ⟨⟨y, loads⟩, _⟩ =>
      exact .drained i fun m empty => answers safe empty e fun x y =>
      exact Leads.now (.sync (.act found alive admits []) (.act moves)) (.inl rfl) reached
      exact settles safe (j := j) (fun _ e still => .drained i
      generalize t.machine = p at x
      have ⟨_, x⟩ : ∃ p, KernelStep h K (s.seenBy K i) i pins (.exit (.thread last))
      Leads isa h K W start O { s with mem := m }) :
      machine := s.setThread i (.inKernel .empty (K.enter i r.user (.fault x))) } := by
      r.state ls.length = t ∧ (List.range ls.length).map r.label = ls ∧ r.Fair := by
      refine fun _ s e => .drained i fun m empty => ?_
      refine go (.readMsr (v := (h.fixedMsr x).map (·.value)) ?_)
      refine stays safe empty e (waits _) fun {_ t _} x step =>
      simp [Memory.setBuffer, Memory.land, Memory.overwrite, Table.get_set', *]
      t.threads = s.threads.set i (.running r' d (k a)) → Leads isa h K W start O s) :
      t.threads = s.threads.set i (.running r' d (k a)) → Leads isa h K W start O s) :
      unfold UserConfig.admitsMsr
      | _ => exact .covered safe e nofun
      | raise => exact (faults e).elim fun _ x => .later x (kernel _ _ _ (s.get_set ..))
      · cases admitted : child.join s.threads.length (s.seenBy K i).kernel
      · exact .idle (waits (by simp [Closed.blocked, e, released, due]))
      · exact .idle (waits (by simp [Closed.blocked, e, released]))
      · exact .later (.ofMachine (.user e (.commit user))) (ready _ _ (s.get_set ..))
      · exact .later (.ofMachine (.user e (.syscall user))) (kernel _ _ _ (s.get_set ..))
      · exact go (.answer (.noSpawn admitted))
      · exact go (.answer (.wake released))
      · exact go x
      · exact meet (.answer (.forkOutside inModel)) .notice
      · exact meet (.answer (.spawn ⟨rfl, admitted⟩)) .notice
      · exact meet x .notice
      · intro reached
      ∀ pins, LeadsFrom isa h K W start O i (.inKernel pins rest) := by
    ((Contents.holds_place size).2 rfl)
    ((Threads.get_set' ..).trans (if_neg other)).trans e
    (e : s.threads.get i = .inKernel pins (.ask (.drainOther j) k))
    (e : s.threads.get i = .inKernel pins call) : Leads isa h K W start O s := by
    (e : s.threads.get i = .inKernel pins rest)
    (e : s.threads.get i = .inKernel pins rest) (empty : s.mem.buffer.get (.processor i) = [])
    (e : s.threads.get i = .running r d (.ask (.platform x.req) k))
    (e : s.threads.get i = .running r d (.ask q k))
    (empty : s.mem.buffer.get (.processor i) = [])
    (empty : s.mem.buffer.get (.processor i) = [])
    (fun s l t => s.1.Step isa h K W l t.1) (fun s l t => O s.1 l t.1) ⟨s, reached⟩
    (go : Stays isa h K W start O i pins (.ask (.drainOther j) k)) :
    (go : x.Modelled K (s.seenBy K i).kernel i → Leads isa h K W start O s) :
    (go : ∀ m : Memory Nat, m.buffer.get (.processor a) = [] →
    (next : Stays isa h K W start O i pins rest) : Leads isa h K W start O s := by
    (next : ∀ {a r' t}, s.Step isa h K W ⟨.progress i, none⟩ t →
    (next : ∀ {a r' t}, s.Step isa h K W ⟨.progress i, none⟩ t →
    (r.cons step).Fair where
    (ready : ∀ u, LeadsFrom isa h K W start O i (.ready u)) : Leads isa h K W start O s := by
    (runs_running safe _ _ _ (s.get_set ..))
    (safe : Defined isa h K W start) (reached : Reachable isa h K W start s) :
    (size : w = 8 * loc.length) :
    (still : (s.threads.get j).isRunning = false)
    (visits : Visits isa h K W goal s) :
    (W : World I ω) (start : Closed I κ ω)
    (waits : s.blocked K W i = true → O s ⟨.background, none⟩ s)
    (x : KernelStep h K (s.seenBy K i) i pins rest none p) : Leads isa h K W start O s :=
    all_goals
    Buffer.size_loc (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 granted).1).1
    cases f <;> exact go (.fence (by constructor <;> simp [Memory.fenced, UserMachine.seenBy, *]))
    cases q with
    cases q with
    cases user : r.inUserMode
    cases user : u.inUserMode
    cases x with
    cases x with
    cases x with
    exact .drained j fun m empty => answers safe empty held fun x y =>
    exact .later (.ofMachine (.memory (.propagate [] x q e rfl)))
    exact congrArg _ labels
    exact fun _ s e => .drained i fun m empty => answers safe empty e fun x y =>
    exact go (.update (.rmw _ _ (by cases who <;> simp [Memory.canRmw, UserMachine.seenBy, drained])
    exact ih ⟨r.cons step, Run.fair_cons step fair, k + 1, there⟩
    exists_run _ (fun k t => obliges safe (k := k) t.2) ⟨s, reached⟩
    fun _ e => .idle (waits _ (by simp [Closed.blocked, e]))
    have other : i ≠ j := fun same => nomatch (same ▸ empty).symm.trans held
    have ⟨r, fair, k, there⟩ := visits
    have ⟨r, last, labels, fair⟩ := ih (reached.step step)
    have ⟨u, later, turn⟩ := fair.delivers i t
    have ⟨u, later, turn⟩ := fair.drains a t
    have ⟨u, later, turn⟩ := fair.moves k t
    have ⟨u, later, turn⟩ := fair.runs i t
    induction rest
    intro _ s e
    Leads isa h K W start O s :=
    Leads isa h K W start O s :=
    Leads isa h K W start O s := by
    Leads isa h K W start O s := by
    Leads isa h K W start O s := by
    Leads isa h K W start O s := fun reached =>
    next (.ofMachine (.user e (.answer x))) rfl
    next (t := ⟨p, w, _⟩) x (.sync (.kernel e x (unfenced empty)) heard)
    obtain ⟨_ | _, _, moves, admits⟩ := (safe s reached).promises.acts _ alive owes
    refine .later (.ofMachine (.memory (.propagate [] x q held rfl))) (ih ?_ e still ?_) <;>
    refine go.silent e empty (.answer (.drainOther ?_))
    refine ⟨r.cons step, last, ?_, Run.fair_cons step fair⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    s.Serves h i (.load (loc.place ((s.mem.view (.processor i)).read w loc))) s.mem :=
    s.Step isa h K W ⟨.progress i, none⟩ t → Leads isa h K W start O s
    simp [UserMachine.drained, Memory.drained, UserMachine.seenBy, *]
    try exact go s e (congrArg _ held)
    Visits isa h K W goal start := by
    {i : Nat}
    | 0 => by simpa [r.first] using step
    | 0 => l
    | 0 => s
    | _ => exact .covered safe e nofun
    | _ => exact .covered safe held nofun
    | _ => exact fun _ _ e => .covered safe e nofun
    | ask _ _ ih =>
    | block ready =>
    | choose => exact .covered safe e fun ⟨⟨_, allowed⟩, _⟩ => go (.answer (.choose allowed))
    | clock => exact samples safe .tsc e next
    | drain => exact go (.answer (.drain (Memory.drained_iff.2 empty)))
    | drainOther j =>
    | exec =>
    | exit x =>
    | fail | unmodelled => exact .covered safe e nofun
    | flushCode => exact go (.answer (.flushCode (Memory.drained_iff.2 empty)))
    | fork child =>
    | getModify => exact go (.answer .getModify)
    | load =>
    | notify => exact meet (.answer .notify) .notice
    | peek => exact go (.answer .peek)
    | pin => exact go (.answer .pin)
    | pinLoose => exact go (.answer (.pinLoose []))
    | pinRead => exact go (.answer .pinRead)
    | raise =>
    | raise => exact fun _ s e => .now (.ofMachine (.user e .fault)) (.inl rfl)
    | random => exact samples safe .random e next
    | readMsr x =>
    | receive q _ ready =>
    | ret u =>
    | rmw =>
    | scanNonzero => exact go (.answer .scanNonzero)
    | send => exact meet (.answer .send) .request
    | spawn _ admit =>
    | store => exact go (.answer (.store (.store ..)))
    | thread last =>
    | u + 1 => r.label u
    | u + 1 => r.state u
    | u + 1 => r.step u
    | unpin => exact go (.answer .unpin)
    · exact .later (.ofMachine (.user held (.commit user)))
    · exact .later (.ofMachine (.user held (.syscall user)))
    · exact .now (.ofMachine (.user e (.commit user))) (.inl rfl)
    · exact .now (.ofMachine (.user e (.syscall user))) (.inl rfl)
    · exact Leads.now (.ofWorld alive (.internal moves)) (.inl rfl) reached
    · have ⟨_, found⟩ := UserMachine.next_of_accepts admits
    ∀ r, LeadsFrom isa h K W start (Runs K W i) i (.running r false rest) := by
    ∃ l, s.Step isa h K W l { s with
    ∃ r : Run isa h K W s,
    ⟨fun i t => ?_, fun a t => ?_, fun k t => ?_, fun i t => ?_⟩, 0, congrArg (·.1) first⟩
    ⟨u + 1, .step later, turn⟩
    ⟨u + 1, .step later, turn⟩
    ⟨u + 1, .step later, turn⟩
    ⟨u + 1, .step later, turn⟩
  .drained a fun _ empty => .idle (by simp [Drains, Memory.ordered, empty])
  .later (.ofMachine (.user e (.start (r := ⟨u, _, .initial⟩) 0 (h.threadMode 0 _) rfl)))
  .load _ (by simp [Memory.canLoad, Memory.fenced, Memory.pending, forwardsWhole, empty])
  .now (.ofMachine .stutter) o
  cases alive : s.status
  cases d <;> exact ⟨_, .ofMachine (.user e (by constructor))⟩
  cases due : K.signalPending (s.seenBy K i).kernel i
  cases owes : W.willMove s.world task
  cases q with
  cases rest with
  Closed I κ ω → Closed.Label → Closed I κ ω → Prop
  delivers i t :=
  drains a t :=
  first := rfl
  fun _ _ _ _ _ _ _ _ _ safe reached => (visits_self safe reached).from_start reached
  fun reached => .now (t := ⟨t, .step reached step⟩) step o
  fun reached => go (e ▸ (safe s reached).machine.threads i) reached
  fun reached => Reach.later step (go (.step reached step))
  fun s _ t => t.mem.ordered a = (s.mem.ordered a).drop 1
  generalize e : s.mem.buffer.get (.processor a) = q
  generalize held : s.mem.buffer.get (.processor j) = q
  go (t := { s with machine := p }) x (.ofMachine (.kernel e x (unfenced empty)))
  have absent : LeadsFrom isa h K W start O i .absent :=
  have drained := Memory.drained_iff.2 empty
  have go {a r' m} (x : UserAnswer h K (s.seenBy K i) i r q a r' m) :=
  have go {p} := next.silent (p := p) e empty
  have index : ∀ j d, d < 4 → (4 * j + d) / 4 = j ∧ (4 * j + d) % 4 = d := by omega
  have kept {s : Closed I κ ω} {x} (e : s.threads.get i = .inKernel pins call) :
  have kernel (rest : KernelProg I κ UserRegs) :
  have meet {y p w} (x : KernelStep h K (s.seenBy K i) i pins rest (some y) p) heard :=
  have other : i ≠ j := fun same => nomatch (same ▸ e).symm.trans held
  have size {x : Buffer} {space b} (granted : (x.accessible space && true && b) = true) :=
  have ⟨_, _, replies⟩ := (safe s reached).promises.samples _ _ _ _ _ e
  induction q generalizing s with
  induction q generalizing s with
  induction reached with
  induction rest generalizing s r with
  induction rest with
  induction steps with
  intro s e
  l.1 = .signal i ∨ K.signalPending (s.seenBy K i).kernel i = false ∨ s.blocked K W i = true
  l.2 = some task ∨ W.willMove s.world task = false ∨ s.status.isSome = true
  label
  match k % 4 with
  moves k t :=
  next (.sync (.user e (.sample _)) (.sample replies)) rfl reached
  obtain ⟨state, move, first, step, meets⟩ :=
  rcases e : s.threads.get i with _ | _ | ⟨r, _, rest⟩ | _
  rcases held : s.threads.get j with _ | _ | ⟨r, _, rest⟩ | _ <;>
  rcases k % 4 with _ | _ | _ | _
  refine ⟨⟨⟨(state · |>.1), move, step⟩, congrArg (·.1) first⟩,
  runs i t :=
  simp [Memory.fenced, empty]
  state
  step
  unfold Obligation
  | .anyErrno => ⟨1, rfl⟩
  | .bits w => ⟨Bits.ofNat w 0, rfl⟩
  | .bytes size => ⟨List.replicate size 0#8, by simp [KernelChoice.allows]⟩
  | .chance _ => ⟨false, rfl⟩
  | .errno usual _ => ⟨usual, by simp [KernelChoice.allows]⟩
  | .faultCode _ => ⟨0#64, rfl⟩
  | .growth _ => ⟨[], rfl⟩
  | .retries => ⟨0, rfl⟩
  | .uid => ⟨0#32, rfl⟩
  | .upTo _ | .cpu _ | .index _ => ⟨0, by simp [KernelChoice.allows]⟩
  | .verdict .. => ⟨.allow 0, rfl⟩
  | 0 => Runs K W (k / 4) s l t
  | 1 => Drains (.processor (k / 4)) s l t
  | 2 => Alerts K W (k / 4) s l t
  | _ => Pays W (k / 4) s l t
  | any => exact go (.any (Nat.zero_le _))
  | ask _ _ ih =>
  | ask _ _ ih =>
  | ask q k =>
  | changeTlb => exact go .changeTlb
  | choice => exact go (.choice (Policy.admits_pick _ false))
  | cons step _ ih =>
  | cons x q ih =>
  | cons x q ih =>
  | exit x =>
  | exit x =>
  | exit x =>
  | fence f =>
  | fetch a => exact go (.fetch (.fetch a))
  | load => exact go (.exact (serves_load empty rfl))
  | nil =>
  | nil => exact go _ e
  | nil => exact have ⟨r, fair, _⟩ := visits_self safe reached; ⟨r, r.first, rfl, fair⟩
  | persist => exact go .persist
  | platform q =>
  | readApic | writeApic | translatePhysical | virt => exact .covered safe e nofun
  | ret => exact go .resume
  | ret r =>
  | ret u =>
  | rmw who =>
  | start => exact visits
  | step _ step ih =>
  | store => exact go (.store (.store ..))
  | translate => exact go .translate
  · exact .idle (.inr (.inl due))
  · exact .idle (.inr (.inl owes))
  · exact .idle (.inr (.inr (congrArg Option.isSome alive)))
  · exact .now (.ofMachine (.user e (.signal due))) (.inl rfl)
  · exact absent _ e
  · exact drains
  · exact kernel _ _ _ e
  · exact pays safe
  · exact ready _ _ e
  · exact rests safe (fun _ => .inr ∘ .inr) fun _ => alerts_ready
  · exact rests safe (fun _ => .inr) fun _ => runs_ready safe
  · induction rest generalizing s r with
  · intro reached
  · simpa [Obligation, Alerts, index] using meets (4 * i + 2) t
  · simpa [Obligation, Drains, index] using meets (4 * a + 1) t
  · simpa [Obligation, Pays, index] using meets (4 * k + 3) t
  · simpa [Obligation, Runs, index] using meets (4 * i + 0) t
  ∀ reached, Reach (σ := Subtype (Reachable isa h K W start))
  ∀ {s t : Closed I κ ω} {e}, KernelStep h K (s.seenBy K i) i pins rest e t.machine →
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The fair run goes to the given state. It then serves threads, queues and the world in turn. -/
/-- If `s` is reached, steps lead from it to a step that meets `O`. -/
/-- The thread gets blocked or ready. -/
/-- Thread `j` ends its instruction while thread `i` waits in the kernel. -/
@[expose] public section
abbrev Duty (I : Interface) (κ ω : Type) :=
def Alerts (i : Nat) : Duty I κ ω := fun s l _ =>
def Drains (a : Agent Nat) : Duty I κ ω :=
def Leads (O : Duty I κ ω) (s : Closed I κ ω) : Prop :=
def LeadsFrom (x : Thread I κ) : Prop := ∀ s, s.threads.get i = x → Leads isa h K W start O s
def Obligation (k : Nat) : Duty I κ ω := fun s l t =>
def Pays (task : Nat) : Duty I κ ω := fun s l _ =>
def Run.cons (step : Closed.Step isa h K W s l t) (r : Run isa h K W t) : Run isa h K W s where
def Runs (i : Nat) : Duty I κ ω := fun s l _ => l.1 = .commit i ∨ s.blocked K W i = true
def Stays (pins : Pins) (rest : KernelProg I κ UserRegs) : Prop :=
def Visits (goal s : Closed I κ ω) : Prop := ∃ r : Run isa h K W s, r.Fair ∧ ∃ k, r.state k = goal
end X86.User
include safe
module
namespace X86.User
omit safe
open Schedule
public import X86.Proofs.Schedule
public import X86User.Proofs.Interp
public import X86User.Proofs.Lent
public import X86User.Theorems
theorem alerts_ready {u} : LeadsFrom isa h K W start (Alerts K W i) i (.ready u) := by
theorem answers {r d q k} (empty : s.mem.buffer.get (.processor i) = [])
theorem awaits {pins} {k : Unit → KernelProg I κ UserRegs} (j : Nat)
theorem drains {a} : Leads isa h K W start (Drains (.processor a)) s :=
theorem fair_extends {ls} (steps : Lts.Steps (Closed.Step isa h K W) s ls t)
theorem fairRunExists : Theorems.FairRunExists :=
theorem faults {r d x} (e : s.threads.get i = .running r d (.exit (.raise x))) :
theorem Leads.covered {x} (safe : Defined isa h K W start) (e : s.threads.get i = x)
theorem Leads.drained (a : Nat)
theorem Leads.idle (o : O s ⟨.background, none⟩ s) : Leads isa h K W start O s :=
theorem Leads.later (step : Closed.Step isa h K W s l t) (go : Leads isa h K W start O t) :
theorem Leads.now (step : Closed.Step isa h K W s l t) (o : O s l t) : Leads isa h K W start O s :=
theorem Linux.answerExists : Theorems.AnswerExists
theorem obliges {k} : Leads isa h K W start (Obligation K W k) s := by
theorem pays {task} : Leads isa h K W start (Pays W task) s := by
theorem rests (waits : ∀ s, s.blocked K W i = true → O s ⟨.background, none⟩ s)
theorem Run.fair_cons (step : Closed.Step isa h K W s l t) {r : Run isa h K W t} (fair : r.Fair) :
theorem runs_ready {u} : LeadsFrom isa h K W start (Runs K W i) i (.ready u) := fun s e =>
theorem runs_running (rest : Prog Regs) :
theorem samples {r d} (x : SampleSource) {k}
theorem serves_load {s : UserMachine I κ} {loc : Loc} {w}
theorem settles {j pins call} (go : ∀ t, t.threads.get i = .inKernel pins call →
theorem stays {pins rest} (empty : s.mem.buffer.get (.processor i) = [])
theorem Stays.silent {pins rest p} (go : Stays isa h K W start O i pins rest)
theorem unfenced {m : Memory Nat} {a} (empty : m.buffer.get a = []) : m.fenced a = false := by
theorem Visits.from_start {goal} (reached : Reachable isa h K W start s)
theorem visits_self (reached : Reachable isa h K W start s) : Visits isa h K W s s := by
variable (isa h K W start O i) in
variable (isa h K W start O i) in
variable (safe : Defined isa h K W start)
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
variable {isa h K W start} {O : Duty I κ ω} {s t : Closed I κ ω} {l : Closed.Label}

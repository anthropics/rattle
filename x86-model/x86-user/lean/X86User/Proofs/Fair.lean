-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Schedule
public import X86User.Proofs.Lent
public import X86User.Proofs.Interp
public import X86User.Theorems

/-! The fair run goes to the given state. It then serves threads, queues and the world in turn. -/

@[expose] public section
namespace X86.User
open Schedule
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (start : Closed I κ ω)

abbrev Duty (I : Interface) (κ ω : Type) :=
  Closed I κ ω → Closed.Label → Closed I κ ω → Prop

def Runs (i : Nat) : Duty I κ ω := fun s l _ => l.1 = .commit i ∨ s.blocked K W i = true

def Drains (a : Agent Nat) : Duty I κ ω :=
  fun s _ t => t.mem.ordered a = (s.mem.ordered a).drop 1

def Alerts (i : Nat) : Duty I κ ω := fun s l _ =>
  l.1 = .signal i ∨ K.signalPending (s.seenBy K i).kernel i = false ∨ s.blocked K W i = true

def Pays (task : Nat) : Duty I κ ω := fun s l _ =>
  l.2 = some task ∨ W.willMove s.world task = false ∨ s.status.isSome = true

def Obligation (k : Nat) : Duty I κ ω := fun s l t =>
  match k % 4 with
  | 0 => Runs K W (k / 4) s l t
  | 1 => Drains (.processor (k / 4)) s l t
  | 2 => Alerts K W (k / 4) s l t
  | _ => Pays W (k / 4) s l t

/-- If `s` is reached, steps lead from it to a step that meets `O`. -/
def Leads (O : Duty I κ ω) (s : Closed I κ ω) : Prop :=
  ∀ reached, Reach (σ := Subtype (Reachable isa h K W start))
    (fun s l t => s.1.Step isa h K W l t.1) (fun s l t => O s.1 l t.1) ⟨s, reached⟩

def Visits (goal s : Closed I κ ω) : Prop := ∃ r : Run isa h K W s, r.Fair ∧ ∃ k, r.state k = goal

variable {isa h K W start} {O : Duty I κ ω} {s t : Closed I κ ω} {l : Closed.Label}
    {i : Nat}

theorem Leads.now (step : Closed.Step isa h K W s l t) (o : O s l t) : Leads isa h K W start O s :=
  fun reached => .now (t := ⟨t, .step reached step⟩) step o

theorem Leads.idle (o : O s ⟨.background, none⟩ s) : Leads isa h K W start O s :=
  .now (.ofMachine .stutter) o

theorem Leads.later (step : Closed.Step isa h K W s l t) (go : Leads isa h K W start O t) :
    Leads isa h K W start O s :=
  fun reached => Reach.later step (go (.step reached step))

theorem Leads.covered {x} (safe : Defined isa h K W start) (e : s.threads.get i = x)
    (go : x.Modelled K (s.seenBy K i).kernel i → Leads isa h K W start O s) :
    Leads isa h K W start O s :=
  fun reached => go (e ▸ (safe s reached).machine.threads i) reached

theorem Leads.drained (a : Nat)
    (go : ∀ m : Memory Nat, m.buffer.get (.processor a) = [] →
      Leads isa h K W start O { s with mem := m }) :
    Leads isa h K W start O s := by
  generalize e : s.mem.buffer.get (.processor a) = q
  induction q generalizing s with
  | nil => exact go _ e
  | cons x q ih =>
    exact .later (.ofMachine (.memory (.propagate [] x q e rfl)))
      (ih go (by simp [Memory.setBuffer, Table.get_set']))

theorem drains {a} : Leads isa h K W start (Drains (.processor a)) s :=
  .drained a fun _ empty => .idle (by simp [Drains, Memory.ordered, empty])

theorem serves_load {s : UserMachine I κ} {loc : Loc} {w}
    (empty : s.mem.buffer.get (.processor i) = [])
    (size : w = 8 * loc.length) :
    s.Serves h i (.load (loc.place ((s.mem.view (.processor i)).read w loc))) s.mem :=
  .load _ (by simp [Memory.canLoad, Memory.fenced, Memory.pending, forwardsWhole, empty])
    ((Contents.holds_place size).2 rfl)

theorem unfenced {m : Memory Nat} {a} (empty : m.buffer.get a = []) : m.fenced a = false := by
  simp [Memory.fenced, empty]

theorem faults {r d x} (e : s.threads.get i = .running r d (.exit (.raise x))) :
    ∃ l, s.Step isa h K W l { s with
      machine := s.setThread i (.inKernel .empty (K.enter i r.user (.fault x))) } := by
  cases d <;> exact ⟨_, .ofMachine (.user e (by constructor))⟩

variable (isa h K W start O i) in
def LeadsFrom (x : Thread I κ) : Prop := ∀ s, s.threads.get i = x → Leads isa h K W start O s

theorem alerts_ready {u} : LeadsFrom isa h K W start (Alerts K W i) i (.ready u) := by
  intro s e
  cases due : K.signalPending (s.seenBy K i).kernel i
  · exact .idle (.inr (.inl due))
  · exact .now (.ofMachine (.user e (.signal due))) (.inl rfl)

theorem Linux.answerExists : Theorems.AnswerExists
  | .chance _ => ⟨false, rfl⟩
  | .errno usual _ => ⟨usual, by simp [KernelChoice.allows]⟩
  | .anyErrno => ⟨1, rfl⟩
  | .verdict .. => ⟨.allow 0, rfl⟩
  | .upTo _ | .cpu _ | .index _ => ⟨0, by simp [KernelChoice.allows]⟩
  | .uid => ⟨0#32, rfl⟩
  | .retries => ⟨0, rfl⟩
  | .growth _ => ⟨[], rfl⟩
  | .faultCode _ => ⟨0#64, rfl⟩
  | .bits w => ⟨Bits.ofNat w 0, rfl⟩
  | .bytes size => ⟨List.replicate size 0#8, by simp [KernelChoice.allows]⟩

variable (isa h K W start O i) in
def Stays (pins : Pins) (rest : KernelProg I κ UserRegs) : Prop :=
  ∀ {s t : Closed I κ ω} {e}, KernelStep h K (s.seenBy K i) i pins rest e t.machine →
    s.Step isa h K W ⟨.progress i, none⟩ t → Leads isa h K W start O s

theorem Stays.silent {pins rest p} (go : Stays isa h K W start O i pins rest)
    (e : s.threads.get i = .inKernel pins rest) (empty : s.mem.buffer.get (.processor i) = [])
    (x : KernelStep h K (s.seenBy K i) i pins rest none p) : Leads isa h K W start O s :=
  go (t := { s with machine := p }) x (.ofMachine (.kernel e x (unfenced empty)))

theorem awaits {pins} {k : Unit → KernelProg I κ UserRegs} (j : Nat)
    (empty : s.mem.buffer.get (.processor i) = [])
    (e : s.threads.get i = .inKernel pins (.ask (.drainOther j) k))
    (still : (s.threads.get j).isRunning = false)
    (go : Stays isa h K W start O i pins (.ask (.drainOther j) k)) :
    Leads isa h K W start O s := by
  generalize held : s.mem.buffer.get (.processor j) = q
  induction q generalizing s with
  | nil =>
    refine go.silent e empty (.answer (.drainOther ?_))
    simp [UserMachine.drained, Memory.drained, UserMachine.seenBy, *]
  | cons x q ih =>
    have other : i ≠ j := fun same => nomatch (same ▸ empty).symm.trans held
    refine .later (.ofMachine (.memory (.propagate [] x q held rfl))) (ih ?_ e still ?_) <;>
      simp [Memory.setBuffer, Memory.land, Memory.overwrite, Table.get_set', *]

variable (safe : Defined isa h K W start)
include safe

theorem samples {r d} (x : SampleSource) {k}
    (e : s.threads.get i = .running r d (.ask (.platform x.req) k))
    (next : ∀ {a r' t}, s.Step isa h K W ⟨.progress i, none⟩ t →
      t.threads = s.threads.set i (.running r' d (k a)) → Leads isa h K W start O s) :
    Leads isa h K W start O s := fun reached =>
  have ⟨_, _, replies⟩ := (safe s reached).promises.samples _ _ _ _ _ e
  next (.sync (.user e (.sample _)) (.sample replies)) rfl reached

theorem answers {r d q k} (empty : s.mem.buffer.get (.processor i) = [])
    (e : s.threads.get i = .running r d (.ask q k))
    (next : ∀ {a r' t}, s.Step isa h K W ⟨.progress i, none⟩ t →
      t.threads = s.threads.set i (.running r' d (k a)) → Leads isa h K W start O s) :
    Leads isa h K W start O s := by
  have go {a r' m} (x : UserAnswer h K (s.seenBy K i) i r q a r' m) :=
    next (.ofMachine (.user e (.answer x))) rfl
  have drained := Memory.drained_iff.2 empty
  cases q with
  | any => exact go (.any (Nat.zero_le _))
  | choice => exact go (.choice (Policy.admits_pick _ false))
  | translate => exact go .translate
  | fetch a => exact go (.fetch (.fetch a))
  | load => exact go (.exact (serves_load empty rfl))
  | store => exact go (.store (.store ..))
  | rmw who =>
    exact go (.update (.rmw _ _ (by cases who <;> simp [Memory.canRmw, UserMachine.seenBy, drained])
      (Loc.oldBytes_change .. ▸ (Contents.holds_place rfl).2 rfl)))
  | fence f =>
    cases f <;> exact go (.fence (by constructor <;> simp [Memory.fenced, UserMachine.seenBy, *]))
  | persist => exact go .persist
  | changeTlb => exact go .changeTlb
  | readApic | writeApic | translatePhysical | virt => exact .covered safe e nofun
  | platform q =>
    cases q with
    | readMsr x =>
      refine go (.readMsr (v := (h.fixedMsr x).map (·.value)) ?_)
      unfold UserConfig.admitsMsr
      cases h.fixedMsr x <;> simp
    | random => exact samples safe .random e next
    | clock => exact samples safe .tsc e next
    | _ => exact .covered safe e nofun

/-- Thread `j` ends its instruction while thread `i` waits in the kernel. -/
theorem settles {j pins call} (go : ∀ t, t.threads.get i = .inKernel pins call →
      (t.threads.get j).isRunning = false → Leads isa h K W start O t)
    (e : s.threads.get i = .inKernel pins call) : Leads isa h K W start O s := by
  rcases held : s.threads.get j with _ | _ | ⟨r, _, rest⟩ | _ <;>
    try exact go s e (congrArg _ held)
  have other : i ≠ j := fun same => nomatch (same ▸ e).symm.trans held
  have kept {s : Closed I κ ω} {x} (e : s.threads.get i = .inKernel pins call) :
      (s.threads.set j x).get i = .inKernel pins call :=
    ((Threads.get_set' ..).trans (if_neg other)).trans e
  induction rest generalizing s r with
  | ret u =>
    cases user : u.inUserMode
    · exact .later (.ofMachine (.user held (.syscall user)))
        (go _ (kept e) (congrArg _ (s.get_set ..)))
    · exact .later (.ofMachine (.user held (.commit user)))
        (go _ (kept e) (congrArg _ (s.get_set ..)))
  | exit x =>
    cases x with
    | raise =>
      exact (faults held).elim fun _ x => .later x (go _ (kept e) (congrArg _ (s.get_set ..)))
    | _ => exact .covered safe held nofun
  | ask _ _ ih =>
    exact .drained j fun m empty => answers safe empty held fun x y =>
      .later x (ih _ (y ▸ kept e) _ (y ▸ Threads.get_set_self ..))


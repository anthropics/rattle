-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Program
public import X86Demo.ProofInfra.Proofs.Current
public import X86Demo.ProofInfra.Proofs.Holds

/-! Rules for stays in Linux: going back to the program, `exit_group` and `write`. -/

@[expose] public section
namespace X86.User
open Linux
variable {κ ω : Type} {f : Footprint} {W : World interface ω} {goal : TraceSpec interface} {i : Nat}

theorem World.Passive.of_still (still : ∀ w task a w', ¬ W.Moves w task a w')
    (free : ∀ w task, W.willMove w task = false) : W.Passive :=
  ⟨fun _ _ _ _ => still _ _ _ _, fun _ _ owes => nomatch owes.symm.trans (free _ _)⟩

theorem KernelProg.bind_assoc {α β γ : Type} (g : α → KernelProg interface κ β)
    (k : β → KernelProg interface κ γ) : (m : KernelProg interface κ α) →
    (m.bind g).bind k = m.bind fun a => (g a).bind k
  | .ret _ | .exit _ => rfl
  | .ask q rest => congrArg (KernelProg.ask q) (funext fun a => bind_assoc g k (rest a))

theorem KernelWp.mono {K : Kernel interface κ} {pins v} :
    {q : KernelReq interface κ} → {P Q : q.Ans → View interface κ → Prop} →
      KernelWp f K W goal i pins v q P →
    (∀ a y, P a y → Q a y) → KernelWp f K W goal i pins v q Q
  | .peek _, _, _, w, _ | .rmw .., _, _, w, _ | .spawn .., _, _, w, _ | .exec .., _, _, w, _ => w
  | .unpin _, _, _, w, k | .drain, _, _, w, k | .drainOther _, _, _, w, k
  | .flushCode _, _, _, w, k => k _ _ w
  | .getModify _, _, _, w, k | .pin _, _, _, w, k | .block _, _, _, w, k | .fork _, _, _, w, k
  | .notify _, _, _, w, k | .send .., _, _, w, k => ⟨w.1, k _ _ w.2⟩
  | .choose _, _, _, w, k => fun a allowed => k _ _ (w a allowed)
  | .scanNonzero .., _, _, w, k => fun used => ⟨(w used).1, k _ _ (w used).2⟩
  | .pinRead _, _, _, w, k | .pinLoose _, _, _, w, k =>
    ⟨w.1, fun seen same => k _ _ (w.2 seen same)⟩
  | .load .., _, _, w, k => ⟨w.1, fun seen same => ⟨(w.2 seen same).1, k _ _ (w.2 seen same).2⟩⟩
  | .store .., _, _, w, k => ⟨w.1, w.2.1, k _ _ w.2.2⟩
  | .receive .., _, _, w, k => ⟨w.1, fun x reached => ⟨(w.2 x reached).1, (w.2 x reached).2.1,
    fun a y z fits replies => ((w.2 x reached).2.2 a y z fits replies).imp_right (k _ _)⟩⟩

/-! ## A request and its reply -/

def View.asked (v : View interface κ) (i : Nat) (q : Request) : View interface κ :=
  v.note (.request i q)

def View.answered (v : View interface κ) (i : Nat) (q : Request) (a : q.Reply) : View interface κ :=
  (v.asked i q).note (.reply i q a)

variable (W goal i) in
/-- It is right to ask `q`, and `P` follows each reply that fits. -/
structure Exchange (q : Request) (Fits : q.Reply → Prop) (v : View interface κ)
    (P : q.Reply → View interface κ → Prop) : Prop where
  asked : goal.allowed (v.asked i q).trace
  due : ∀ w, W.Reachable (v.asked i q).trace w →
    W.describes w i q = true ∧ (goal.mayWait ∨ W.willReply w i q = true)
  offered : ∀ w, W.Reachable (v.asked i q).trace w → W.willReply w i q = true →
    ∃ a, Fits a ∧ ∃ w', W.Replies w i q a w'
  answered : ∀ a, Fits a → (∃ w w', W.Reachable (v.asked i q).trace w ∧ W.Replies w i q a w') →
    goal.allowed (v.answered i q a).trace ∧ P a (v.answered i q a)

theorem admitIf_some {α : Type} {fits : α → Bool} {a} {x y : κ} :
    admitIf fits a x = some y ↔ fits a = true ∧ x = y := by
  simp [admitIf]

theorem Exchange.wp {K : Kernel interface κ} {Q : UserRegs → View interface κ → Prop} {q : Request}
    {Fits : q.Reply → Prop} {fits : q.Reply → Bool}
    {k : Option q.Reply → KernelProg interface κ UserRegs}
    {pins : List Pin} {v : View interface κ} {P : q.Reply → View interface κ → Prop}
    {ready : κ → Bool} (x : Exchange W goal i q Fits v P) (waits : ready v.kernel = false)
    (granted : v.Intact K pins) (tests : ∀ a, fits a = true ↔ Fits a)
    (rest : ∀ a, Fits a → P a (v.answered i q a) →
      KernelProgWp f K W goal i Q (k (some a)) pins (v.answered i q a)) :
    KernelProgWp f K W goal i Q
      (.ask (.send q fun x => x) fun _ => .ask (.receive q (admitIf fits) ready) k) pins v := by
  refine ⟨⟨x.asked, granted, id⟩, waits, fun w after =>
    ⟨x.due w after, fun due => ?_, fun a _ _ fitting replies => ?_⟩⟩
  · have ⟨a, fitting, _, replies⟩ := x.offered w after due
    exact ⟨a, _, _, admitIf_some.2 ⟨(tests a).2 fitting, rfl⟩, replies⟩
  · obtain ⟨ok, rfl⟩ := admitIf_some.1 fitting
    have fitting := (tests a).1 ok
    exact (x.answered a fitting ⟨_, _, after, replies⟩).imp (⟨·, granted, id⟩) (rest a fitting)

namespace Linux
variable {Q : UserRegs → View interface State → Prop} {u : UserRegs} {v : View interface State}
  {pins : List Pin} {S : Scope}

/-! ## Going back -/

/-- `Q` holds whatever became of the state that `clobberOnReturn` may change. -/
def Resumed (Q : UserRegs → View interface State → Prop) (u : UserRegs)
    (v : View interface State) : Prop :=
  ∀ junk, Q (clobber u junk) v

theorem get_wp {k : State → M UserRegs} (granted : v.Intact S.linux pins)
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins v) :
    KernelProgWp f S.linux W goal i Q (get.bind k) pins v :=
  ⟨⟨granted, id⟩, rest⟩

theorem change_wp {g : State → State} {k : State → M UserRegs} {x : State} (new : g v.kernel = x)
    (keeps : v.Keeps S.linux i { v with kernel := x } pins)
    (rest : KernelProgWp f S.linux W goal i Q (k v.kernel) pins { v with kernel := x }) :
    KernelProgWp f S.linux W goal i Q ((getModifyState g).bind k) pins v :=
  ⟨new ▸ keeps, new ▸ rest⟩

theorem resume_wp (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
    (post : Resumed Q u v) : KernelProgWp f S.linux W goal i Q (exitToUser i u) pins v := by
  refine get_wp granted ?_
  simp only [KernelProg.bind, pure, plain.alive, returnLive, refreshRseq,
    plain.noSequences]
  exact fun _ _ => post ..

theorem inSet_not {set : U64} {number} (held : sigismember set number = true) :
    sigismember (~~~set) number = false := by
  simp_all [sigismember, Bits.bit]

theorem State.Plain.quiet {x : State} (plain : x.Plain i) : x.pending.filter
    (fun g => isFor (x.task i).tid g && sigismember (x.unblocked i) g.signo) = [] :=
  List.filter_eq_nil_iff.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]

theorem State.Plain.calm {x : State} (plain : x.Plain i) : x.signalPending i = false := by
  simp only [signalPending, ThreadGroup.dying, plain.alive, plain.going, plain.uncut]
  exact List.any_eq_false.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]

theorem State.Plain.stores {x : State} (plain : x.Plain i) :
    x.writesFiles = false ∧ x.alone = true := by
  have unseen := plain.unseen
  simp only [State.exitObservable, Bool.or_eq_false_iff, Bool.not_eq_false'] at unseen
  exact unseen.1

theorem State.Plain.singleThreaded {x : State} (plain : x.Plain i) : x.singleThreaded = true := by
  simp [State.singleThreaded, plain.single, (Bool.and_eq_true_iff.1 plain.stores.2).1]

theorem State.Plain.idle {x : State} (plain : x.Plain i) : x.mustDeliver i = false :=
  Bool.or_eq_false_iff.2 ⟨plain.going,
    List.any_eq_false.2 fun g held => by simp [unblocked, inSet_not (plain.held g held)]⟩

theorem finish_wp {result} (plain : v.kernel.Plain i) (granted : v.Intact S.linux pins)
    (post : Resumed Q { u with gpr := u.gpr.set .rax result } v) :
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins v := by
  refine get_wp granted ?_
  simp only [exitOrDeliver, refreshRseq, plain.noSequences, plain.uncut, plain.idle, plain.unwoken,
    plain.calm]
  exact resume_wp plain granted post

def holding (v : View interface State) (pending : List SigInfo) : View interface State :=
  { v with kernel.pending := pending }

/-- The thread has a signal of its own to take, which kills. -/
structure State.Doomed (x : State) (i : Nat) (g : SigInfo) : Prop where
  own : g.target = (x.task i).tid ∧ g.processDirected = false
  untimed : timerOf g = none
  unblocked : sigismember (x.unblocked i) g.signo = true
  kills : x.effectiveDisposition g.signo = .kill

/-- PIPE and XFSZ are fatal now or when taken, dropped or held back. -/
theorem State.Plain.post {x : State} {number more now} (plain : x.Plain i)
    (raised : number = SIGPIPE ∨ number = SIGXFSZ) :
    let g : SigInfo := ⟨(x.task i).tid, false, number, some SI_USER, more, none⟩
    let y := postSignal g now x
    (∃ pending, y = setGroupExit (.killed number) { x with pending := pending })
      ∨ (y = { x with pending := x.pending ++ [g] } ∧ x.Doomed i g)
      ∨ ∃ pending, y = { x with pending := pending } ∧ y.Plain i := by
  intro g y
  have all : flushSignals [] x = x := by simp [flushSignals, List.filter_eq_self.2]
  have queued : queueSignal g (flushSignals [] x) =
      if x.keepsSignal g then { x with pending := x.pending ++ [g] } else x := by
    have once : isQueueable g = false := by obtain rfl | rfl := raised <;> rfl
    simp [all, queueSignal, once]
  have halts : x.disposition number ≠ .stop := by
    simp only
      [disposition, show stopSignals.contains number = false by obtain rfl | rfl := raised <;> rfl]
    repeat' split
    all_goals simp_all
  have handled := plain.noHandlers number
  have named : x.tasks.find? (·.tid == g.target) = some (x.task i) := by rw [plain.own]; simp [g]
  have fatal : x.isFatal g = (x.keepsSignal g && x.disposition number == .kill
      && !sigismember (x.task i).blocked number) := by
    rw [isFatal, plain.own]; simp [KernelTask.accepts, isFor, g]
  have result : y = if x.isFatal g && (now || false) then
      setGroupExit (.killed number) (queueSignal g x) else queueSignal g (flushSignals [] x) := by
    obtain rfl | rfl := raised <;> rfl
  rw [all] at queued result
  rw [result, queued]
  cases kept : x.keepsSignal g
  · exact .inr (.inr ⟨x.pending, by simp [fatal, kept], by simpa [fatal, kept] using plain⟩)
  cases spared : x.isFatal g
  case true =>
    cases now
    case true => exact .inl ⟨_, rfl⟩
    refine .inr (.inl ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩)
    · obtain rfl | rfl := raised <;> simp_all [unblocked, sigismember, Bits.bit, g]
    · simp_all [keepsSignal, effectiveDisposition, g]
      exact kept
  have blocked : sigismember (x.task i).blocked number = true := by
    cases e : x.disposition number <;> simp_all [keepsSignal, effectiveDisposition, g]
  exact .inr (.inr ⟨_, rfl, { plain with
    held := List.forall_mem_append.2 ⟨plain.held, List.forall_mem_singleton.2 blocked⟩ }⟩)

theorem ends_again {x : State} {status} (dying : x.groupExit = some status) :
    (setGroupExit status x).groupExit = some status := by
  rw [setGroupExit, dying]
  cases status <;> rfl

theorem processEnd_wp {status final} (root : v.kernel.isRoot = true) (alone : v.kernel.alone = true)
    (ends : (setGroupExit status v.kernel).groupExit = some final)
    (post : goal.post v.trace final) :
    KernelProgWp f S.linux W goal i Q (.exit (.thread (processEnd i status))) pins v := by
  rw [KernelProgWp, processEnd, root, alone, ends]
  exact ⟨id, post⟩

theorem doomed_wp {result status pending} (plain : v.kernel.Plain i)
    (granted : v.Intact S.linux pins) (dies : goal.post v.trace status) :
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins
      { v with kernel := setGroupExit status { v.kernel with pending := pending } } := by
  generalize e : setGroupExit status { v.kernel with pending := pending } = y
  have dying : y.groupExit = some status := by rw [← e, setGroupExit, plain.alive]; rfl
  have last : (removeTask i y).tasks.isEmpty = true := by
    have own := plain.own
    unfold State.task at own
    cases found : v.kernel.tasks.find? (·.thread == i) <;> rw [found] at own
    · simp [← e, removeTask, setGroupExit, own, KernelTask.new]
    · simpa [← e, removeTask, setGroupExit, own] using List.find?_some found
  have bare : (v.kernel.writesFiles = false ∧ v.kernel.alone = true) ∧
    ((v.kernel.task i).clearChildTid =
      0#64 ∧ (v.kernel.task i).robustList = 0#64) ∧ (v.kernel.task i).exposed = false := by
    have unseen := plain.unseen
    rw [State.exitObservable, plain.own] at unseen
    simpa using unseen
  have task : y.task i = v.kernel.task i := e ▸ rfl
  have kept : View.Intact S.linux { v with kernel := y } pins := e ▸ granted
  have ends {k : State → M UserRegs} : KernelProgWp f S.linux W goal i Q
      ((unlessGroupExit i).bind k) pins { v with kernel := y } := by
    refine get_wp kept ?_
    simp only [KernelProg.bind, dying]
    refine ⟨⟨by simp [View.Intact, KernelReq.pinnedAfter],
      fun _ => switchTo_alone (e ▸ plain.stores.2)⟩, ?_⟩
    simp only [KernelProg.bind, last, releaseThreadMemory, exitRobustList, bare, task,
      ThreadGroup.dying, dying]
    refine ⟨⟨by simp [View.Intact, KernelReq.pinnedAfter], id⟩, ?_⟩
    simp only [KernelProg.bind, show (removeTask i y).writesFiles = false from e ▸ bare.1.1]
    subst e
    exact processEnd_wp plain.root bare.1.2 (ends_again dying) dies
  refine get_wp kept ?_
  simp only [exitOrDeliver, refreshRseq, task, plain.noSequences, plain.uncut,
    show y.spuriouslyWoken = [] from e ▸ plain.unwoken]
  cases y.mustDeliver i
  · cases y.signalPending i <;> exact ends
  · refine get_wp kept fun _ _ => ?_
    simp only [KernelProg.bind, State.deliveryFuel, Nat.add_right_comm _ 2, deliverLoop, void, bind,
      KernelProg.bind_assoc]
    exact ends

theorem unseenEnd_wp {status} (alive : v.kernel.groupExit = none)
    (unseen : v.kernel.exitObservable = false) (root : v.kernel.isRoot = true)
    (alone : v.kernel.alone = true) (granted : v.Intact S.linux pins)
    (post : goal.post v.trace status) :
    KernelProgWp f S.linux W goal i Q (exitGroup i status) pins v := by
  refine change_wp rfl ⟨granted, id⟩ ?_
  simp only [ThreadGroup.dying, alive, unseen]
  show KernelProgWp _ _ _ _ _ _ (.exit (.thread _)) _ _
  rw [KernelProgWp, processEnd, if_pos (by exact Bool.and_eq_true_iff.2 ⟨root, alone⟩)]
  exact ⟨id, post⟩

theorem taken_wp {result g} (plain : v.kernel.Plain i) (doomed : v.kernel.Doomed i g)
    (granted : v.Intact S.linux pins) (dies : goal.post v.trace (.killed g.signo)) :
    KernelProgWp f S.linux W goal i Q (syscallReturn i u result) pins
      (holding v (v.kernel.pending ++ [g])) := by
  generalize e : holding v (v.kernel.pending ++ [g]) = w
  have kept : w.Intact S.linux pins := e ▸ granted
  have task : w.kernel.task i = v.kernel.task i := e ▸ rfl
  have alive : w.kernel.groupExit = none := e ▸ plain.alive
  have going : w.kernel.stopped = false := e ▸ plain.going
  have held : w.kernel.pending = v.kernel.pending ++ [g] := e ▸ rfl
  have kills : w.kernel.effectiveDisposition g.signo = .kill := e ▸ doomed.kills
  have free := doomed.unblocked
  have due : w.kernel.mustDeliver i = true := by
    simp_all [State.mustDeliver, State.unblocked, isFor, doomed.own]
  have all : w.kernel.deliverable i true = v.kernel.unblocked i := by
    simp [State.deliverable, State.unblocked, ThreadGroup.dying, alive, task]
  have next : w.kernel.nextSignal i (v.kernel.unblocked i) = some g := by
    simp only [State.nextSignal, task, held, List.filter_append, plain.quiet]
    simp [free, isFor, doomed.own]
  have handled {set} : (dequeueSignal i set w.kernel).disposition g.signo ≠ .handle :=
    e ▸ plain.noHandlers _
  have taken : dequeueForDelivery i true w.kernel =

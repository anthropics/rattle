
























































        (b.join l.next y.kernel)
        (f (Bits.ofNat 32 x.number, (s.seenBy K i).kernel)).1
        (fillFrames y.mem (b.copied y.kernel) (b.copied y.kernel) y.mem.contents)
        Memory.setBuffer, Ram.contents_write]
        refine Table.ext _ _ fun a => ?_
        rfl
        simp [UserMachine.afterFork, UserMachine.setThread, fillFrames, Memory.setPrefetched, small]
        simp only [‹ForkChild.inModel _ = true›, Bool.true_and, bne_eq_false_iff_eq] at small
        using Step.memory (s := s.machine) (.propagate _ _ _ (split_at found) ready)
      ((s.seenBy K i).loc K (.word32 a .write)).place
      (Bare.next (s := s.machine) bare other legal :)
      (next_contents legal (Bool.eq_false_iff.2 small) :)
      (none, l.set i (.running r d (k v)), { y with mem })
      (true, some (.notice i notice), l.set l.next child, { y with kernel, mem })
      all_goals rfl
      all_goals simp only [Interp.fork, Live.expand_set, l.length_expand] <;> rfl
      case copyOut => exact enqueueAll_contents
      case exec => cases small
      case fork =>
      case rmw => exact absurd rfl (other _ _ _ _)
      case store => cases ‹UserMachine.Serves ..›; rfl
      cases b <;> simp_all [Bare, UserMachine.setThread, UserMachine.seenBy, dropPrefetched]
      cases same
      cases serve_sound served
      cases work_sound worked <;> try rfl
      cases ‹KernelAnswer ..›
      exact congrArg _ (Loc.newBytes_change ..)
      gather t.mem.prefetched s.copies.size (actor a), e.or s.lastEvent, t.status⟩
      Interp.answer h K (.seenBy K { y with threads := l.expand } i) i r x q := by
      obtain ⟨_, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 worked
      obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 answered
      refine (Table.get_set' ..).trans ?_
      refine .head (l := (.background, none)) ?_ .start
      show (y.seenBy K i).pinnedForWrite = _ from pins]; rfl
      simp only [Interp.kernelStep] at worked
      simpa [Split.machine, Split.with, Split.mem, Agent.isProcessor, Memory.land, Memory.overwrite,
      some ((x, e), { t with threads := l'.expand }) := by
      some (v, e, { t with threads := l'.expand }) := by
      split <;> simp_all [Bare, UserMachine.seenBy, fillFrames]
      split at worked <;> try contradiction
      start (b.notice l.next y.kernel) (.inKernel .empty (K.enter l.next b.regs .forked))
      unfenced (e, l.set i (.inKernel (q.pinsAfter ((y.seenBy K i).reach K) pins) (k v)), t)
      { s with ram := s.ram.write e.bytes, queue := s.queue.set a (q.take k ++ q.drop (k + 1)) }
    (a : UserMachineAction c interface κ) (thread := s.threads.get) : Bool :=
    (a : UserMachineAction c interface κ) (thread := s.threads.get) : Bytes :=
    (a : UserMachineAction h.lastCore interface κ) : Bool × RunState κ :=
    (a : UserMachineAction h.lastCore interface κ) : Option (Split κ Bytes) :=
    (answerKernel h K i l (y.seenBy K i) x q).bind fun (v, e, l, t) =>
    (e : Interp.answer h K s i r x q = some y) :
    (e : Interp.next x86Isa h K s a = some (l, t))
    (e.2, .of t.threads, t)
    (enqueueAll m a pieces).contents = m.contents := by
    (found : answerKernel h K i l y x q = some (v, e, l', t)) :
    (Interp.answer h K (y.seenBy K i) i saved x q).map fun (v, r, mem) =>
    (other : b ≠ .processor (actor a)) (e : Interp.next x86Isa h K s a = some (l, t)) :
    (small : fills K s a = false) : t.mem.contents = s.mem.contents.write (updated K s a) := by
    (t.get <| .processor ·)
    all_goals exact bare
    all_goals simp only [Interp.spawn, Live.expand_set, l.length_expand, UserMachine.setThread]
    Array (List Prefetched) :=
    Bare b t.mem.prefetched := by
    case copyOut => exact bare.enqueueAll
    case flushCode =>
    case spawn | fork | exec =>
    case store | rmw => exact bare.serve other ‹_›
    cases (provided_some.1 e).2
    cases (provided_some.1 e).2
    cases (provided_some.1 e).2
    cases (provided_some.1 e).2
    cases admitted : admit l.next y.kernel <;> rw [admitted] at found <;> cases found
    cases answer_sound answered <;> first | exact bare | exact bare.serve other ‹_›
    cases q <;> try rfl
    cases serve_sound served
    cases serve_sound served
    cases work_sound worked <;> try exact bare
    cases ‹KernelAnswer ..›
    copiesOf (gather t old.size i) = t := Table.ext _ _ fun
    else enter (syscallContext saved r) .syscall
    else if !y.mem.drained (.processor i) then none
    else s
    else some (true, some (.notice i (b.notice none y.kernel)), l, y)
    else unfenced (e, l.set i .absent, { y with kernel := z.state })
    exact (answer_contents answered :)
    exact .head (next_sound offered legal) (written ▸ .start)
    exact bare
    exact bare.serve other (serve_sound served)
    exact bare.set other _
    exact congrArg _ (Loc.newBytes_change ..)
    exact ⟨_, by rw [legal, Live.expand_of]⟩
    exact ⟨_, provided_some.2 ⟨ok, rfl⟩⟩
    funext fun _ => by rw [UserMachine.nonzero, pins]; rfl
    grind
    guardThen (y.mem.drained (.processor j) && !(l.get j).isRunning) ((), none, l, y)
    have := answerKernel_eq (y := y.seenBy K _) pins rfl answered
    have := kept (.processor j)
    have copied : _ = t.mem.prefetched := copiesOf_gather fun _ bare other =>
    have written : t.mem.contents = s.ram.contents.write (updated K s.machine a) :=
    have ⟨_, legal⟩ := next_eq s.pinned_machine.symm quick
    if (q.take k).all (e.passes p) then
    if b.inModel then
    if K.signalPending (y.seenBy K i).kernel i then enter u .signal else none
    if r.inUserMode then some (none, l.set i (.ready r.user), y)
    if z.status.isSome then unfenced (e, [], { y.seenBy K i with status := z.status })
    Interp.answerKernel h K { y with threads := l.expand } i x q =
    let e := z.notice.map (.notice i)
    let r : Regs := ⟨u, system, hidden⟩
    let z := last (y.seenBy K i).kernel
    Live.get_expand, Live.expand_set, UserMachine.setThread, UserMachine.seenBy, Live.expand]
    match thread i with
    match thread i with
    match thread i with
    next => exact .refl
    next other =>
    next ready =>
    next same =>
    obtain ⟨_, -, rfl⟩ := (serveFetch_sound served).fetch_kept
    obtain ⟨_, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, legal, ⟨⟩⟩ := Option.map_eq_some_iff.1 found
    obtain ⟨_, served, -, rfl⟩ := e
    obtain ⟨_, served, ⟨⟩⟩ := e
    obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, served, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ⟨⟩⟩ := provided_some.1 e
    obtain ⟨ok, ⟨⟩⟩ := provided_some.1 found
    obtain ⟨small, found⟩ := Option.ite_none_left_eq_some.1 found
    obtain ⟨⟨_, _, _, _⟩, answered, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨⟨_, _, _⟩, answered, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨_, _, t⟩, quick, rfl⟩ := Option.map_eq_some_iff.1 found
    obtain ⟨⟨_, _⟩, worked, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨_, _⟩, worked, e⟩ := Option.bind_eq_some_iff.1 e
    Option (Option (Event interface) × Live interface κ × UserMachine interface κ) :=
    Option (q.Ans × Option (Event interface) × Live interface κ × UserMachine interface κ)
    Option.bind_eq_some_iff, bind, pure, provided_some, List.filter_nil] at found ⊢
    Option.bind_eq_some_iff, provided_some] at e
    Option.bind_eq_some_iff, provided_some] at e ⊢
    rename_i now
    rfl
    rfl
    rfl
    rw [Array.getElem?_ofFn]
    rw [now]
    simp only [attempt, ← funext s.threads.get_expand] at found
    simp only [Bare, copiesOf, gather, Table.get_ofFn, Array.getD_eq_getD_getElem?] at this ⊢
    simp only [fills, ‹s.threads.get _ = _›] at small ⊢
    simp only [Interp.answer, UserMachine.holdsUnpinned,
    simp only [Interp.next, Interp.kernelStep, l.get_expand, now, UserMachine.seenBy] at this ⊢
    simp only [Steps, Split.machine, Split.with, Split.mem, Ram.contents_write, copied]
    simp only [this, Live.expand_set]
    some (none, l.set i (.running r false (x86Isa (h.cfg.cpu j) r .instruction)), y)
    some (none, l.set i (.running r true (k (.pageFault cause))), y)
    some (some (.sample i x (x.value r v)), l.set i (.running r d (k v)), y)
    split
    split
    split at e <;> try (cases e <;> exact bare)
    split at e <;> try (cases e <;> rfl)
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at e <;> try contradiction
    split at found <;> simp only [*, reduceIte]
    start (notice l.next) (.born child hold) y.mem (admit l.next y.kernel)
    unfold Interp.execute at e
    unfold Interp.execute at e
    UserMachine.drained, scan, pins, plain, l.length_expand, l.get_expand, Option.map_eq_some_iff,
    y.2.2.contents = s.mem.contents.write (updatedBy s.mem.contents q) := by
    | .device _ => []
    | .inKernel _ (.ask (.exec ..) _) => true
    | .inKernel _ (.ask (.fork b) _) => b.inModel && b.copied (s.seenBy K i).kernel != 0
    | .inKernel _ (.ask (.rmw a f) _) =>
    | .processor i => held.getD i []
    | .running _ _ (.ask q _) => updatedBy s.mem.contents q
    | _ => []
    | _ => []
    | _ => false
    | cases found
    | cases found; rfl
    | exact bare | exact bare.set other _ | exact bare.land _ _ | exact (bare.land _ _).set other _
    | none => some (false, none, l, y)
    | obtain ⟨_, chosen, ok, ⟨⟩⟩ := found; exact ⟨_, chosen, ok, rfl⟩
    | obtain ⟨_, ok, ⟨⟩⟩ := found; exact ⟨_, ok, rfl⟩
    | obtain ⟨ok, ⟨⟩⟩ := found; exact ⟨ok, rfl⟩
    | some kernel => (Interp.serve h { y with mem } l.next (.fence .discardPrefetch)).map fun mem =>
    · cases admitted : b.join l.next y.kernel <;> rw [admitted] at found <;> cases found
    · cases found; rfl
    ∃ x, Interp.next x86Isa h K { y with threads := l.expand } a =
    ⟨updated K y a s.threads.get, threads, t.kernel, t.mem.buffer,
  (next h K (actor a) s.threads y a).map fun (e, threads, t) =>
  (other : b ≠ .processor i)
  (s.queue.get (.processor i)).isEmpty && (s.copies.getD i []).isEmpty
  (Table.get_set' ..).trans ((if_neg other).trans bare)
  .ofFn (n := if (t.get (.processor i)).isEmpty then size else max size (i + 1))
  .ofFn fun
  /-- Code fetched early, by thread. -/
  all_goals cases found
  all_goals dsimp +instances only [actor] at *
  all_goals first
  all_goals obtain ⟨_, found, ⟨⟩⟩ := found
  all_goals obtain ⟨_, served, ⟨⟩⟩ := e; cases serve_sound served <;> rfl
  all_goals repeat' split at found
  all_goals simp_all [Interp.next, Interp.execute, Interp.kernelStep, Interp.sample, guardThen,
  all_goals split at e <;> cases e; exact bare
  all_goals split at e <;> cases e; rfl
  all_goals try simp only [guardThen, Option.map] at found
  case act => obtain ⟨_, _, _, ⟨⟩⟩ := e; exact bare.land _ _
  case act => obtain ⟨_, _, _, ⟨⟩⟩ := e; rfl
  case any | choice => obtain ⟨_, rfl⟩ := e; rfl
  case contest => cases e.2; exact bare
  case contest => cases e.2; rfl
  case drainOther => obtain ⟨ok, ⟨⟩⟩ := found; exact ⟨ok, rfl⟩
  case exec =>
  case exec => cases small
  case execute =>
  case execute =>
  case fetch =>
  case forget => cases e; exact bare.set other _
  case forget | stutter => cases e; rfl
  case fork b =>
  case h_11 now =>
  case h_12 =>
  case kernel =>
  case kernel =>
  case loadUnknown =>
  case loadUnknown =>
  case platform => obtain ⟨_, _, ⟨⟩⟩ := e; rfl
  case prefetch => obtain ⟨_, _, _, ⟨⟩⟩ := e; exact bare.set other _
  case prefetch => obtain ⟨_, _, _, ⟨⟩⟩ := e; rfl
  case propagate | repeatStore => obtain ⟨_, ⟨_, _, _, rfl⟩, ⟨⟩⟩ := e; exact bare.land _ _
  case propagate | repeatStore => obtain ⟨_, ⟨_, queued, _, rfl⟩, ⟨⟩⟩ := e; rw [queued]; rfl
  case readApic | writeApic | translatePhysical | virt => cases e
  case reread => obtain ⟨_, _, ⟨⟩⟩ := e; exact bare
  case reread => obtain ⟨_, _, ⟨⟩⟩ := e; rfl
  case rmw =>
  case signal =>
  case signal =>
  case spawn admit _ _ =>
  case stutter => cases e; exact bare
  case translate | persist | changeTlb => cases e; rfl
  case' receive => split at found <;> simp only [provided_some, Option.map_eq_some_iff] at found ⊢
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, bind, pure,
  cases a <;> simp only [Interp.next, Interp.propagate, Interp.repeatStore, updated, bind, pure,
  cases q <;> simp only [answerKernel, Interp.answerKernel, UserMachine.peek, UserMachine.input,
  cases q <;> simp only [Interp.answer, bind, pure, Option.bind_eq_some_iff, provided_some] at e
  cases served <;> first
  copies : Array (List Prefetched)
  dsimp only
  have answer (i r x q) : Interp.answer h K (y.seenBy K i) i r x q =
  have scan : y.nonzero i = UserMachine.nonzero { y with threads := l.expand } i :=
  if fills K y a s.threads.get then none else
  if s.copies.isEmpty then s.copies else gather (s.mem.markMissed bytes) s.copies.size 0
  induction pieces generalizing m with
  induction pieces generalizing m with
  K.viewOf i s.kernel
  kernel : κ
  lastEvent : Option (Event interface)
  let a := Agent.processor i
  let enter u entry := some (none, l.set i (.inKernel .empty (K.enter i u entry)), y)
  let q := s.queue.get a
  let unfenced := guardThen (!y.mem.fenced (.processor i))
  let y := s.dense
  Lts.Reachable (Step x86Isa h K) s.machine t.machine
  match a with
  match a with
  match a, l.get i with
  match attempt h K s a with
  match q[k]? with
  next => exact .refl
  next => exact .refl
  next found =>
  next found =>
  queue : Table (Agent Nat) (List BufferEntry)
  ram : σ
  rw [Bare, Memory.land_prefetched, bare]; rfl
  s.threads.pinned_expand
  sample r d (x : SampleSource) (k : x.req.Ans → _) v :=
  simp only [machine, set, Live.expand_set]; rfl
  simp only [next, next.sample, answer] at found
  split
  split
  split
  split at found
  start notice child mem : Option κ → Option _
  status : Option ExitStatus
  threads : Live interface κ
  unfold missing
  unfold Split.act
  unfold Split.dequeue
  { s with threads := s.threads.set i t }
  | .act a _ _ => (K.effectOf s.kernel a).writes
  | .device d => (kept (.device d) rfl nofun).symm
  | .drainOther j =>
  | .exec .. => true
  | .exec i _ | .prefetch i _ | .forget i => i
  | .execute .., .running saved _ (.exit (.raise e)) => enter saved.user (.fault e)
  | .execute .., .running saved _ (.ret r) =>
  | .execute _ x, .running r d (.ask (.platform .clock) k) => sample r d .tsc k x.number
  | .execute _ x, .running r d (.ask (.platform .random) k) => sample r d .random k x.register
  | .execute _ x, .running saved d (.ask q k) =>
  | .execute i _ =>
  | .fork b =>
  | .inKernel _ (.ask (.receive q _ _) _) => some q
  | .kernel .., .inKernel _ (.exit (.thread last)) =>
  | .kernel .., .inKernel _ (.ret u) => unfenced (none, l.set i (.ready u), y.seenBy K i)
  | .kernel _ x@⟨_, _, _, none, []⟩, .inKernel pins (.ask q k) =>
  | .kernel i _ =>
  | .kernel i x =>
  | .pageFault _ cause, .running r _ (.ask (.translate ..) k) =>
  | .processor j => by
  | .propagate a k | .repeatStore a k => (s.mem.buffer.get (.processor a))[k]?.elim [] (·.bytes)
  | .rmw _ loc f => loc.place (f (old.read _ loc))
  | .signal _, .ready u =>
  | .spawn notice admit child hold =>
  | .start _ j system hidden, .ready u =>
  | .start i .. | .execute i _ | .pageFault i _ | .loadUnknown i .. | .signal i | .kernel i _
  | _ => 0
  | _ => []
  | _ => []
  | _ => false
  | _ => none
  | a, _ => (Interp.next x86Isa h K { y with threads := l.expand } a).map fun (e, t) =>
  | cons _ _ ih => exact ih
  | cons _ _ ih => exact ih (bare.land false _)
  | nil => exact bare
  | nil => rfl
  | none => (false, s)
  | none => s
  | q => (Interp.answerKernel h K y i x q).map fun (a, e, t) => (a, e, l, t)
  | some e =>
  | some t => (true, { t with ram := s.ram.write t.ram })
  · exact copiesOf_gather fun _ bare _ => Bare.land (m := s.mem) bare false _
  · exact Table.ext _ _ fun a => by cases a <;> simp_all [Memory.get_missing, mem, copiesOf]
  ⟨threads, s.kernel, s.mem, s.status⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Copies of code -/
/-! ## Steps of the interpreter -/
/-! A process whose memory is a `Ram`, and single steps on it. -/
/-- `Interp.answerKernel`, where `l` has the threads that `y` lacks. -/
/-- `Interp.next`, with the threads apart. The usual steps do not expand them. -/
/-- `Memory.markMissed`, quick when no thread holds copies. -/
/-- A process with `ram` in place of the contents of its memory, and its last event. -/
/-- One step of the interpreter, if the action is legal. -/
/-- Only the threads that hold pins, without their numbers. -/
/-- Only this thread may get its first copy. -/
/-- Slow after many threads have ended. -/
/-- The buffered entry at position `k` leaves, if it may. -/
/-- The bytes a step writes to memory. -/
/-- The copies in `t`, if only thread `i` and those below `size` hold any. -/
/-- The request whose reply the thread waits for. -/
/-- The result does not refer to the old contents, so that they can be overwritten. -/
/-- The state of the kernel as thread `i` sees it. -/
/-- The step fills whole frames, which the runner leaves to a new start. -/
/-- Thread `i` has no buffered store and no early copy of code. -/
@[noinline] def attempt (h : UserConfig) (K : Kernel interface κ) (s : @& RunState κ)
@[noinline] def Split.missing (s : @& RunState κ) (bytes : Bytes) : Array (List Prefetched) :=
abbrev RunState (κ : Type) := Split κ Ram
def actor : UserMachineAction c interface κ → Nat
def answerKernel (x : KernelOracle interface) : (q : KernelReq interface κ) →
def Bare (a : Agent Nat) (t : Table (Agent Nat) (List Prefetched)) : Prop := t.get a = []
def copiesOf (held : Array (List Prefetched)) : Table (Agent Nat) (List Prefetched) :=
def fills (K : Kernel interface κ) (s : UserMachine interface κ)
def gather (t : Table (Agent Nat) (List Prefetched)) (size i : Nat) :
def next (a : UserMachineAction h.lastCore interface κ) :
def Split.act (s : RunState κ) (h : UserConfig) (K : Kernel interface κ)
def Split.clean (s : RunState κ) (i : Nat) : Bool :=
def Split.dense (s : RunState κ) : UserMachine interface κ := s.with s.threads.pinning
def Split.dequeue (s : RunState κ) (p : Profile) (i : Nat) (k : Nat) : RunState κ :=
def Split.machine (s : RunState κ) : UserMachine interface κ := s.with s.threads.expand
def Split.mem (s : RunState κ) : Memory Nat := ⟨s.ram.contents, s.queue, copiesOf s.copies⟩
def Split.seen (s : RunState κ) (K : Kernel interface κ) (i : Nat) : κ :=
def Split.set (s : RunState κ) (i : Nat) (t : Thread interface κ) : RunState κ :=
def Split.with (s : RunState κ) (threads : Threads interface κ) : UserMachine interface κ :=
def Steps (s t : RunState κ) : Prop :=
def Thread.awaited : Thread interface κ → Option Request
def updated (K : Kernel interface κ) (s : UserMachine interface κ)
def updatedBy (old : Contents) : Req → Bytes
end
end
end Runner
end X86.User
export Table (get_set_self set_set set_get)
import X86.Proofs.Reachable
import X86Run.Run.Engine.Live
import X86Run.Run.Engine.Ram
import X86User.Linux.Interface
import X86User.Proofs.Interp
include bare
include other
include pins
namespace Runner
namespace X86.User
open Linux
section
section
structure Split (κ σ : Type) where
theorem answer_contents {s : UserMachine interface κ} {r x q y}
theorem answerKernel_eq {x q v e l' t} (plain : x.junk = [])
theorem Bare.enqueueAll {a pieces} : Bare b (User.enqueueAll m a pieces).prefetched := by
theorem Bare.land (noticed bytes) : Bare b (m.land noticed bytes).prefetched := by
theorem Bare.next {s t : UserMachine interface κ} {a b l} (bare : Bare b s.mem.prefetched)
theorem Bare.serve {p e} (served : m.Serve p (.processor i) e m') : Bare b m'.prefetched := by
theorem Bare.set (l) : Bare b (m.setPrefetched (.processor i) l).prefetched :=
theorem copiesOf_gather {old t} (kept : ∀ b, Bare b (copiesOf old) → b ≠ .processor i → Bare b t) :
theorem enqueueAll_contents {m : Memory Nat} {a pieces} :
theorem next_contents {s t : UserMachine interface κ} {a l}
theorem next_eq {a e l' t} (found : next h K (actor a) l y a = some (e, l', t)) :
theorem Split.get_machine : s.machine.threads.get i = s.threads.get i := s.threads.get_expand i
theorem Split.missing_eq (bytes) : copiesOf (s.missing bytes) = s.mem.markMissed bytes := by
theorem Split.pinned_machine : s.machine.pinnedForWrite = s.dense.pinnedForWrite :=
theorem Split.set_machine {x} : (s.set i x).machine = s.machine.setThread i x := by
theorem Steps.act {a} (offered : a.Valid h K s.machine) : Steps h K s (s.act h K a).2 := by
theorem Steps.dequeue {k} : Steps h K s (s.dequeue h.cfg.profile i k) := by
theorem Steps.refl : Steps h K s s := .start
theorem Steps.trans : Steps h K s t → Steps h K t u → Steps h K s u := Lts.Reachable.trans
variable (h : UserConfig) (K : Kernel interface κ)
variable (h K) (l : Live interface κ) (y : UserMachine interface κ) (i)
variable {b : Agent Nat} {m m' : Memory Nat} (bare : Bare b m.prefetched)
variable {c : Nat} {κ σ : Type}
variable {h K l y i} (pins : y.pinnedForWrite = l.expand.flatMap Thread.pinnedForWrite)
variable {h K} {s t u : RunState κ} {i : Nat}
where
where

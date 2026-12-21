





































          by simpa using List.ne_nil_of_length_pos (Nat.zero_lt_of_lt ok.2.2)⟩, memo, time, last⟩
        Bool.and_eq_true_iff.2
        memo, time, last⟩
        Ram.contents_write]
        running <|
        ⟨List.all_eq_true.2 fun y found => List.all_eq_true.1 ok.2.1 y (List.mem_filter.1 found).1,
      (.ofNat 64 <| · % (PID_MAX_LIMIT - 1) + 1)
      conv => rhs; rw [← List.map_id'' Thread.contest_nil s.threads.expand]
      exact .step .start <| .act (I := interface) (a := a) (hit := []) (List.getElem_mem _)
      hashed, Table.set_get]
      have running := Option.isNone_iff_eq_none.1 ok.1
      have step := Step.kernel (s.get_machine.trans now) (.answer (.receive admitted)) ok.2
      let t := { s with kernel }.set i (.inKernel pins (k a))
      simp only [Steps, t, copies, Split.missing_eq, Split.machine, Split.with, Split.mem,
      some ⟨t, reachable.extend (.head step (by rw [Split.set_machine]; exact .start)),
      | .inKernel .. => last
      | .inKernel _ (.exit _) => last.set i .absent
      | _ => last.set i now }
    (admit a (s.seen setup.kernel i)).attach.bind fun ⟨kernel, admitted⟩ =>
    (bare : start.mem.prefetched = .const []) (ram : Ram)
    (held : Thread interface κ → Bool := (·.awaited.isSome)) : Reached setup Start :=
    (holds : ram.contents = start.mem.contents) (memo : DecodeCache setup) (time : Nat) :
    (nextAction setup s i time seed).Valid setup.host setup.kernel s.machine := by
    (over : Overrule κ) : Reached setup Start :=
    (t.get (.processor 0))
    .pageFault i .notPresent
    .start i 0 (setup.system (setup.kernel.hasTiles (s.seen setup.kernel i) i)) .initial
    <|> (setup.objects.bind (· s.machine i)).map .other
    else none
    exact ⟨start, started, .start⟩
    have : copiesOf #[] = .const [] := Table.ext _ _ fun a => by cases a <;> rfl
    have := quickEq asked q
    if let some (.finished status) := y.notice then status else y.status
    if ok : asked = q ∧ s.mem.fenced (.processor i) = false then
    KernelProg interface κ UserRegs → KernelOracle interface
    last := match now with
    let copies := s.missing y.writes
    let id := (ids.find? (!s.full setup && !setup.inUse s.kernel ·)).getD (negErrno EAGAIN)
    let ids := (List.range' time (setup.maxThreads + 2)).map
    let loc := (Buffer.word32 a .read).loc (setup.kernel.reach (s.seen setup.kernel i))
    let t := { s with ram := s.ram.write y.writes, kernel := y.next[atOnce.toNat]'ok.2.2, copies }
    let x := s.seen setup.kernel i
    let y := last (K.viewOf i x)
    let yields := now matches .inKernel _ (.ask (.notify (.answered .sched_yield _)) _)
    match s.threads.get i with
    memo, time := time + 1
    pick y time seed c := (over y (last.get i) c).getD (setup.pick y time seed c) }
    reachable := reachable.extend (Steps.trans .dequeue (.step ruled))
    Reachable setup Start s → Steps setup.host setup.kernel s t → Reachable setup Start t
    Reached setup Start :=
    Reached setup Start where
    ready (setup.ownSignals i (s.seen setup.kernel i))
    runSlice (x.stepSlow i seed over) i (nextSeed seed) (if yields then x.time else deadline) over
    simp only [Reachable, Split.machine, Split.with, Split.mem, Live.expand_of, holds, this, ← bare,
    start.status⟩
    Steps setup.host setup.kernel s (step setup s i time seed) := by
    UserMachineAction setup.host.lastCore interface κ :=
    UserMachineAction setup.host.lastCore interface κ :=
    { emptyOracle with choice c := setup.pick x time seed c }
    { emptyOracle with number := ((s.mem.view (.processor i)).read 32 loc).toNat }
    { emptyOracle with reply := SyscallReply.answer ⟨id, [], none⟩ }
    { x with time := x.time + 1 }
    | .inKernel _ (.ask (.block ready) _) => !ready (s.seen setup.kernel i)
    | _ => false
    | none => defaultAction setup s i time seed
    | some a => a
    || x.state.lastEvent.any needsHost || isForking now || (x.state.ending setup i).isSome
    ⟨((s.mem.view (.processor i)).read (8 * loc.length) loc).toNat, false, none, none⟩
    ⟨0, false, none, (setup.host.fixedMsr index).map (·.value)⟩
    ⟨t, reachable.extend <| by
  /-- How each thread last left user mode, until it ends. -/
  /-- Steps taken, counting a fast instruction as one. -/
  @Table.set _ _ _ ⟨fun | .processor i | .device i => hash i⟩ t (.processor 0)
  all_goals first | exact ⟨setup.userMode _, rfl⟩ | trivial | exact Subtype.property _
  else
  else if !starting && setup.lingers (x.state.seen setup.kernel i) i now seed then
  else if s.threads.get i matches .running _ _ (.ask (.translate ..) _) && due () then
  else match setup.divert.bind (· s.machine i seed) with
  else ⟨s, reachable, memo, time, last⟩
  have := Steps.act (nextAction_valid setup (s := s) (i := i) (time := time) (seed := seed))
  if held (x.state.threads.get i) then release (x.stepSlow i x.time.toUInt64) i held else x
  if late || waits || (x.state.stop setup i).isSome then x
  if let some t := s.look i setup.kernel then t else
  if ok : s.status.isNone ∧ s.ram.contents.holds y.reads ∧ atOnce.toNat < y.next.length then
  if s.threads.get i matches .ready _ && due () then .signal i
  last : Table Nat (Thread interface κ)
  last := .const .absent
  let due := fun _ => setup.kernel.signalPending (setup.ownSignals i (s.seen setup.kernel i)) i
  let j := if x % 2 == 0 then i else s.threads.number (x / 8 % setup.maxThreads)
  let late := deadline ≤ x.time && !starting && preemptible setup now
  let now := s.threads.get i
  let now := x.state.threads.get i
  let ruled : Setup κ := { setup with
  let starting := x.state.lastEvent matches some (.reply _ .threadId _)
  let waits := (x.state.sent i).isSome || !x.state.runnable setup i
  let x := (splitmix64 (seed + 1) >>> 2).toNat
  let x := if setup.fast then x.stepFast i seed deadline else x
  let y := runFast setup s i memo seed (max 1 (deadline - time))
  let y := setup.kernel.effectOf s.kernel a
  let ⟨s, reachable, memo, time, last⟩ := x
  let ⟨s, reachable, memo, time, last⟩ := x
  let ⟨s, reachable, memo, time, last⟩ := x
  let ⟨s, reachable, memo, time, last⟩ := x
  match now : s.threads.get i with
  match s.act setup.host setup.kernel (nextAction setup s i time seed) with
  match s.lastEvent, (s.threads.get i).awaited with
  match s.threads.get i with
  match s.threads.get i with
  memo
  memo : DecodeCache setup
  reachable : Reachable setup Start state
  reachable := by
  repeat' split
  Runner.ending setup.kernel s.kernel i (s.threads.get i)
  s.dequeue setup.host.cfg.profile j (x / 2 % 4)
  s.status.isNone && s.threads.numbers.all fun i =>
  simp only [nextAction, defaultAction, kernelOracle]
  split
  split <;> rename_i e <;> rw [e] at this
  state : RunState κ
  state := ⟨ram, .of start.threads, start.kernel, hashed start.mem.buffer, #[], none,
  Thread.stop setup.kernel (s.seen setup.kernel i) (s.threads.get i)
  time
  time : Nat
  unfold Runner.step
  { state := step ruled (background setup s i seed) i time seed
  | (false, t) => t.dequeue setup.host.cfg.profile i 0
  | (true, t) => t
  | .absent => .stutter
  | .absent => false
  | .ask (.any bound) _ => ⟨uniform (choiceBound bound) seed, false, none, none⟩
  | .ask (.choice d) _ => ⟨0, setup.takes d, none, none⟩
  | .ask (.choose _) _ =>
  | .ask (.fetch a) _ => ⟨0, false, s.mem.fetched (.processor i) a, none⟩
  | .ask (.load a _) _ | .ask (.rmw a _) _ =>
  | .ask (.load loc) _ | .ask (.rmw _ loc _) _ =>
  | .ask (.platform (.readMsr index)) _ =>
  | .ask (.receive .threadId ..) _ =>
  | .inKernel .. => false
  | .inKernel _ (.ask (.block ready) _) | .inKernel _ (.ask (.receive _ _ ready) _) =>
  | .inKernel _ (.ask (.drainOther other) _) => !(s.threads.get other).isRunning
  | .inKernel _ (.ask (.fork b) _) => !b.inModel
  | .inKernel _ (.ask (.receive .threadId ..) _) => true
  | .inKernel _ (.exit (.fail _)) | .inKernel _ (.exit .unmodelled) => some .undefined
  | .inKernel _ (.exit (.thread last)) =>
  | .inKernel _ rest => (rest.ranges.find? fun x => (located x (K.reach y)).isNone).map .badBuffer
  | .inKernel _ rest => .kernel i (kernelOracle setup s i time seed rest)
  | .inKernel pins (.ask (.receive asked admit _) k) => (reply.answer asked).bind fun a =>
  | .platform q => !(q matches .readMsr _ | .random | .clock)
  | .readApic | .writeApic _ => true
  | .ready _ =>
  | .running .. | .inKernel _ (.ask .drain _) => !setup.fast
  | .running _ _ (.ask q _) => guardThen (privileged q && !Req.isEmulatedAccess K y q) .privileged
  | .running _ _ (.exit (.stop _)) => some .privileged
  | .running _ _ (.exit (.stuck gap)) => some (.stuck gap)
  | .running _ _ rest => .execute i (userOracle setup s i time seed rest)
  | .translate _ acc => !acc.isUser
  | _ => emptyOracle
  | _ => false
  | _ => false
  | _ => none
  | _ => none
  | _ => none
  | _ => true
  | _ => true
  | _ => ⟨time, false, none, some (splitmix64 seed).toBitVec⟩
  | _, _ => none
  | _, some .threadId => none
  | badBuffer (x : Buffer)
  | other (what : String)
  | privileged
  | some (.request j q), some awaited => guardThen (j == i && q.call == awaited.call) q
  | stuck (gap : Unmodelled)
  | undefined
  | ⟨start, started, path⟩, more => ⟨start, started, path.trans more⟩
  · exact .look _ _ ‹_›
  · exact this
  · exact this.trans .dequeue
  ∃ start, Start start ∧ Lts.Reachable (Step x86Isa setup.host setup.kernel) start s.machine
  ⟨y.state, reachable.extend Steps.hurry, y.memo, max time (deadline - y.left), last⟩
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The pure part of the runner: the ways to get from one reached state to another. -/
/-- A process that meets `Start` reaches `s` by steps of the model. -/
/-- An answer that depends on how the thread left user mode. -/
/-- Hand thread `i` a reply, if it waits for one to `q` and this one fits. -/
/-- Now and then a buffered store leaves, more often one of thread `i`. -/
/-- Run thread `i` until it needs the host, waits, has to stop, lingers, or may pause after the
/-- The next step of thread `i` ends its process like this. -/
/-- The planned step, or a step of the store buffer of thread `i` if it is not possible. -/
/-- The process has not ended, and every thread sleeps until another wakes it. -/
/-- The request is for the tables or registers of the system. -/
/-- The request that the thread has just sent, if it waits for a reply. -/
/-- The same table. Compiled code finds threads in it by their numbers. -/
/-- The thread can go on without the outside world or another thread. -/
/-- The thread is about to make a process that is part of the world. -/
/-- The world acts, if it can. -/
/-- Thread `i` goes on, by default without a reply. -/
/-- Undefined bits take any value, but batches of a string instruction stay short. -/
/-- Where a turn may end. -/
/-- Why a run has to stop. -/
@[noinline] def nextAction (s : @& RunState κ) (i time : Nat) (seed : UInt64) :
abbrev Overrule (κ : Type) := κ → Thread interface κ → (c : KernelChoice) → Option c.Ans
deadline, which `sched_yield` brings forward. It does not pause between getting a thread ID and
def applyAction (a : WorldAction) (atOnce : Bool) : Reached setup Start :=
def background (s : RunState κ) (i : Nat) (seed : UInt64) : RunState κ :=
def choiceBound (bound : Nat) : Nat := if bound &&& (bound + 1) == 0 then bound else min bound 255
def defaultAction (s : RunState κ) (i time : Nat) (seed : UInt64) :
def ending (K : Kernel interface κ) (x : κ) (i : Nat) : Thread interface κ → Option ExitStatus
def first (start : UserMachine interface κ) (started : Start start)
def forget : Reached setup Start := { x with state.lastEvent := none }
def hashed {α : Type} (t : Table (Agent Nat) α) : Table (Agent Nat) α :=
def isForking : Thread interface κ → Bool
def kernelOracle (s : RunState κ) (i time : Nat) (seed : UInt64) :
def preemptible : Thread interface κ → Bool
def privileged : Req → Bool
def Reachable (Start : UserMachine interface κ → Prop) (s : RunState κ) : Prop :=
def receive (i : Nat) (q : Request) (reply : SyscallReply) : Option (Reached setup Start) :=
def Split.deadlocked (s : RunState κ) : Bool :=
def Split.ending (s : RunState κ) (i : Nat) : Option ExitStatus :=
def Split.full (s : RunState κ) : Bool := setup.maxThreads ≤ s.threads.numbers.length
def Split.runnable (s : RunState κ) (i : Nat) : Bool :=
def Split.sent (s : RunState κ) (i : Nat) : Option Request :=
def Split.stop (s : RunState κ) (i : Nat) : Option StopReason :=
def step (s : RunState κ) (i time : Nat) (seed : UInt64) : RunState κ :=
def stepFast (i : Nat) (seed : UInt64) (deadline : Nat) : Reached setup Start :=
def stepSlow (i : Nat) (seed : UInt64) (over : Overrule κ := fun _ _ _ => none) :
def Thread.stop (K : Kernel interface κ) (y : κ) : Thread interface κ → Option StopReason
def userOracle (s : RunState κ) (i time : Nat) (seed : UInt64) : Prog Regs → UserOracle
end Reached
end X86.User.Runner
import X86Run.Run.Engine.Look
import X86Run.Run.Proofs.BurstSteps
import X86User.Correct
inductive StopReason
namespace Reached
namespace X86.User.Runner
open Linux
partial def release (x : Reached setup Start) (i : Nat)
partial def runSlice (x : Reached setup Start) (i : Nat) (seed : UInt64) (deadline : Nat)
structure Reached (Start : UserMachine interface κ → Prop) where
theorem nextAction_valid {s : RunState κ} {i time seed} :
theorem Reachable.extend {setup : Setup κ} {Start} {s t : RunState κ} :
theorem Steps.step {s : RunState κ} {i time seed} :
using it, so `Split.full` stays true to the count. -/
variable (x : Reached setup Start)
variable {setup} {Start : UserMachine interface κ → Prop}
variable {κ : Type} (setup : Setup κ)

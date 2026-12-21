-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Correct
import X86Run.Run.Engine.Look
import X86Run.Run.Proofs.BurstSteps

/-! The pure part of the runner: the ways to get from one reached state to another. -/
namespace X86.User.Runner
open Linux
variable {κ : Type} (setup : Setup κ)

/-- Undefined bits take any value, but batches of a string instruction stay short. -/
def choiceBound (bound : Nat) : Nat := if bound &&& (bound + 1) == 0 then bound else min bound 255

def userOracle (s : RunState κ) (i time : Nat) (seed : UInt64) : Prog Regs → UserOracle
  | .ask (.any bound) _ => ⟨uniform (choiceBound bound) seed, false, none, none⟩
  | .ask (.choice d) _ => ⟨0, setup.takes d, none, none⟩
  | .ask (.fetch a) _ => ⟨0, false, s.mem.fetched (.processor i) a, none⟩
  | .ask (.load loc) _ | .ask (.rmw _ loc _) _ =>
    ⟨((s.mem.view (.processor i)).read (8 * loc.length) loc).toNat, false, none, none⟩
  | .ask (.platform (.readMsr index)) _ =>
    ⟨0, false, none, (setup.host.fixedMsr index).map (·.value)⟩
  | _ => ⟨time, false, none, some (splitmix64 seed).toBitVec⟩

def Split.full (s : RunState κ) : Bool := setup.maxThreads ≤ s.threads.numbers.length

def kernelOracle (s : RunState κ) (i time : Nat) (seed : UInt64) :
    KernelProg interface κ UserRegs → KernelOracle interface
  | .ask (.choose _) _ =>
    let x := s.seen setup.kernel i
    { emptyOracle with choice c := setup.pick x time seed c }
  | .ask (.load a _) _ | .ask (.rmw a _) _ =>
    let loc := (Buffer.word32 a .read).loc (setup.kernel.reach (s.seen setup.kernel i))
    { emptyOracle with number := ((s.mem.view (.processor i)).read 32 loc).toNat }
  | .ask (.receive .threadId ..) _ =>
    let ids := (List.range' time (setup.maxThreads + 2)).map
      (.ofNat 64 <| · % (PID_MAX_LIMIT - 1) + 1)
    let id := (ids.find? (!s.full setup && !setup.inUse s.kernel ·)).getD (negErrno EAGAIN)
    { emptyOracle with reply := SyscallReply.answer ⟨id, [], none⟩ }
  | _ => emptyOracle

def defaultAction (s : RunState κ) (i time : Nat) (seed : UInt64) :
    UserMachineAction setup.host.lastCore interface κ :=
  match s.threads.get i with
  | .absent => .stutter
  | .ready _ =>
    .start i 0 (setup.system (setup.kernel.hasTiles (s.seen setup.kernel i) i)) .initial
  | .running _ _ rest => .execute i (userOracle setup s i time seed rest)
  | .inKernel _ rest => .kernel i (kernelOracle setup s i time seed rest)

@[noinline] def nextAction (s : @& RunState κ) (i time : Nat) (seed : UInt64) :
    UserMachineAction setup.host.lastCore interface κ :=
  let due := fun _ => setup.kernel.signalPending (setup.ownSignals i (s.seen setup.kernel i)) i
  if s.threads.get i matches .ready _ && due () then .signal i
  else if s.threads.get i matches .running _ _ (.ask (.translate ..) _) && due () then
    .pageFault i .notPresent
  else match setup.divert.bind (· s.machine i seed) with
    | some a => a
    | none => defaultAction setup s i time seed

theorem nextAction_valid {s : RunState κ} {i time seed} :
    (nextAction setup s i time seed).Valid setup.host setup.kernel s.machine := by
  simp only [nextAction, defaultAction, kernelOracle]
  repeat' split
  all_goals first | exact ⟨setup.userMode _, rfl⟩ | trivial | exact Subtype.property _

/-- The planned step, or a step of the store buffer of thread `i` if it is not possible. -/
def step (s : RunState κ) (i time : Nat) (seed : UInt64) : RunState κ :=
  if let some t := s.look i setup.kernel then t else
  match s.act setup.host setup.kernel (nextAction setup s i time seed) with
  | (true, t) => t
  | (false, t) => t.dequeue setup.host.cfg.profile i 0

theorem Steps.step {s : RunState κ} {i time seed} :
    Steps setup.host setup.kernel s (step setup s i time seed) := by
  have := Steps.act (nextAction_valid setup (s := s) (i := i) (time := time) (seed := seed))
  unfold Runner.step
  split
  · exact .look _ _ ‹_›
  split <;> rename_i e <;> rw [e] at this
  · exact this
  · exact this.trans .dequeue

/-- Now and then a buffered store leaves, more often one of thread `i`. -/
def background (s : RunState κ) (i : Nat) (seed : UInt64) : RunState κ :=
  let x := (splitmix64 (seed + 1) >>> 2).toNat
  let j := if x % 2 == 0 then i else s.threads.number (x / 8 % setup.maxThreads)
  s.dequeue setup.host.cfg.profile j (x / 2 % 4)

/-- Why a run has to stop. -/
inductive StopReason
  | stuck (gap : Unmodelled)
  | privileged
  | undefined
  | badBuffer (x : Buffer)
  | other (what : String)

/-- The request is for the tables or registers of the system. -/
def privileged : Req → Bool
  | .translate _ acc => !acc.isUser
  | .platform q => !(q matches .readMsr _ | .random | .clock)
  | .readApic | .writeApic _ => true
  | _ => false

def Thread.stop (K : Kernel interface κ) (y : κ) : Thread interface κ → Option StopReason
  | .running _ _ (.exit (.stuck gap)) => some (.stuck gap)
  | .running _ _ (.exit (.stop _)) => some .privileged
  | .running _ _ (.ask q _) => guardThen (privileged q && !Req.isEmulatedAccess K y q) .privileged
  | .inKernel _ (.exit (.fail _)) | .inKernel _ (.exit .unmodelled) => some .undefined
  | .inKernel _ rest => (rest.ranges.find? fun x => (located x (K.reach y)).isNone).map .badBuffer
  | _ => none

def Split.stop (s : RunState κ) (i : Nat) : Option StopReason :=
  Thread.stop setup.kernel (s.seen setup.kernel i) (s.threads.get i)
    <|> (setup.objects.bind (· s.machine i)).map .other

/-- The thread can go on without the outside world or another thread. -/
def Split.runnable (s : RunState κ) (i : Nat) : Bool :=
  match s.threads.get i with
  | .absent => false
  | .inKernel _ (.ask (.receive .threadId ..) _) => true
  | .inKernel _ (.ask (.block ready) _) | .inKernel _ (.ask (.receive _ _ ready) _) =>
    ready (setup.ownSignals i (s.seen setup.kernel i))
  | .inKernel _ (.ask (.drainOther other) _) => !(s.threads.get other).isRunning
  | _ => true

/-- The request that the thread has just sent, if it waits for a reply. -/
def Split.sent (s : RunState κ) (i : Nat) : Option Request :=
  match s.lastEvent, (s.threads.get i).awaited with
  | _, some .threadId => none
  | some (.request j q), some awaited => guardThen (j == i && q.call == awaited.call) q
  | _, _ => none

/-- The process has not ended, and every thread sleeps until another wakes it. -/
def Split.deadlocked (s : RunState κ) : Bool :=
  s.status.isNone && s.threads.numbers.all fun i =>
    match s.threads.get i with
    | .inKernel _ (.ask (.block ready) _) => !ready (s.seen setup.kernel i)
    | _ => false

/-- Where a turn may end. -/
def preemptible : Thread interface κ → Bool
  | .running .. | .inKernel _ (.ask .drain _) => !setup.fast









































































      && !sigismember t.sigwaitSet g.signo
      && !x.tasks.any (sigismember ·.sigwaitSet g.signo)))
      && unblocked then cleared
      ((atOnce || x.fatalAtOnce i g || x.fatalOnArrival g) && !dumpsCore g.signo) x
      (setHandler signo SIG_DFL bared))
      else if !g.processDirected && g.code.any (Bits.slt 0#32) then 0 else g.signo
      ignoreForInit g x
      old.pending.any fun g => g.processDirected && g.signo == y.1 }
      || !(g.processDirected && others.any (·.canTake g)))
    !old.signalPending t.thread && !old.spuriouslyWoken.contains t.thread
    && (!g.processDirected || (x.disposition g.signo == .kill && !x.unkillable
    && ((unpick x).recipients g).any ready
    && ((x.picked == some g && g.target == (x.task i).tid) || x.wokenFor.contains (g.signo, i)
    && (isQueueable g || !repeats)
    && (x.effectiveDisposition g.signo != .ignore || named.all (sigismember ·.blocked g.signo))
    && has (x.actions.get SIGCHLD).flags SA_NOCLDSTOP
    && sameQueue g other && other.signo == g.signo
    && x.tasks.any (·.accepts g)
    (g.fields ++ words.2 ++ g.code.getD SI_USER ++ words.1 ++ Bits.ofNat 32 g.signo)).toBytes
    (if g.signo == SIGCONT && found then endStop x else x)
    (more : Option (Bits 32 × Bits 32)) (x : State) : State :=
    + if !fault then 100 + g.signo
    else arrive g atOnce
    fun (t : KernelTask) => isFor t.tid g && sigismember (t.blocked &&& t.sigwaitSet) g.signo
    fun j => !x.signalPending j && !x.spuriouslyWoken.contains j && (x.task j).sigwaitSet == 0#64
    halting := [], stopped := false
    if (y.nextSignal i (set y)).any (y.checked · == none) then dequeueSignal i (set y) y else y
    if unblockable.contains g.signo && x.unkillable && x.hasTarget g && !x.exiting then
    pending := x.pending.eraseP (next == some ·), picked := none
    pending := x.pending.filter (!signos.contains ·.signo)
    queueSignal g (updateTask i (·.setBlocked (t.blocked &&& ~~~sigset [signo]))
    setGroupExit (.killed g.signo) (queueSignal g x)
    signo
    spuriouslyWoken := gone.flatMap x.recipients ++ x.spuriouslyWoken }
    spuriouslyWoken := if x.stopped then x.tasks.map (·.thread) else x.spuriouslyWoken }
    spuriouslyWoken := woken ++ x.spuriouslyWoken.filter (!woken.contains ·)
    t.tid == g.target && !sigismember t.blocked g.signo && t.sigwaitSet == 0#64
    when (!(← chance .signalUnnoticed)) (failInterrupted i code)
    wokenFor := seen ++ x.wokenFor.filter (!seen.contains ·) }
    { x with pending := x.pending.map fun other => if same other then g else other }
    || x.pending.any fun g => isFor t.tid g && sigismember (x.unblocked i) g.signo && !x.hides t g
  (Bits.zext 1024
  (if g.processDirected then 200 else 0)
  (SIGRTMIN ≤ᵇ g.signo && g.code.isSome) || (timerOf g).isSome
  (x.task i).accepts g
  (x.tasks.filter fun t => t.accepts g && !x.hides t g).map (·.thread)
  [SIGQUIT, SIGILL, SIGTRAP, SIGABRT, SIGBUS, SIGFPE, SIGSEGV, SIGXCPU, SIGXFSZ, SIGSYS].contains
  deriving DecidableEq
  else arrive g atOnce ((atOnce || x.fatalOnArrival g) && !(dumpsCore g.signo && x.isFatal g)) x
  else if [SIGCHLD, SIGCONT, SIGURG, SIGWINCH].contains signo then .ignore
  else if g.processDirected && !x.hasTid g.target && x.effectiveDisposition g.signo == .ignore
  else if handler != SIG_DFL then .handle
  else if quiet && wanted then { y with picked := some g }
  else if stopSignals.contains signo then .stop else .kill
  else if x.keepsSignal g then { x with pending := x.pending ++ [g] } else x
  else if x.unkillable && g.signo == SIGSTOP && x.hasTarget g && !atOnce then ignoreForInit g x
  else queueSignal g (if x.disposition signo == .handle then x else bared)
  else queueSignal g cleared
  else x
  else { y with picked := x.picked.filter (·.signo != g.signo) }
  fail code
  flushSignals (if g.signo == SIGSTOP then [SIGCONT] else [])
  forceInfo i signo code detail none
  g.processDirected == other.processDirected && isFor g.target other
  g.signo == SIGCHLD && g.code.any [CLD_TRAPPED, CLD_STOPPED, CLD_CONTINUED].contains
  getModifyState fun x =>
  if !g.processDirected || (!old.keepsSignal g && g.signo <ᵇ SIGRTMIN) then x
  if (timerOf g).isSome then do pure ((← get).checked g) else pure (some g)
  if atOnce && y.exiting then x else pick g x (postSignal g now y)
  if g.code == some SI_TIMER && g.queued.isNone then some (g.fields.slice 0 32) else none
  if g.signo == SIGKILL && atOnce && x.dumping && x.isFatal g then { x with groupExit := none }
  if handler == SIG_IGN then .ignore
  if sigismember t.blocked signo || x.disposition signo == .ignore then
  if spared then .ignore else x.disposition signo
  if x.declines g || ((timerOf g).isSome && x.pending.any (timerOf · == timerOf g)) then x
  if x.isFatal g && (atOnce || g.signo == SIGKILL) then
  if x.pending.any same then
  isFor t.tid g && !sigismember t.blocked g.signo
  let able := x.tasks.filter fun t => t.canTake g && !x.hides t g
  let atOnce ← chance (.immediate g)
  let bare := { x with pending := x.pending.map fun (g : SigInfo) => { g with code := none } }
  let bared := { x with unkillable := false }
  let cancelled := if g.signo == SIGCONT then stopSignals else resumes
  let cleared := flushSignals (cancelled.filter fun _ => found)
  let fault := [SIGILL, SIGTRAP, SIGBUS, SIGFPE, SIGSEGV, SIGSYS].contains g.signo
  let found := x.hasTarget g || (atOnce && x.lastMasks.any (·.1 == g.target))
  let g : SigInfo := ⟨t.tid, false, signo, some code, detail, more⟩
  let gone := signos.flatMap fun signo => x.pending.filter (·.signo == signo)
  let handler := (x.actions.get signo).handler
  let mask := (x.lastMasks.lookup g.target).getD none
  let named := killed.map fun (a : U64) => if a == 0#64 || a.bit 31 then x.pid else a
  let named := x.tasks.find? (·.tid == g.target)
  let next := x.nextSignal i set
  let offered := x.pending.filter fun g => isFor (x.task i).tid g && sigismember set g.signo
  let others := x.tasks.filter (·.thread != i)
  let quiet := old.tasks.all fun t =>
  let ready :=
  let repeats := x.pending.any fun other => sameQueue g other && other.signo == g.signo
  let resumes := if stopSignals.contains g.signo then [SIGCONT] else []
  let same := fun (other : SigInfo) => isQueueable g && x.keepsSignal g && other.code.isNone
  let seen := (x.pending.filter (·.processDirected)).map (·.signo, i)
  let sender := (← get).pid.splice 32 (← choose .uid)
  let spared := x.unkillable && x.disposition signo != .handle && !unblockable.contains signo
  let step := fun (y : State) (_ : SigInfo) =>
  let t := x.task i
  let t := x.task i
  let takers := (able.filter (·.tid == g.target) ++ able.reverse).map (·.thread)
  let unblocked := (mask.map (!sigismember · g.signo)).getD atOnce
  let waits :=
  let wanted := old.tasks.any fun t =>
  let woken := (g.signo, takers.getD (← choose (.upTo (takers.length - 1))) i)
  let woken := next.toList.flatMap x.recipients
  let words := g.queued.getD (0#32, 0#32)
  let x ← get
  let y := forgetWoken old x
  let y := killDuringDump g atOnce x
  match ((timerOf g).map x.timers.get).getD .once with
  match x.groupExit with
  modifyState (setSigpending i)
  modifyState fun y => { y with wokenFor := woken :: y.wokenFor.filter (· != woken) }
  offered.find? fun g => offered.all (dequeueRank g ≤ᵇ dequeueRank ·)
  pure (dropStale i set (← getModifyState fun x => take (dropStale i set x)))
  pure ⟨target, shared, signo, some code, sender.zext 256, none⟩
  sigismember (~~~t.blocked ||| t.sigwaitSet) g.signo
  sigset ((bare.nextSignal i set).toList.map (·.signo))
  unpick (updateTask i f x)
  validSigno g.signo && (g.processDirected || named.isSome)
  void (postInternal i (← selfSigInfo (named.getD (x.task i).tid) killed.isSome signo SI_USER))
  when ((sees (← get)).signalPending i) do
  x.disposition g.signo == .kill && !x.unkillable && !x.tasks.any waits
  x.dying || x.stopped || t.sigpending
  x.keepsSignal { g with code := g.code.or (some SI_USER) } && x.disposition g.signo == .kill
  x.pending.foldl step x
  x.picked == some g && t.tid != g.target && t.settled && !x.spuriouslyWoken.contains t.thread
  x.processes.any fun y => x.hasTid y.madeBy && y.unborn.contains y.pid
  x.stopped || x.pending.any fun g => isFor (x.task i).tid g && sigismember (x.unblocked i) g.signo
  { t with blocked := blockable set, sigpending := t.sigpending || blockable set != t.blocked }
  { x with
  { x with
  { x with
  { x with actions := x.actions.set signo { x.actions.get signo with handler := handler } }
  { x with timers := x.timers.set timer state }
  { x with wokenFor := x.wokenFor.filter fun y =>
  | .once => some g
  | .repeats overrun => some { g with fields := g.fields.splice 32 overrun }
  | .stale => none
  | _ => false
  | ignore | stop | kill | handle
  | some (.killed signo) => dumpsCore signo
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Calls that are cut short -/
/-! ## Sending -/
/-! ## Taking -/
/-! ## Who is woken
/-! Signals on their way: which are kept, who may take them, and in what order. -/
/-- A call may be cut short when a signal is due in the state that it `sees`. `clone` sees none as
/-- A change of mask ends the pick. -/
/-- A fault that is blocked or ignored gets the default action. -/
/-- A signal without details is judged as if `kill` had sent it. -/
/-- A stop is due, or a signal that woke the thread or that no other can take. -/
/-- A thread brings a signal on itself, or on its process by `pidfd_send_signal` or by `kill` of a
/-- A thread's own signals come first. Among them faults with a positive code come first, then
/-- An ignored signal is kept only if the thread it names blocks it or is not there. -/
/-- Any thread may now be woken. -/
/-- Both are for the process, or for the same thread. -/
/-- Drop and `take` in one step. The result is the state before `take`. -/
/-- From this process, with any user number. -/
/-- If no thread of `old` was woken or waits for it, a new signal wakes only the thread that it
/-- If signal `g` from thread `i` kills and dumps no core, it does so as it is sent: the sender can
/-- If the signal kills, it does so as it arrives: a thread that has nothing else to take is ready
/-- It does not block the signal, or waits for it. -/
/-- It is dying, other than for `execve`. -/
/-- Keep the wakes for signals that are pending in `old`. -/
/-- KILL may replace the status while the process dumps core, so the old one is dropped. -/
/-- KILL or STOP that process 1 ignores. STOP still cancels a pending CONT. -/
/-- Linux checks the timer after it has taken the signal. -/
/-- One of its threads has made a process that is not yet born. -/
/-- Real-time signals with details, and those of timers. Others are kept once. -/
/-- Signal `n` is bit `n - 1` of a set. -/
/-- Some thread that can take the signal, such as `i`, was woken for it. Choice zero is the usual
/-- Stopping and continuing cancel each other, perhaps even if sent to a thread that has ended. A
/-- Take stale signals until the next one is not. -/
/-- The 128 bytes that describe it (`siginfo_t`). -/
/-- The effect when the signal is sent or taken. Process 1 ignores default actions, but for KILL and
/-- The number of the timer that sent it. -/
/-- The process has asked not to be told when a child stops or continues. -/
/-- The signal reaches the process. `now` says that it takes effect as it is sent, and `atOnce` that
/-- The signal that a wait takes, as a set. Unlike in delivery, codes do not affect the order. -/
/-- The signal was picked for another thread, and this one has no cause to look for it. -/
/-- The thread counts as woken for all that is pending for the process. -/
/-- The thread has cause to look: it is to end or stop, was marked, or sees a signal that it does
/-- The world sends a signal. Nothing comes if the process `declines` it or its timer's signal is
/-- These dump core, so they wait for a thread to take them. -/
/-- Thread `i` sends a signal. The result is the old state. -/
/-- What a thread gets of a signal that it has taken. The count of overruns follows the number of
@[expose] public section
A signal for the process may be `picked` for the thread that it names. Others then need not see
abbrev arrive (g : SigInfo) (atOnce now : Bool) (x : State) : State :=
abbrev KernelTask.accepts (t : KernelTask) (g : SigInfo) : Bool :=
abbrev State.hasTarget (x : State) (g : SigInfo) : Bool := g.processDirected || x.hasTid g.target
abbrev unblockable : List Signo := [SIGKILL, SIGSTOP]
counts if it is known. -/
def blockable (set : U64) : U64 := set &&& ~~~sigset unblockable
def changeMask (i : Nat) (f : KernelTask → KernelTask) (x : State) : State :=
def checkTimer (g : SigInfo) : M (Option SigInfo) :=
def dequeueRank (g : SigInfo) : Nat :=
def dequeueSignal (i : Nat) (set : U64) (x : State) : State :=
def dropStale (i : Nat) (set : State → U64) (x : State) : State :=
def dumpsCore (signo : Signo) : Bool :=
def endStop (x : State) : State :=
def failInterrupted {α : Type} (i : Nat) (code : Errno) : M α := do
def flushSignals (signos : List Signo) (x : State) : State :=
def forceInfo (i : Nat) (signo : Signo) (code : Bits 32) (detail : Bits 256)
def forceSignal (i : Nat) (signo : Signo) (code : Bits 32) (detail : Bits 256) : State → State :=
def forgetWoken (old x : State) : State :=
def ignoreForInit (g : SigInfo) : State → State :=
def isFor (id : U64) (g : SigInfo) : Bool := g.processDirected || g.target == id
def isQueueable (g : SigInfo) : Bool :=
def KernelTask.canTake (t : KernelTask) (g : SigInfo) : Bool :=
def KernelTask.setBlocked (t : KernelTask) (set : U64) : KernelTask :=
def killDuringDump (g : SigInfo) (atOnce : Bool) (x : State) : State :=
def mayBeInterrupted (i : Nat) (sees : State → State) (code : Errno) : M Unit := do
def nameWoken (i : Nat) (x : State) (g : SigInfo) : M Unit := do
def pick (g : SigInfo) (old x : State) : State :=
def postExternal (g : SigInfo) (atOnce : Bool) (x : State) : State :=
def postInternal (i : Nat) (g : SigInfo) : M State := do
def postSignal (g : SigInfo) (atOnce : Bool) (x : State) : State :=
def queueSignal (g : SigInfo) (x : State) : State :=
def raiseOnSelf (i : Nat) (killed : Option U64) (signo : Signo) : M Unit := do
def sameQueue (g other : SigInfo) : Bool :=
def selfSigInfo (target : U64) (shared : Bool) (signo : Signo) (code : Bits 32) : M SigInfo := do
def setHandler (signo : Signo) (handler : U64) (x : State) : State :=
def setSigpending (i : Nat) : State → State := updateTask i fun t => { t with sigpending := true }
def setTimer (timer : Bits 32) (state : TimerState) (x : State) : State :=
def siginfoBytes (g : SigInfo) : List Byte :=
def sigismember (set : U64) (signo : Signo) : Bool := set.bit (signo - 1)
def sigset (signos : List Signo) : U64 := Bits.ofFlags 64 (signos.map (· - 1, true))
def State.checked (x : State) (g : SigInfo) : Option SigInfo :=
def State.declines (x : State) (g : SigInfo) : Bool :=
def State.disposition (x : State) (signo : Signo) : Disposition :=
def State.dumping (x : State) : Bool :=
def State.effectiveDisposition (x : State) (signo : Signo) : Disposition :=
def State.exiting (x : State) : Bool := x.groupExit.any (·.nextProgram.isNone)
def State.fatalAtOnce (x : State) (i : Nat) (g : SigInfo) : Bool :=
def State.fatalOnArrival (x : State) (g : SigInfo) : Bool :=
def State.forking (x : State) : Bool :=
def State.hasTid (x : State) (id : U64) : Bool := x.tasks.any (·.tid == id)
def State.hides (x : State) (t : KernelTask) (g : SigInfo) : Bool :=
def State.isFatal (x : State) (g : SigInfo) : Bool :=
def State.keepsSignal (x : State) (g : SigInfo) : Bool :=
def State.mustDeliver (x : State) (i : Nat) : Bool :=
def State.nextSignal (x : State) (i : Nat) (set : U64) : Option SigInfo :=
def State.nextWaited (x : State) (i : Nat) (set : U64) : U64 :=
def State.recipients (x : State) (g : SigInfo) : List Nat :=
def State.signalPending (x : State) (i : Nat) : Bool :=
def State.unblocked (x : State) (i : Nat) : U64 := ~~~(x.task i).blocked
def stopSignals : List Signo := [SIGSTOP, SIGTSTP, SIGTTIN, SIGTTOU]
def takeAtOnce (i : Nat) (set : State → U64) (take : State → State) : M State := do
def timerOf (g : SigInfo) : Option (Bits 32) :=
def unpick (x : State) : State := { x with picked := none }
end X86.User.Linux
ends. -/
for it, and none waits for it. -/
group or ended thread. -/
inductive Disposition
it. -/
KILL ends a core dump, and that a process that is still exiting drops the signal. -/
module
names, if that one neither blocks it nor waits for others. Otherwise a pick with that number
namespace X86.User.Linux
not block. -/
one. -/
picked for another thread. -/
public import X86User.Abi.Wait
public import X86User.Linux.Monad
signal that kills stays pending. One for the process may name such a thread, whose last mask then
signals with the number of a fault, then the rest by number. -/
still pending. Process 1 may ignore STOP. -/
STOP. -/
take it and, if it is for the process, no thread waits for it. -/
the timer. -/

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Wait
public import X86User.Linux.Monad

/-! Signals on their way: which are kept, who may take them, and in what order. -/

@[expose] public section
namespace X86.User.Linux

/-- Signal `n` is bit `n - 1` of a set. -/
def sigset (signos : List Signo) : U64 := Bits.ofFlags 64 (signos.map (· - 1, true))

def sigismember (set : U64) (signo : Signo) : Bool := set.bit (signo - 1)

abbrev unblockable : List Signo := [SIGKILL, SIGSTOP]

def blockable (set : U64) : U64 := set &&& ~~~sigset unblockable

def KernelTask.setBlocked (t : KernelTask) (set : U64) : KernelTask :=
  { t with blocked := blockable set, sigpending := t.sigpending || blockable set != t.blocked }

def stopSignals : List Signo := [SIGSTOP, SIGTSTP, SIGTTIN, SIGTTOU]

inductive Disposition
  | ignore | stop | kill | handle
  deriving DecidableEq

def State.disposition (x : State) (signo : Signo) : Disposition :=
  let handler := (x.actions.get signo).handler
  if handler == SIG_IGN then .ignore
  else if handler != SIG_DFL then .handle
  else if [SIGCHLD, SIGCONT, SIGURG, SIGWINCH].contains signo then .ignore
  else if stopSignals.contains signo then .stop else .kill

/-- The effect when the signal is sent or taken. Process 1 ignores default actions, but for KILL and
STOP. -/
def State.effectiveDisposition (x : State) (signo : Signo) : Disposition :=
  let spared := x.unkillable && x.disposition signo != .handle && !unblockable.contains signo
  if spared then .ignore else x.disposition signo

def setHandler (signo : Signo) (handler : U64) (x : State) : State :=
  { x with actions := x.actions.set signo { x.actions.get signo with handler := handler } }

/-- The number of the timer that sent it. -/
def timerOf (g : SigInfo) : Option (Bits 32) :=
  if g.code == some SI_TIMER && g.queued.isNone then some (g.fields.slice 0 32) else none

/-- The 128 bytes that describe it (`siginfo_t`). -/
def siginfoBytes (g : SigInfo) : List Byte :=
  let words := g.queued.getD (0#32, 0#32)
  (Bits.zext 1024
    (g.fields ++ words.2 ++ g.code.getD SI_USER ++ words.1 ++ Bits.ofNat 32 g.signo)).toBytes

def State.hasTid (x : State) (id : U64) : Bool := x.tasks.any (·.tid == id)

/-- One of its threads has made a process that is not yet born. -/
def State.forking (x : State) : Bool :=
  x.processes.any fun y => x.hasTid y.madeBy && y.unborn.contains y.pid

abbrev State.hasTarget (x : State) (g : SigInfo) : Bool := g.processDirected || x.hasTid g.target

def isFor (id : U64) (g : SigInfo) : Bool := g.processDirected || g.target == id

/-- Both are for the process, or for the same thread. -/
def sameQueue (g other : SigInfo) : Bool :=
  g.processDirected == other.processDirected && isFor g.target other

abbrev KernelTask.accepts (t : KernelTask) (g : SigInfo) : Bool :=
  isFor t.tid g && !sigismember t.blocked g.signo

/-- Real-time signals with details, and those of timers. Others are kept once. -/
def isQueueable (g : SigInfo) : Bool :=
  (SIGRTMIN ≤ᵇ g.signo && g.code.isSome) || (timerOf g).isSome

/-- An ignored signal is kept only if the thread it names blocks it or is not there. -/
def State.keepsSignal (x : State) (g : SigInfo) : Bool :=
  let named := x.tasks.find? (·.tid == g.target)
  let repeats := x.pending.any fun other => sameQueue g other && other.signo == g.signo
  validSigno g.signo && (g.processDirected || named.isSome)
    && (x.effectiveDisposition g.signo != .ignore || named.all (sigismember ·.blocked g.signo))
    && (isQueueable g || !repeats)

def State.unblocked (x : State) (i : Nat) : U64 := ~~~(x.task i).blocked

/-! ## Who is woken

A signal for the process may be `picked` for the thread that it names. Others then need not see
it. -/

/-- The signal was picked for another thread, and this one has no cause to look for it. -/
def State.hides (x : State) (t : KernelTask) (g : SigInfo) : Bool :=
  x.picked == some g && t.tid != g.target && t.settled && !x.spuriouslyWoken.contains t.thread

def State.recipients (x : State) (g : SigInfo) : List Nat :=
  (x.tasks.filter fun t => t.accepts g && !x.hides t g).map (·.thread)

/-- The thread has cause to look: it is to end or stop, was marked, or sees a signal that it does
not block. -/
def State.signalPending (x : State) (i : Nat) : Bool :=
  let t := x.task i
  x.dying || x.stopped || t.sigpending
    || x.pending.any fun g => isFor t.tid g && sigismember (x.unblocked i) g.signo && !x.hides t g

/-- It does not block the signal, or waits for it. -/
def KernelTask.canTake (t : KernelTask) (g : SigInfo) : Bool :=
  sigismember (~~~t.blocked ||| t.sigwaitSet) g.signo

/-- A stop is due, or a signal that woke the thread or that no other can take. -/
def State.mustDeliver (x : State) (i : Nat) : Bool :=
  let others := x.tasks.filter (·.thread != i)
  x.stopped || x.pending.any fun g => isFor (x.task i).tid g && sigismember (x.unblocked i) g.signo
    && ((x.picked == some g && g.target == (x.task i).tid) || x.wokenFor.contains (g.signo, i)
      || !(g.processDirected && others.any (·.canTake g)))

/-- Keep the wakes for signals that are pending in `old`. -/
def forgetWoken (old x : State) : State :=
  { x with wokenFor := x.wokenFor.filter fun y =>
      old.pending.any fun g => g.processDirected && g.signo == y.1 }

/-- If no thread of `old` was woken or waits for it, a new signal wakes only the thread that it
names, if that one neither blocks it nor waits for others. Otherwise a pick with that number
ends. -/
def pick (g : SigInfo) (old x : State) : State :=
  let quiet := old.tasks.all fun t =>
    !old.signalPending t.thread && !old.spuriouslyWoken.contains t.thread
      && !sigismember t.sigwaitSet g.signo
  let wanted := old.tasks.any fun t =>
    t.tid == g.target && !sigismember t.blocked g.signo && t.sigwaitSet == 0#64
  let y := forgetWoken old x
  if !g.processDirected || (!old.keepsSignal g && g.signo <ᵇ SIGRTMIN) then x
  else if quiet && wanted then { y with picked := some g }
  else { y with picked := x.picked.filter (·.signo != g.signo) }

/-- Any thread may now be woken. -/
def unpick (x : State) : State := { x with picked := none }

/-- A change of mask ends the pick. -/
def changeMask (i : Nat) (f : KernelTask → KernelTask) (x : State) : State :=
  unpick (updateTask i f x)

/-- Some thread that can take the signal, such as `i`, was woken for it. Choice zero is the usual
one. -/
def nameWoken (i : Nat) (x : State) (g : SigInfo) : M Unit := do
  let able := x.tasks.filter fun t => t.canTake g && !x.hides t g
  let takers := (able.filter (·.tid == g.target) ++ able.reverse).map (·.thread)
  let woken := (g.signo, takers.getD (← choose (.upTo (takers.length - 1))) i)
  modifyState fun y => { y with wokenFor := woken :: y.wokenFor.filter (· != woken) }

/-! ## Sending -/

def flushSignals (signos : List Signo) (x : State) : State :=
  let gone := signos.flatMap fun signo => x.pending.filter (·.signo == signo)
  { x with
    pending := x.pending.filter (!signos.contains ·.signo)
    spuriouslyWoken := gone.flatMap x.recipients ++ x.spuriouslyWoken }

def queueSignal (g : SigInfo) (x : State) : State :=
  let same := fun (other : SigInfo) => isQueueable g && x.keepsSignal g && other.code.isNone
    && sameQueue g other && other.signo == g.signo
  if x.pending.any same then
    { x with pending := x.pending.map fun other => if same other then g else other }
  else if x.keepsSignal g then { x with pending := x.pending ++ [g] } else x

def setTimer (timer : Bits 32) (state : TimerState) (x : State) : State :=
  { x with timers := x.timers.set timer state }

/-- What a thread gets of a signal that it has taken. The count of overruns follows the number of
the timer. -/
def State.checked (x : State) (g : SigInfo) : Option SigInfo :=
  match ((timerOf g).map x.timers.get).getD .once with
  | .stale => none
  | .once => some g
  | .repeats overrun => some { g with fields := g.fields.splice 32 overrun }


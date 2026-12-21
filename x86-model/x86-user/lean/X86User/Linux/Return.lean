-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Exit
public import X86User.Linux.Rseq
public import X86User.Linux.Signal.Frame
public import X86User.Machine.Entry

/-! The way back to user code: a call gets its result or starts again, signals are taken, and the
thread resumes or ends. -/

@[expose] public section
namespace X86.User.Linux

def clobberOnReturn (u : UserRegs) : M UserRegs := do pure (clobber u (← anyBits 896))

/-- Return to user code. -/
def returnLive (i : Nat) (u : UserRegs) (x : State) : M UserRegs := do
  refreshRseq i x
  clobberOnReturn u

/-- The thread ends if the process is dying. Otherwise the result is the state. -/
def unlessGroupExit (i : Nat) : M State := do
  let x ← get
  match x.groupExit with
  | none => pure x
  | some status => exitThread i status

def exitToUser (i : Nat) (u : UserRegs) : M UserRegs := do returnLive i u (← unlessGroupExit i)

/-- Return without taking what is due, and name a thread that was woken for it. -/
def exitLeaving (i : Nat) (u : UserRegs) : M UserRegs := do
  let x ← unlessGroupExit i
  forM (nameWoken i x) (x.pending.filter fun g => g.processDirected && (x.recipients g).contains i)
  returnLive i u x

/-! ## Taking signals -/

/-- The signals to take now: none if the thread is to end. Without `takeAll`, those that stop or are
ignored stay pending. -/
def State.deliverable (x : State) (i : Nat) (takeAll : Bool) : U64 :=
  let idle := fun signo => [Disposition.ignore, .stop].contains (x.effectiveDisposition signo)
  if x.dying then 0#64
  else if takeAll then x.unblocked i
  else x.unblocked i &&& ~~~sigset ((x.pending.map (·.signo)).filter idle)

/-- A handler may be for one use. -/
def spendHandler (g : SigInfo) (x : State) : State :=
  if x.disposition g.signo == .handle && has (x.actions.get g.signo).flags SA_RESETHAND then
    setHandler g.signo SIG_DFL x
  else x

/-- Join a stop if `takeAll`, or take the next signal. Taking STOP stops the process at once. -/
def dequeueForDelivery (i : Nat) (takeAll : Bool) (x : State) : State :=
  let set := x.deliverable i takeAll
  let next := x.nextSignal i set
  let untimed := next.filter (timerOf · == none)
  let taken := untimed.toList.foldr spendHandler (dequeueSignal i set x)
  let halts := next.any (x.effectiveDisposition ·.signo == .stop)
  let stops := next.any (·.signo == SIGSTOP)
  let join := fun (y : State) => { y with halting := i :: y.halting, stopped := y.stopped || stops }
  if takeAll && x.stopped then join x else if halts then join taken else taken

/-- The state that gives the action for a signal taken in `x`. For a timer Linux reads the action
later. -/
def lookUpAction (g : SigInfo) (x : State) : M State :=
  if (timerOf g).isSome then getModifyState (spendHandler g) else pure x

/-- The thread has taken a signal that stops. Nothing stops if CONT has emptied `halting` meanwhile.
Only STOP stops an orphaned group. -/
def stopProcess (i : Nat) (signo : Signo) : M Unit := do
  let holds := !(← chance .orphaned) || signo == SIGSTOP
  modifyState fun x => { x with
    halting := x.halting.filter (· != i), stopped := x.stopped || (holds && x.halting.contains i) }

/-- Wait for the next CONT. Linux may still have to update the `rseq` area. -/
def waitWhileStopped (i : Nat) : M Unit := do
  let x ← get
  request (.unpin (!disjointFrom (x.task i).rseq rseqAreaBytes ·))
  refreshRseq i x
  drain
  notify .halted
  block fun x => x.dying || !x.halting.contains i

/-- A lost frame brings SEGV. If it was for SEGV, that handler is dropped. -/
def loseFrame (i : Nat) (signo : Signo) (u : UserRegs) : M UserRegs := do
  modifyState fun x =>
    forceSignal i SIGSEGV SI_KERNEL 0#256
      (if signo == SIGSEGV then setHandler SIGSEGV SIG_DFL x else x)
  pure u

def startHandler (i : Nat) (a : Sigaction) (g : SigInfo) (trap : Overlay) (u : UserRegs) :
    M UserRegs := do
  drain
  let x ← get
  refreshRseq i x
  let room ← findsRoom i a (u.gpr.get .rsp)
  let frame := [x.sigframeRoom i a (u.gpr.get .rsp)]
  let v ← (if room then fillingFreed x.mm frame (fun _ => frame) (setupSigframe i a g trap u)
    else loseFrame i g.signo u)
  refreshRseq i x
  pure v

/-- This also clears the marks of having been woken. -/
def restoreSavedMask (i : Nat) (x : State) : State :=
  changeMask i (fun t =>
    { t with blocked := t.savedMask.getD t.blocked, savedMask := none
             sigpending := false, recounted := false, settled := true })
    { x with spuriouslyWoken := x.spuriouslyWoken.filter (· != i) }

def restoreMaskAndReturn (i : Nat) (u : UserRegs) : M UserRegs := do
  modifyState (restoreSavedMask i)
  exitToUser i u

/-- If the mask changes or a signal has come for this thread, `more` takes what is due. -/
def restoreMaskThen (i : Nat) (u : UserRegs) (more : M UserRegs) : M UserRegs := do
  let x ← getModifyState (restoreSavedMask i)
  if (x.task i).savedMask.any (· != (x.task i).blocked) || x.mustDeliver i then
    refreshRseq i x
    more
  else exitLeaving i u

/-- A thread that may have been woken for nothing may leave what other threads can take. -/
def leavesSignals (i : Nat) (x : State) : M Bool :=
  if x.spuriouslyWoken.contains i && !x.mustDeliver i then chance .signalStolen else pure false

/-- Signals that came after the thread took one may be left, unless the handler changes the mask. -/
def leavesAfterTaking (i : Nat) (mask : U64) : M Bool := do
  let x ← get

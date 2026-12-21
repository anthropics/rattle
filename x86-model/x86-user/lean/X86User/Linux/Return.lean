






































             sigpending := false, recounted := false, settled := true })
            demand (!(y.task i).hasTiles)
            if ← leavesAfterTaking i (y.task i).blocked then restoreMaskThen i u more else more
            let a := y.actions.get g.signo
            let more := loop fun _ => u
            let u ← startHandler i a info trap (regs (some a))
            loop regs
            stopProcess i g.signo
          let y ← lookUpAction g x
          match y.effectiveDisposition g.signo with
          | .handle => do
          | .ignore => loop regs
          | .kill => exitGroup i (.killed g.signo)
          | .stop => do
        match ← (if takeAll then checkTimer g else pure (x.checked g)) with
        | none => loop regs
        | some info => do
      (if signo == SIGSEGV then setHandler SIGSEGV SIG_DFL x else x)
      (← get).deliveryFuel
      loop regs
      match x.nextSignal i (x.deliverable i takeAll) with
      waitWhileStopped i
      | none => restoreMaskThen i (regs none) (loop fun _ => regs none)
      | some g => do
    (regs : Resume) : (left : Nat) → M UserRegs
    chance .signalStolen
    code != ERESTARTNOINTR && !(code == ERESTARTSYS && has a.flags SA_RESTART)
    deliverLoop i trap (takeAll := false) (fun r => restoreMaskAndReturn i (r none)) rest
    else
    else loseFrame i g.signo u)
    exitOrDeliver i { u with gpr := u.gpr.set .rax result } waited x
    forceSignal i SIGSEGV SI_KERNEL 0#256
    halting := x.halting.filter (· != i), stopped := x.stopped || (holds && x.halting.contains i) }
    if handler.any fails then { u with gpr := u.gpr.set .rax (negErrno EINTR) } else again
    if takeAll && x.stopped then
    let loop := fun r => deliverLoop i trap takeAll after r left
    let take := dequeueForDelivery i takeAll
    let x ← (if takeAll then getModifyState take else takeAtOnce i (·.deliverable i false) take)
    M UserRegs := do
    more
    refreshRseq i x
    refreshRseq i x
    restoreMaskThen i (regs none) (deliverSignal i (regs none))
    return !(← chance .signalUnnoticed)
    setHandler g.signo SIG_DFL x
    void (unlessGroupExit i)
    { t with blocked := t.savedMask.getD t.blocked, savedMask := none
    { x with spuriouslyWoken := x.spuriouslyWoken.filter (· != i) }
  [ERESTARTSYS, ERESTARTNOINTR, ERESTARTNOHAND].contains code
  block fun x => x.dying || !x.halting.contains i
  changeMask i (fun t =>
  clobberOnReturn u
  deliverLoop i trap (takeAll := true) last regs ((← get).deliveryFuel + (← choose .retries))
  deliverOrLeave i x fun handler =>
  drain
  drain
  else
  else deliver i [] regs
  else exitLeaving i u
  else exitToUser i u
  else if (x.task i).sigpending || x.mustDeliver i then deliverSignal i u
  else if takeAll then x.unblocked i
  else if x.signalPending i then exitLeaving i u
  else if x.spuriouslyWoken.contains i then restoreMaskThen i u (deliverSignal i u)
  else pure false
  else pure false
  else x
  else x.unblocked i &&& ~~~sigset ((x.pending.map (·.signo)).filter idle)
  exitToUser i u
  forM (nameWoken i x) (x.pending.filter fun g => g.processDirected && (x.recipients g).contains i)
  if !x.dying && (x.signalPending i || x.spuriouslyWoken.contains i) then
  if (timerOf g).isSome then getModifyState (spendHandler g) else pure x
  if (x.task i).blocked == mask && (x.nextSignal i (x.unblocked i)).isSome && !x.mustDeliver i then
  if (x.task i).savedMask.any (· != (x.task i).blocked) || x.mustDeliver i then
  if (x.task i).sigpending && restarts then handleRestart i u code
  if (x.task i).sigpending && waited then deliverOrLeave i x fun _ => u
  if (← leavesSignals i x) && !(x.task i).recounted then
  if takeAll && x.stopped then join x else if halts then join taken else taken
  if x.disposition g.signo == .handle && has (x.actions.get g.signo).flags SA_RESETHAND then
  if x.dying then 0#64
  if x.spuriouslyWoken.contains i && !x.mustDeliver i then chance .signalStolen else pure false
  let again := rewindSyscall u code
  let code := errnoOf result
  let fails := fun (a : Sigaction) =>
  let fill := when (result == 0#64 && t.rseq != 0#64) (updateRseqCpu i x t.rseq t.rseqLen)
  let frame := [x.sigframeRoom i a (u.gpr.get .rsp)]
  let halts := next.any (x.effectiveDisposition ·.signo == .stop)
  let holds := !(← chance .orphaned) || signo == SIGSTOP
  let idle := fun signo => [Disposition.ignore, .stop].contains (x.effectiveDisposition signo)
  let join := fun (y : State) => { y with halting := i :: y.halting, stopped := y.stopped || stops }
  let keep := setRestart i (.again (u.gpr.get .rax) (syscallArgs u))
  let last := fun rest => do
  let late ← chance .notMigrated
  let next := x.nextSignal i set
  let number := if code == ERESTART_RESTARTBLOCK then timed else u.gpr.get .rax
  let restarts := asksToRepeat code || (code == ERESTART_RESTARTBLOCK && timedWait u)
  let room ← findsRoom i a (u.gpr.get .rsp)
  let set := x.deliverable i takeAll
  let stops := next.any (·.signo == SIGSTOP)
  let t := x.task i
  let taken := untimed.toList.foldr spendHandler (dequeueSignal i set x)
  let timed := Bits.ofNat 64 Sysno.restart_syscall.number
  let untimed := next.filter (timerOf · == none)
  let v ← (if room then fillingFreed x.mm frame (fun _ => frame) (setupSigframe i a g trap u)
  let v ← syscallReturn i u result
  let waited := !Sysno.among [.kill, .rt_sigqueueinfo, .rt_sigprocmask] (callNumber u)
  let x ← get
  let x ← get
  let x ← get
  let x ← get
  let x ← get
  let x ← get
  let x ← get
  let x ← getModifyState (restoreSavedMask i)
  let x ← getModifyState fun y => if code == ERESTART_RESTARTBLOCK then keep y else y
  let x ← unlessGroupExit i
  match x.groupExit with
  modifyState (restoreSavedMask i)
  modifyState fun x =>
  modifyState fun x => { x with
  notify .halted
  pure u
  pure v
  pure v
  refreshRseq i x
  refreshRseq i x
  refreshRseq i x
  refreshRseq i x
  request (.unpin (!disjointFrom (x.task i).rseq rseqAreaBytes ·))
  returnLive i u x
  Sysno.among [.poll, .nanosleep, .futex, .clock_nanosleep] (callNumber u)
  updateTask i fun t => { t with restartBlock := r }
  when (!late) fill
  when (← looksForSignals i) (modifyState (setSigpending i))
  when late fill
  { u with rip := u.rip - 2#64, gpr := u.gpr.set .rax number }
  | .succ left => do
  | .zero => after regs
  | none => pure x
  | some status => exitThread i status
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## After a call -/
/-! ## Taking signals -/
/-! The way back to user code: a call gets its result or starts again, signals are taken, and the
/-- A call that was cut short starts again, or fails with EINTR if `code` and the first handler say
/-- A handler may be for one use. -/
/-- A lost frame brings SEGV. If it was for SEGV, that handler is dropped. -/
/-- A thread that may have been woken for nothing may leave what other threads can take. -/
/-- After `rseq`, Linux fills a new area before or after it takes the signals that it finds. -/
/-- Each turn takes a signal or, only if `takeAll`, waits out a stop. Later frames pile up on the
/-- If the mask changes or a signal has come for this thread, `more` takes what is due. -/
/-- Join a stop if `takeAll`, or take the next signal. Taking STOP stops the process at once. -/
/-- More signals may come. If they use up the turns, the thread gets last turns, enough for what is
/-- Return to user code. -/
/-- Return without taking what is due, and name a thread that was woken for it. -/
/-- Signals that came after the thread took one may be left, unless the handler changes the mask. -/
/-- Step back over SYSCALL (two bytes), to repeat the call or to make `restart_syscall`. -/
/-- Take a due signal, or return. A thread that was woken may leave it to others if it `waited`.
/-- The call starts again or gets its result. A signal may come after Linux has looked for signals,
/-- The registers to go on with, given the first handler. -/
/-- The results that ask to repeat any call. -/
/-- The signals to take now: none if the thread is to end. Without `takeAll`, those that stop or are
/-- The state that gives the action for a signal taken in `x`. For a timer Linux reads the action
/-- The thread ends if the process is dying. Otherwise the result is the state. -/
/-- The thread has taken a signal that stops. Nothing stops if CONT has emptied `halting` meanwhile.
/-- The waits that `restart_syscall` repeats. -/
/-- This also clears the marks of having been woken. -/
/-- Turns enough for what is pending: each signal may bring SEGV or a stop. -/
/-- Wait for the next CONT. Linux may still have to update the `rseq` area. -/
/-- Whether a thread that lives on finds a cause to look for signals. -/
@[expose] public section
A thread that returns is no longer `spuriouslyWoken`. -/
abbrev asksToRepeat (code : Errno) : Bool :=
abbrev Resume := Option Sigaction → UserRegs
def clobberOnReturn (u : UserRegs) : M UserRegs := do pure (clobber u (← anyBits 896))
def deliver (i : Nat) (trap : Overlay) (regs : Resume) : M UserRegs := do
def deliverLoop (i : Nat) (trap : Overlay) (takeAll : Bool) (after : Resume → M UserRegs)
def deliverOrLeave (i : Nat) (x : State) (regs : Resume) : M UserRegs := do
def deliverSignal (i : Nat) (u : UserRegs) : M UserRegs := deliver i [] fun _ => u
def dequeueForDelivery (i : Nat) (takeAll : Bool) (x : State) : State :=
def exitLeaving (i : Nat) (u : UserRegs) : M UserRegs := do
def exitOrDeliver (i : Nat) (u : UserRegs) (waited : Bool) (x : State) : M UserRegs :=
def exitToUser (i : Nat) (u : UserRegs) : M UserRegs := do returnLive i u (← unlessGroupExit i)
def handleRestart (i : Nat) (u : UserRegs) (code : Errno) : M UserRegs := do
def leavesAfterTaking (i : Nat) (mask : U64) : M Bool := do
def leavesSignals (i : Nat) (x : State) : M Bool :=
def looksForSignals (i : Nat) : M Bool := do
def lookUpAction (g : SigInfo) (x : State) : M State :=
def loseFrame (i : Nat) (signo : Signo) (u : UserRegs) : M UserRegs := do
def restoreMaskAndReturn (i : Nat) (u : UserRegs) : M UserRegs := do
def restoreMaskThen (i : Nat) (u : UserRegs) (more : M UserRegs) : M UserRegs := do
def restoreSavedMask (i : Nat) (x : State) : State :=
def returnLive (i : Nat) (u : UserRegs) (x : State) : M UserRegs := do
def rewindSyscall (u : UserRegs) (code : Errno) : UserRegs :=
def rseqReturn (i : Nat) (u : UserRegs) (result : U64) : M UserRegs := do
def setRestart (i : Nat) (r : Restart) : State → State :=
def spendHandler (g : SigInfo) (x : State) : State :=
def startHandler (i : Nat) (a : Sigaction) (g : SigInfo) (trap : Overlay) (u : UserRegs) :
def State.deliverable (x : State) (i : Nat) (takeAll : Bool) : U64 :=
def State.deliveryFuel (x : State) : Nat := 2 * x.pending.length + 2
def stopProcess (i : Nat) (signo : Signo) : M Unit := do
def syscallReturn (i : Nat) (u : UserRegs) (result : U64) : M UserRegs := do
def timedWait (u : UserRegs) : Bool :=
def unlessGroupExit (i : Nat) : M State := do
def waitWhileStopped (i : Nat) : M Unit := do
during work left for the way back. Linux then updates the `rseq` area first. -/
end X86.User.Linux
first. `after` runs when the turns are used up. -/
ignored stay pending. -/
later. -/
module
namespace X86.User.Linux
Only STOP stops an orphaned group. -/
public import X86User.Linux.Exit
public import X86User.Linux.Rseq
public import X86User.Linux.Signal.Frame
public import X86User.Machine.Entry
so. -/
then pending. -/
thread resumes or ends. -/






































             sigpending := due, recounted := due }
      && !(x.unkillable && unblockable.contains g.signo)
      else if [EINVAL, EFAULT].contains error then restoreSavedMask i else back)
      fail EINVAL
      failIf (isQueueable g && g.code != some SI_USER) EAGAIN
      if info.isSome then pure info else takeLive i set awaited left
      if ← early then last false else last (← waitWithTimeout ⟨false, false, time⟩ ready)
      last false
      let info ← checkTimer g
      notify .queueFull
      postAndReport i { g with code := none, fields := 0#256, queued := none }
      probeReadable A new
      savedMask := none, recounted := t.savedMask.any (· != t.blocked) }
      when (!(← early)) (block ready)
    (dequeueSignal i (x.nextWaited i set) x)
    (fun id h => { h with fields := h.fields.splice 32 (Bits.ofNat 32 id) }) g
    (world : M U64) : M U64 := do
    copyOutSigaction signo old (← changeAction signo fun x => x)
    copyOutSigaction signo old x
    dequeueWaited i set 0#64 a (fail (if late then EAGAIN else EINTR))
    dequeueWaited i set set a do
    drain
    else dequeueWaited i set set a do
    else postAndReport i g
    failIf (!valid || unblockable.contains signo) EINVAL
    failIf (!valid) EINVAL
    failIfSome (s.errno wanted sp (← getModifyState (setAltStack i wanted sp)).tileGrant)
    g.target == (x.task i).tid && x.keepsSignal g && !sigismember (x.task i).blocked g.signo
    if time.all (· == 0#8) then last true
    if ← chance .fails then
    let bytes ← copyFromUser new 32
    let bytes ← copyFromUser pair 16
    let due := (x.nextSignal i (t.blocked &&& ~~~set)).isSome
    let set := u64At (← copyFromUser new 8) 0
    let time ← pinTimespec limit
    let wanted := AltStack.read (← copyFromUser new 24)
    let x ← changeAction signo (setAction signo bytes)
    let x ← getModifyState (takeWaited i set awaited)
    let x ← takeAtOnce i (·.nextWaited i set) (takeWaited i set awaited)
    M U64 := do
    match x.nextSignal i (x.nextWaited i set) with
    modifyState (changeMask i (·.setBlocked (newMask how mask set)))
    modifyState (if [EINTR, ERESTARTNOHAND].contains error then setSigpending i
    notify (.sigaction signo bytes)
    notify (.sigprocmask how set)
    pure ((x.nextSignal i (x.nextWaited i set)).bind x.checked)
    pure (Bits.ofNat 64 g.signo)
    putUnlessNull a (siginfoBytes g)
    returnZero (sendSignal i (x.signed i (← selfSigInfo target (shared := true) signo SI_USER)))
    sigset ((x.pending.filter (isFor (x.task i).tid)).map (·.signo)) &&& (x.task i).blocked
    when (limit != 0#64) (void (peek ⟨limit, 16, .read⟩))
    when (SIG_SETMASK <ᵇ how) do
    when (size != 8#64 && limit != 0#64) (void (pinRead limit 16))
    when (size == 8#64) (void (pinRead set 8))
    when (x.hasTarget g) drain
    withMaskAt i limit (u64At bytes 0) (u64At bytes 8) wait
    withTemporaryMask i (← readSigset set size) wait
    { t with blocked := blockable set, savedMask := some t.blocked
    { t.setBlocked (t.savedMask.getD 0#64) with
    | none => pure none
    | some g => do
    || (code == SI_KERNEL && !unblockable.contains signo)
    ||| flagIf s.autoDisarm SS_AUTODISARM
    ||| SA_RESTART ||| SA_NODEFER ||| SA_RESETHAND
    ⟨thread, shared, signo, some (word 2), Bits.ofBytes 256 (bytes.drop 16), some (word 1, word 3)⟩
    ⟨u64At bytes 0, u64At bytes 8 &&& knownFlags, u64At bytes 16, blockable (u64At bytes 24)⟩
  (((x.task i).attrs.lookup (.realId .user)).getD []).foldr
  [SI_QUEUE, SI_MESGQ, SI_ASYNCIO, SI_SIGIO, SI_DETHREAD, SI_ASYNCNL]
  checkThreadIds process thread
  code.toNat ≤ᵇ last || code == SI_TKILL
  copyToUser set (held.toBytes.take size.toNat)
  demand (!((← get).task i).hasTiles)
  demand (queueCodes.contains (word 2) || isOwnCode signo (word 2))
  else
  else
  else
  else
  else
  else world
  else world
  exitOrDeliver i v (waited := false) (← get)
  failIf (!((← chance .zombieFound) && x.lastMasks.any (·.1 == id))) ESRCH
  failIf (8 <ᵇ size.toNat) EINVAL
  failIf ([process, thread].any fun id => id == 0#64 || id.bit 31) EINVAL
  failIf (frozen x) EINVAL
  failIf (isOwnCode signo (word 2) && thread != (x.task i).tid) EPERM
  failIf (SIGRTMAX <ᵇ g.signo) EINVAL
  failIf (size != 8#64) EINVAL
  failIf (size != 8#64) EINVAL
  failIf (size != 8#64) EINVAL
  failInterrupted i ERESTARTNOHAND
  if !validSigno g.signo then postAndReport i g
  if how == SIG_BLOCK then mask ||| set else if how == SIG_UNBLOCK then mask &&& ~~~set else set
  if limit == 0#64 then
  if new == 0#64 then
  if own then returnZero (sendSignal i g) else world
  if own x then returnZero (sendSignal i (x.signed i (← selfSigInfo thread false signo SI_TKILL)))
  if pair == 0#64 then wait
  if set == 0#64 then wait
  if target == x.pid || x.hasTid target then
  if y.disposition signo == .ignore then flushSignals [signo] y else y
  let a : Sigaction :=
  let a := x.actions.get signo
  let back := changeMask i fun t =>
  let bytes ← copyFromUser a 48
  let early := boundedChance i .rt_sigtimedwait .spuriousWake
  let flags := flagIf (s.inUse sp) SS_ONSTACK ||| flagIf (s.size == 0#64) SS_DISABLE
  let frozen := fun (x : State) => has (x.actions.get signo).flags SA_IMMUTABLE
  let g : SigInfo :=
  let held :=
  let last := ([(SIGSYS, 2), (SIGBUS, 5), (SIGFPE, FPE_FLTINV.toNat)].lookup signo).getD 6
  let last := fun (late : Bool) =>
  let mask := ((← get).task i).blocked
  let own := process == x.pid || (shared && x.hasTid process)
  let ready := fun (x : State) => x.signalPending i || (x.nextSignal i set).isSome
  let result ← onFail c fun error =>
  let s := ((← get).task i).altStack
  let set := blockable wanted
  let set ← copyFromUser a 8
  let swap := fun (x : State) (t : KernelTask) =>
  let turns := (← get).pending.length + 1 + (← choose .retries)
  let v ← restoreSigframe i u
  let valid := validSigno signo
  let waits := if (x.nextSignal i set).isSome then 0#64 else awaited
  let wakes := fun (x : State) =>
  let word := fun n => Bits.ofBytes 32 (bytes.drop (4 * n))
  let x ← get
  let x ← get
  let x ← get
  let x ← get
  let x ← get
  let x ← getModifyState fun y => if frozen y then y else f y
  let x ← postInternal i g
  let y := forgetIfDeclined { x with actions := x.actions.set signo a }
  match ← takeLive i set awaited turns with
  modifyState back
  modifyState fun x => changeMask i (swap x) x
  notify (.sigtimedwait set)
  notify .sigpending
  pure (u64At set 0)
  pure result
  pure x
  putUnlessNull old ([a.handler, a.flags, a.restorer, a.mask].flatMap Bits.toBytes)
  putUnlessNull old ([s.base, flags.zext 64, s.size].flatMap Bits.toBytes)
  putUnlessNull old mask.toBytes
  SA_NOCLDSTOP ||| SA_NOCLDWAIT ||| SA_SIGINFO ||| SA_EXPOSE_TAGBITS ||| SA_RESTORER ||| SA_ONSTACK
  unpinReads
  updateTask i (fun t => { t with sigwaitSet := waits, sigpending := false })
  when (!(← wakesSpuriously i)) (block (·.signalPending i))
  when (!shared) (checkThreadIds process thread)
  when (!x.hasTarget g) (targetExited x g.target)
  when (a != 0#64) do demand (queueCodes.contains (Bits.ofBytes 32 (← pinRead (a + 8#64) 4)))
  when (new != 0#64) do
  when (new != 0#64) do
  when (wakes x) (modifyState (setSigpending i))
  world
  | .succ left => do
  | .zero => do
  | none => otherwise
  | some g => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Sending -/
/-! ## Waiting -/
/-! The calls about signals. Those that let a program notice one show as notices. -/
/-- `pair` is null, or holds the address and the size of the mask. -/
/-- `tkill` or `tgkill`. The world sends it unless the call names the `own` process. -/
/-- A signal that the mask lets in is noticed at once. The mask outlasts a call that is cut short,
/-- A wait under the mask at `set`, unless that is null. Linux reads the time limit first. A bad
/-- Calls that send to one thread refuse numbers below one. -/
/-- Codes that a thread may send only to itself. Linux knows positive ones at least up to `last`. -/
/-- Linux reads the set before it looks at `how`, so a bad one probes the address. -/
/-- Null stands for no buffer. -/
/-- Number zero sends nothing. If the queue is full, the call fails or the details are lost. -/
/-- Only a thread that has ended may still be found. -/
/-- Report a signal in `set` that is not stale, or run `otherwise`. -/
/-- Take a signal in `set`, or else wait for those in `awaited`. An earlier wake no longer
/-- Take signals until one is not stale. The last turn is one step. -/
/-- The caller gives the details. The code must be one of those above. -/
/-- The caller is woken for a signal that names it and that it does not block. -/
/-- The details at `a`, if any, must have one of `queueCodes`. -/
/-- The result is the old state. An action that a filter froze can be neither changed nor read. -/
/-- The sender is the real user of thread `i`, if that is known. -/
/-- The wait may end for no reason, but not every time. -/
/-- The world delivers to other processes and to groups. -/
/-- Unknown flags are dropped. So are pending signals now ignored, and declined children. -/
/-- Wait for a signal. If it is gone, the call starts again. -/
@[expose] public section
def changeAction (signo : Signo) (f : State → State) : M State := do
def checkThreadIds (process thread : U64) : M Unit :=
def copyOutSigaction (signo : Signo) (old : U64) (x : State) : M Unit :=
def dequeueWaited (i : Nat) (set awaited a : U64) (otherwise : M U64) : M U64 := do
def isOwnCode (signo : Signo) (code : Bits 32) : Bool :=
def kill (i : Nat) (target : U64) (signo : Signo) (world : M U64) : M U64 := do
def knownFlags : U64 :=
def newMask (how : Nat) (mask set : U64) : U64 :=
def pause (i : Nat) : M U64 := do
def pidfdSendSignal (a : U64) (world : M U64) : M U64 := do
def postAndReport (i : Nat) (g : SigInfo) : M Unit := do
def pselect (i : Nat) (limit pair : U64) (wait : M U64) : M U64 := do
def putUnlessNull (a : U64) (bytes : List Byte) : M Unit := when (a != 0#64) (copyToUser a bytes)
def queueCodes : List (Bits 32) :=
def readSigset (a size : U64) : M U64 := do
def sendSignal (i : Nat) (g : SigInfo) : M Unit := do
def setAction (signo : Signo) (bytes : List Byte) (x : State) : State :=
def sigaction (signo : Signo) (new old size : U64) : M Unit := do
def sigaltstack (i : Nat) (sp new old : U64) : M Unit := do
def sigpending (i : Nat) (set size : U64) : M Unit := do
def sigprocmask (A : Allocator) (i how : Nat) (new old size : U64) : M Unit := do
def sigqueue (i : Nat) (process thread : U64) (shared : Bool) (signo : Signo) (a : U64)
def sigreturn (i : Nat) (u : UserRegs) : M UserRegs := do
def sigtimedwait (i : Nat) (a limit wanted : U64) : M U64 := do
def State.signed (x : State) (i : Nat) (g : SigInfo) : SigInfo :=
def takeLive (i : Nat) (set awaited : U64) : (left : Nat) → M (Option SigInfo)
def takeWaited (i : Nat) (set awaited : U64) (x : State) : State :=
def targetExited (x : State) (id : U64) : M Unit := do
def tkill (i : Nat) (own : State → Bool) (process thread : U64) (signo : Signo) (world : M U64) :
def withMaskAt (i : Nat) (limit set size : U64) (wait : M U64) : M U64 := do
def withTemporaryMask (i : Nat) (set : U64) (c : M U64) : M U64 := do
end X86.User.Linux
ends the wait. -/
module
namespace X86.User.Linux
pointer to the mask is undefined. -/
public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Touch
public import X86User.Linux.Return
until its signal is taken. A bad argument may be found before the mask is set. -/

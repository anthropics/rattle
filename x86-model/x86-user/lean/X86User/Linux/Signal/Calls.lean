-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Touch
public import X86User.Linux.Return

/-! The calls about signals. Those that let a program notice one show as notices. -/

@[expose] public section
namespace X86.User.Linux

/-- Null stands for no buffer. -/
def putUnlessNull (a : U64) (bytes : List Byte) : M Unit := when (a != 0#64) (copyToUser a bytes)

def readSigset (a size : U64) : M U64 := do
  failIf (size != 8#64) EINVAL
  let set ← copyFromUser a 8
  unpinReads
  pure (u64At set 0)

def knownFlags : U64 :=
  SA_NOCLDSTOP ||| SA_NOCLDWAIT ||| SA_SIGINFO ||| SA_EXPOSE_TAGBITS ||| SA_RESTORER ||| SA_ONSTACK
    ||| SA_RESTART ||| SA_NODEFER ||| SA_RESETHAND

/-- Unknown flags are dropped. So are pending signals now ignored, and declined children. -/
def setAction (signo : Signo) (bytes : List Byte) (x : State) : State :=
  let a : Sigaction :=
    ⟨u64At bytes 0, u64At bytes 8 &&& knownFlags, u64At bytes 16, blockable (u64At bytes 24)⟩
  let y := forgetIfDeclined { x with actions := x.actions.set signo a }
  if y.disposition signo == .ignore then flushSignals [signo] y else y

/-- The result is the old state. An action that a filter froze can be neither changed nor read. -/
def changeAction (signo : Signo) (f : State → State) : M State := do
  let frozen := fun (x : State) => has (x.actions.get signo).flags SA_IMMUTABLE
  let x ← getModifyState fun y => if frozen y then y else f y
  failIf (frozen x) EINVAL
  pure x

def copyOutSigaction (signo : Signo) (old : U64) (x : State) : M Unit :=
  let a := x.actions.get signo
  putUnlessNull old ([a.handler, a.flags, a.restorer, a.mask].flatMap Bits.toBytes)

def sigaction (signo : Signo) (new old size : U64) : M Unit := do
  let valid := validSigno signo
  failIf (size != 8#64) EINVAL
  if new == 0#64 then
    failIf (!valid) EINVAL
    copyOutSigaction signo old (← changeAction signo fun x => x)
  else
    let bytes ← copyFromUser new 32
    failIf (!valid || unblockable.contains signo) EINVAL
    drain
    let x ← changeAction signo (setAction signo bytes)
    notify (.sigaction signo bytes)
    copyOutSigaction signo old x

def newMask (how : Nat) (mask set : U64) : U64 :=
  if how == SIG_BLOCK then mask ||| set else if how == SIG_UNBLOCK then mask &&& ~~~set else set

/-- Linux reads the set before it looks at `how`, so a bad one probes the address. -/
def sigprocmask (A : Allocator) (i how : Nat) (new old size : U64) : M Unit := do
  let mask := ((← get).task i).blocked
  failIf (size != 8#64) EINVAL
  when (new != 0#64) do
    when (SIG_SETMASK <ᵇ how) do
      probeReadable A new
      fail EINVAL
    let set := u64At (← copyFromUser new 8) 0
    modifyState (changeMask i (·.setBlocked (newMask how mask set)))
    notify (.sigprocmask how set)
  putUnlessNull old mask.toBytes

def sigpending (i : Nat) (set size : U64) : M Unit := do
  let x ← get
  let held :=
    sigset ((x.pending.filter (isFor (x.task i).tid)).map (·.signo)) &&& (x.task i).blocked
  failIf (8 <ᵇ size.toNat) EINVAL
  notify .sigpending
  copyToUser set (held.toBytes.take size.toNat)

def sigaltstack (i : Nat) (sp new old : U64) : M Unit := do
  let s := ((← get).task i).altStack
  let flags := flagIf (s.inUse sp) SS_ONSTACK ||| flagIf (s.size == 0#64) SS_DISABLE
    ||| flagIf s.autoDisarm SS_AUTODISARM
  when (new != 0#64) do
    let wanted := AltStack.read (← copyFromUser new 24)
    failIfSome (s.errno wanted sp (← getModifyState (setAltStack i wanted sp)).tileGrant)
  putUnlessNull old ([s.base, flags.zext 64, s.size].flatMap Bits.toBytes)

def sigreturn (i : Nat) (u : UserRegs) : M UserRegs := do
  demand (!((← get).task i).hasTiles)
  let v ← restoreSigframe i u
  exitOrDeliver i v (waited := false) (← get)

/-! ## Sending -/

/-- Only a thread that has ended may still be found. -/
def targetExited (x : State) (id : U64) : M Unit := do
  failIf (!((← chance .zombieFound) && x.lastMasks.any (·.1 == id))) ESRCH

/-- The caller is woken for a signal that names it and that it does not block. -/
def postAndReport (i : Nat) (g : SigInfo) : M Unit := do
  let wakes := fun (x : State) =>
    g.target == (x.task i).tid && x.keepsSignal g && !sigismember (x.task i).blocked g.signo
      && !(x.unkillable && unblockable.contains g.signo)
  let x ← postInternal i g
  when (wakes x) (modifyState (setSigpending i))
  when (!x.hasTarget g) (targetExited x g.target)
  failIf (SIGRTMAX <ᵇ g.signo) EINVAL

/-- Number zero sends nothing. If the queue is full, the call fails or the details are lost. -/
def sendSignal (i : Nat) (g : SigInfo) : M Unit := do
  let x ← get
  if !validSigno g.signo then postAndReport i g
  else
    when (x.hasTarget g) drain
    if ← chance .fails then
      notify .queueFull
      failIf (isQueueable g && g.code != some SI_USER) EAGAIN
      postAndReport i { g with code := none, fields := 0#256, queued := none }
    else postAndReport i g

/-- The sender is the real user of thread `i`, if that is known. -/
def State.signed (x : State) (i : Nat) (g : SigInfo) : SigInfo :=
  (((x.task i).attrs.lookup (.realId .user)).getD []).foldr
    (fun id h => { h with fields := h.fields.splice 32 (Bits.ofNat 32 id) }) g

/-- The world delivers to other processes and to groups. -/
def kill (i : Nat) (target : U64) (signo : Signo) (world : M U64) : M U64 := do
  let x ← get
  if target == x.pid || x.hasTid target then

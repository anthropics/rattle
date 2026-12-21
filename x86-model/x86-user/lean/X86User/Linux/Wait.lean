






































          || (!c.inModel && c.status.all (·.nextProgram.isSome))
        else has w.options (WUNTRACED ||| WCONTINUED)
      && event.all (·.fits w.options)
      (w.allows used)
      .found (Bits.ofNat 64 (field 3)) (some event)
      onWaiters (·.filter (· != i)) (forgetChildren (fun c => !c.inModel && w.mayCollect c y) x)
      || if event.isEnd then !c.inModel && c.status.all (·.shownBy event)
    && (kind == P_ALL || !id.bit 31) && (kind != P_PID || id != 0#64) then none
    && (w.target == .all || w.target == .process c.pid)
    && has options (WEXITED ||| WUNTRACED ||| WCONTINUED) && kind ≤ᵇ P_PIDFD
    ((w.outcome mayFault a).filter fun y => known.all (w.agrees · y)).map fun y =>
    (ChildEvent.ofCode (Bits.ofNat 32 (field 2)) (field 5)).map fun event =>
    (CLD_CONTINUED, .continued)].lookup code
    (CLD_DUMPED, .killed status true), (CLD_TRAPPED, .trapped), (CLD_STOPPED, .stopped),
    (if w.call == .wait4 then w.readStatus a.result told else w.readInfo a.result told).filter
    (w : WaitCall) : Option State :=
    ++ if has w.options WNOHANG then [0#64] else negErrno ERESTARTSYS :: byFd EAGAIN
    admitIf (mayFault || [w.output, w.usage].contains ·) .fault .hidden
    c.pid != child
    some ⟨.wait4, .ofWait4 id, options ||| WEXITED, room, usage, wait4Error id options⟩
    some ⟨.waitid, .ofWaitid kind.toNat id, options, room, usage, waitidError kind.toNat id options⟩
    w.usage.filledBy used && isTaskId child && w.target.mayFind child
  (output usage : Arg)
  /-- A stop that is, or may be, for a tracer. -/
  /-- The error for bad arguments. -/
  /-- The process behind a descriptor, which is not known here. -/
  /-- The reply does not show whether or which. -/
  /-- Zero is the group of the caller. -/
  [(CLD_EXITED, .exited status), (CLD_KILLED, .killed status false),
  call : Sysno
  deriving DecidableEq
  else
  else
  else admitIf (w.output.filledBy ·) told (.found result ((fdsIn told).head?.map .ofStatus))
  else if (waitidFields told).all (· == 0) then admitIf w.idleResults.contains result .nothing
  else if id == 0#64 then .group id else .process id
  else if id == 0x80000000#64 then some ESRCH else none
  else if id.bit 31 then .group (0x100000000#64 - id)
  else if kind == P_PGID then .group id else .pidfd
  else if kind == P_PID then .process id
  else if result == 0#64 && field 0 == SIGCHLD && field 1 == 0 then
  else if result == 0#64 && told.isEmpty then some .hidden
  else if w.refused.any (a.result != negErrno ·) then none
  else if word % 256 == 0 then .exited (word / 256)
  else if word % 256 == 0x7F then .trapped
  else if word <ᵇ 128 then .killed word false else .killed (word - 128) true
  else none
  else some EINVAL
  has w.options WEXITED && !has w.options WNOTHREAD && (has w.options WALL || !has w.options WCLONE)
  if !hasFlags options 0#64 waitOptions then some EINVAL
  if !w.output.filledBy told then none
  if a.result == negErrno ECHILD && known.any w.covers then none
  if a.result == negErrno EFAULT then
  if hasFlags options 0#64 (waitOptions ||| WEXITED ||| WNOWAIT)
  if id == 0xFFFFFFFF#64 then .all
  if kind == P_ALL then .all
  if w.idleResults.contains result then admitIf (·.isEmpty) told .nothing
  if word == 0xFFFF then .continued
  let byFd := fun error => if w.target == .pidfd then [negErrno error] else []
  let field := fun k => (waitidFields told).getD k 0
  let known := x.childrenSince i start
  let mayFault := far || buffers.any fun a => start.mayGrowTo (pageOf a)
  let start ← getModifyState fun x => onWaiters (i :: ·) (expose i x)
  let told := if w.output.isOutput then a.outputs.headD [] else []
  let used := if w.usage.isOutput then a.outputs.getLast?.getD [] else []
  negErrno (w.refused.getD ECHILD) :: byFd EBADF
  options : U64
  refused : Option Errno
  target : WaitTarget
  waitFor i (!(← get).isUserAddress (info + 127#64)) [info, usage] world
  world.interpret fun q => onReply (fun a x => (waitAsked q).bind (endWait i mayFault start a x)) q
  { x with family := { x.family with waiters := f x.family.waiters } }
  | .continued => has options WCONTINUED
  | .exited _ | .killed _ _ => true
  | .exited code => has options WEXITED && code <ᵇ 256
  | .exited code, .exited shown => code.toNat == shown
  | .found child (some event) =>
  | .found child event =>
  | .found child event => !has w.options WNOWAIT && c.pid == child && event.all (·.isEnd)
  | .found child none => c.pid != child || !c.inModel || has w.options (WUNTRACED ||| WCONTINUED)
  | .hidden => !has w.options WNOWAIT && w.target.mayFind c.pid
  | .hidden => w.usage.filledBy used || (has w.options WNOHANG && used.isEmpty)
  | .killed signo dumped => has options WEXITED && validSigno signo && (!dumped || dumpsCore signo)
  | .killed signo, .killed shown _ => signo == shown
  | .nothing => false
  | .nothing => used.isEmpty
  | .output _ => true
  | .output size => bytes.length == size
  | .process named => named == id
  | .receive q _ _ => WaitCall.ofRequest q
  | .replaced _, _ => true
  | .stopped => has options WUNTRACED
  | .syscall .wait4 [.value id, room, .value options, usage] _ =>
  | .syscall .waitid [.value kind, .value id, room, .value options, usage] _ =>
  | .trapped => true
  | _ => false
  | _ => false
  | _ => none
  | _ => none
  | _ => true
  | _ => true
  | _, _ => false
  | all
  | arg => arg != .fault
  | continued
  | exited (code : Nat)
  | found (child : U64) (event : Option ChildEvent)
  | group (id : U64)
  | hidden
  | killed (signo : Signo) (dumped : Bool)
  | nothing
  | pidfd
  | process (id : U64)
  | stopped
  | trapped
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Replies -/
/-! ## Requests -/
/-! ## The calls -/
/-! `wait4` and `waitid`. The world replies, as Linux could. -/
/-- `wait4` stores a status only if it finds a child. -/
/-- `waitid` stores zeros if it finds no child. -/
/-- A buffer is full, or there is none. -/
/-- A program outside the model ends in any way. -/
/-- An end is reported after it, and as it was. The model has no tracing, so stops must be asked
/-- As a 32-bit number, -1 is any child, and other negative ones name a group. -/
/-- EFAULT may also come if `far`, or as the stack may fail to grow to a buffer. -/
/-- Linux may test all 128 bytes for a user address. -/
/-- None if Linux gives no such reply. -/
/-- The call surely has this child to wait for. -/
/-- The children that a wait is for. -/
/-- The results of a call that finds nothing. -/
/-- The signal, error, code, child, user and status, with a gap after the third. -/
/-- The use of resources comes whole with a child that is found. -/
@[expose] public section
def Arg.filledBy (bytes : List Byte) : Arg → Bool
def Arg.isOutput : Arg → Bool
def ChildEvent.fits (options : U64) : ChildEvent → Bool
def ChildEvent.isEnd : ChildEvent → Bool
def ChildEvent.ofCode (code : Bits 32) (status : Nat) : Option ChildEvent :=
def ChildEvent.ofStatus (word : Nat) : ChildEvent :=
def endWait (i : Nat) (mayFault : Bool) (start : State) (a : SyscallReply) (x : State)
def ExitStatus.shownBy : ExitStatus → ChildEvent → Bool
def onWaiters (f : List Nat → List Nat) (x : State) : State :=
def wait4Error (id options : U64) : Option Errno :=
def waitAsked : KernelReq interface State → Option WaitCall
def WaitCall.agrees (w : WaitCall) (c : KnownChild) : WaitOutcome → Bool
def WaitCall.allows (w : WaitCall) (used : List Byte) : WaitOutcome → Bool
def WaitCall.covers (w : WaitCall) (c : KnownChild) : Bool :=
def WaitCall.idleResults (w : WaitCall) : List U64 :=
def WaitCall.mayCollect (w : WaitCall) (c : KnownChild) : WaitOutcome → Bool
def WaitCall.ofRequest : Request → Option WaitCall
def WaitCall.outcome (w : WaitCall) (mayFault : Bool) (a : SyscallReply) : Option WaitOutcome :=
def WaitCall.readInfo (w : WaitCall) (result : U64) (told : List Byte) : Option WaitOutcome :=
def WaitCall.readStatus (w : WaitCall) (result : U64) (told : List Byte) : Option WaitOutcome :=
def waitFor (i : Nat) (far : Bool) (buffers : List U64) (world : M U64) : M U64 := do
def waitid (i : Nat) (info usage : U64) (world : M U64) : M U64 := do
def waitidError (kind : Nat) (id options : U64) : Option Errno :=
def waitidFields (bytes : List Byte) : List Nat := (fdsIn bytes).eraseIdx 3
def waitOptions : U64 := WNOHANG ||| WUNTRACED ||| WCONTINUED ||| WNOTHREAD ||| WALL ||| WCLONE
def WaitTarget.mayFind (id : U64) : WaitTarget → Bool
def WaitTarget.ofWait4 (id : U64) : WaitTarget :=
def WaitTarget.ofWaitid (kind : Nat) (id : U64) : WaitTarget :=
end X86.User.Linux
for. -/
inductive ChildEvent
inductive WaitOutcome
inductive WaitTarget
module
namespace X86.User.Linux
public import X86User.Linux.Children
public import X86User.Linux.External.Marshal
structure WaitCall where

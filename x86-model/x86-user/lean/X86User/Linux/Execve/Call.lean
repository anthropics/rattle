


































      && l.args.drop (l.args.length + 1 - passed.length) == passed.drop 1)
      keys.contains
      { t with thread := i, tid := x.pid, attrs := t.attrs.over (x.task i).attrs.afterExec }
      || y.auxv.contains (AT_EXECFD, Bits.ofNat 64 n)
      ≤ᵇ { l with auxv := [] }.argRoom
    && !keys.any loaderAuxKeys.contains && keys.length <ᵇ auxvEntries
    && (!name.isEmpty || has (more.getD 1 0#64) (Bits.ofNat 64 AT_EMPTY_PATH))
    && l.auxv.all fun y => y.1 != AT_SECURE || y.2.toNat ≤ᵇ 1
    && l.auxv.contains (AT_CLKTCK, 100#64) && l.minSigstackFits 512
    && max l.strings { l with args := passed }.strings + 8 * (passed ++ l.env).length
    ([Gpr.rdi, .r8].map fun g => Param.int.truncate (u.gpr.get g)))
    (fits : OrError Executable → Bool) : M Executable := do
    (if n <ᵇ 10 then [] else decimal (n / 10) places) ++ [Bits.ofNat 8 (48 + n % 10)]
    (sendExec i path args env more fits)
    (valid : OrError Executable → Bool) : M (Option (OrError Executable)) := do
    askWorld (.execve path args env more true) fits (·.dying)
    blocked := g.blocked, seccomp := (x.task i).seccomp, interpreter := .ofList g.interpreter
    demand (loadable (.ofList g.file) (x.nextLaunch i g))
    descriptors := g.descriptors, lowestFds := x.lowestFds
    else devFd ++ decimal dirfd.toNat 10 ++ if name.isEmpty then [] else slash :: name
    failIfFaults ⟨path, 8, .read⟩
    fdLimit := x.fdLimit.map (Bits.ofNat 64), refusals := x.refusals, keepsIds := x.keepsIds }
    firstThread := x.firstThread, parent := x.parent, family := x.family
    frames := { x.frames with nextFrame := x.nextFrame + new.nextFrame }
    if dirfd == AT_FDCWD || name.head? == some slash then name
    ignored := sigset ((List.range' 1 SIGRTMAX).filter ignores), fixedLayout := g.fixedLayout
    l.gets passed && l.hasRoomFor passed && l.usualAuxv
    let l := { x.nextLaunch i (next y) with stackLimit := x.stack.limit }
    let passed := if args.isEmpty then [[]] else args
    let stays := fun n => (x.fdState n != .free && (x.fdInfo n).cloexec != some true)
    match (← readPointer a seen) == 0#64 with
    mayFail (fail ENOMEM)
    modifyState (setSigpending i)
    OrError Executable → Bool
    otherSpaces := x.spacesLeft, rootStatus := x.rootStatus }
    pending := (x.pending.filter (timerOf · == none)).map fun g => { g with target := x.pid }
    pid := x.pid, isRoot := x.isRoot, groupExit := x.groupExit.filter (·.nextProgram.isNone)
    request (I := interface) (.exec g .execDone)
    s.threads.get 0 = .ready y.regs ∧
    spuriouslyWoken := [i], unkillable := x.unkillable, unshared := x.unshared
    stackLimit := if capped then STK_LIM else x.stack.limit, auxv := g.auxv
    tasks := new.tasks.map fun t =>
    threads := x.threads
    updateTask i (fun t => { t with tid := x.pid }) { x with pending := pending, lastMasks := [] }
    vm := new.relocate x.nextFrame
    x.tasks.length != 1 || y.fails || y.descriptors.all stays
    y = ⟨stateAfterExec i s.kernel x, y.regs, x.nextFrame, s.kernel.nextFrame, s.mem.contents⟩
    y.auxv y.args env 0#64 y.fixedLayout y.descriptors
    | false => countPointers a (seen + 1) left
    | true => pure seen
    || (passed.length <ᵇ l.args.length && !l.args.any (·.contains 0#8)
  (passed ++ l.env).all (·.length <ᵇ MAX_ARG_STRLEN)
  [AT_MINSIGSTKSZ, AT_HWCAP, AT_HWCAP2, AT_UID, AT_EUID, AT_GID, AT_EGID, AT_SECURE].all
  beginNewExec scope i { next y with blocked := ((← get).task i).blocked } y.fails
  block fun x => x.threads == [i] || (!scope.programs g && x.isRoot && x.alone)
  demand (!has (u.gpr.get .r8) AT_EXECVE_CHECK)
  else .exit (.thread (processEnd i (.replaced g)))
  else x
  execReturn i u (loadNext scope i (u.gpr.get .rdi) (u.gpr.get .rsi) (u.gpr.get .rdx) [])
  execReturn i u (loadNext scope i (u.gpr.get .rsi) (u.gpr.get .rdx) (u.gpr.get .r10)
  failIf (!(← getModifyState (becomeLeader i)).inExec) EAGAIN
  failIf x.dying EAGAIN
  finishExec scope i g
  if a == 0#64 then pure 0 else countPointers a 0 (MAX_ARG_STRINGS + 1)
  if scope.programs g && x.inExec then
  if x.inExec && x.tasks.length == 1 then
  l.args == passed
  let a ← failOrSend (.execve path args env more false) isFailure
  let argc ← countArgv argv
  let args ← pinStrings argv [] argc
  let capped := g.auxv.contains (AT_SECURE, 1#64) && Bits.ult STK_LIM x.stack.limit
  let copy := if a.field 0 3 == 0 then readNow else pinRead
  let dropTimers := modifyState fun y => { y with pending := withoutTimers y.pending }
  let env ← pinStrings envp [] (← countArgv envp)
  let fits := fun a => valid a && x.handsOn a && fitsIds (x.task i).attrs a
  let fits := if namesFile name more then fitsExec x i args next else isFailure
  let ignores := fun signo => (x.actions.get signo).handler == SIG_IGN
  let keys := l.auxv.map (·.1)
  let later ← chance .timersLinger
  let name ← pinString path [] PATH_MAX
  let next := fun (y : Executable) => NextProgram.mk (execPath name more) y.file y.interpreter
  let pending := x.pending.map fun g => { g with target := x.pid }
  let x ← get
  let x ← get
  let x ← getModifyState (expose i)
  let x ← getModifyState fun y => if y.dying then y else setGroupExit (.replaced g) y
  let y ← askExec i name args env more fits
  match ← askWorld (.execve path args env more false) fits (·.signalPending i) with
  match ← c.attempt with
  name.length <ᵇ PATH_MAX
  orFail (a.getD (.error EINTR))
  pending.filter (·.code != some SI_TIMER)
  pruneCache { new with
  pure (u64At (← copy (a + Bits.ofNat 64 (8 * k)) 8) 0)
  releaseThreadMemory { x.task i with tid := x.pid } (dying := true)
  syncFiles
  unpinAndDrain
  when (!later) dropTimers
  when ((← getMm).mustFault .read path) do
  when fails (modifyState (setGroupExit (.killed SIGSEGV)))
  when later dropTimers
  x.threads = [i] ∧
  { path := g.path, args := g.args, env := g.env
  | .error _ => true
  | .error error => syscallReturn i u (negErrno error)
  | .error error => validErrno error
  | .error number => validErrno number
  | .ok start => deliverSignal i start
  | .ok y =>
  | .ok y =>
  | .ok y => old.afterExec.agree (.inAuxv y.auxv)
  | .succ k => do pinStrings a ((← pinString (← readPointer a k) [] MAX_ARG_STRLEN) :: later) k
  | .succ left => do
  | .succ places =>
  | .zero => []
  | .zero => pure later
  | .zero => pure seen
  | [] => name
  | dirfd :: _ =>
  | none => do
  | some a => pure (some a)
  ∃ s : UserMachine interface State, Loaded s x.boot (.ofList g.file) (x.nextLaunch i g) ∧
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Starting it -/
/-! ## What the next program gets -/
/-! `execve`. -/
/-- "/dev/fd/" -/
/-- A signal may cut the call. -/
/-- An aligned pointer is one load, so others may change it between reads. -/
/-- How thread `i` launches the next program. In secure mode the limit on the stack is capped. -/
/-- It has the entries that C libraries read, and fits beside those of the loader. -/
/-- Linux knows the signals of POSIX timers by their code alone. -/
/-- Linux reads the first `count` pointers again, from the last, each followed by its string, which
/-- Linux reads the path first, by words of 8 bytes, if it finds memory for it. -/
/-- No arguments count as one empty string. Secure mode caps the stack only later. -/
/-- Once alone, the caller takes the number of the process. -/
/-- Once the other threads have ended, the next program starts or the process leaves the model. -/
/-- The decimal digits of a number that has at most this many. -/
/-- The last thread of a process gets a program, which is loaded as the first one is. -/
/-- The loaded state `new` takes the place of the current process, in unused frames. It keeps the
/-- The name that Linux gives the file. `more` is empty for `execve`, and for `execveat` starts with
/-- The new program starts, or the old one gets the error. -/
/-- The number of pointers before a null one, cut at a number that Linux refuses. -/
/-- The other threads end, and the caller takes the number of the process unless it is killed
/-- The path is not too long, and empty only if a flag allows that. -/
/-- The program gets the arguments `passed`. For a script or `binfmt_misc`, two or more take the
/-- The real user and group stay. -/
/-- The strings fit, before and after Linux adds arguments, with pointers to those `passed`. -/
/-- Unless loading fails, a sole thread hands on no descriptor that is surely closed or marked
@[expose] public section
a descriptor of 32 bits, which has up to ten digits. -/
close-on-exec, but perhaps one for the file. -/
def askExec (i : Nat) (path : List Byte) (args env : List (List Byte)) (more : List U64)
def becomeLeader (i : Nat) (x : State) : State :=
def beginNewExec (i : Nat) (g : NextProgram) (fails : Bool) : M UserRegs := do
def countArgv (a : U64) : M Nat :=
def countPointers (a : U64) (seen : Nat) : (left : Nat) → M Nat
def decimal (n : Nat) : (places : Nat) → List Byte
def devFd : List Byte := [slash, 0x64#8, 0x65#8, 0x76#8, slash, 0x66#8, 0x64#8, slash]
def execPath (name : List Byte) : (more : List U64) → List Byte
def execReturn (i : Nat) (u : UserRegs) (c : M UserRegs) : M UserRegs := do
def execve (i : Nat) (u : UserRegs) : M UserRegs :=
def execveat (i : Nat) (u : UserRegs) : M UserRegs := do
def finishExec (i : Nat) (g : NextProgram) : M UserRegs := do
def fitsExec (x : State) (i : Nat) (args : List (List Byte)) (next : Executable → NextProgram) :
def fitsIds (old : Attrs) : OrError Executable → Bool
def Launch.gets (l : Launch) (passed : List (List Byte)) : Bool :=
def Launch.hasRoomFor (l : Launch) (passed : List (List Byte)) : Bool :=
def Launch.usualAuxv (l : Launch) : Bool :=
def loadNext (i : Nat) (path argv envp : U64) (more : List U64) : M UserRegs := do
def Loads (x : State) (i : Nat) (g : NextProgram) (y : NewImage State) : Prop :=
def namesFile (name : List Byte) (more : List U64) : Bool :=
def pinStrings (a : U64) (later : List (List Byte)) : (count : Nat) → M (List (List Byte))
def readPointer (a : U64) (k : Nat) : M U64 := do
def sendExec (i : Nat) (path : List Byte) (args env : List (List Byte)) (more : List U64)
def State.handsOn (x : State) : OrError Executable → Bool
def State.inExec (x : State) : Bool := x.groupExit.any (·.nextProgram.isSome)
def State.nextLaunch (x : State) (i : Nat) (g : NextProgram) : Launch :=
def stateAfterExec (i : Nat) (new x : State) : State :=
def withoutTimers (pending : List SigInfo) : List SigInfo :=
end X86.User.Linux
first. The signals of POSIX timers go before it lets go of its memory, or `later`. A failure
is cut at a length that Linux refuses. -/
kills. -/
module
namespace X86.User.Linux
number, a kill, and the pending signals except those of POSIX timers. A stop under way is lost, and
place of the first. -/
public import X86User.Linux.Execve.Loaded
public import X86User.Linux.Return
the thread may have been woken for a signal that is gone. -/
variable (scope : Scope)

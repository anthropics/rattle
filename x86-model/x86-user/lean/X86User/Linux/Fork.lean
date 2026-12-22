












































        x.sealed.get page && ((x.pages.get page).bind (copyPage stop x page)).isSome
      && ![1#64, x.pid, (x.task i).tid].contains a.result
      && (2 ^ 31 ≤ᵇ cgroup.toNat || size.toNat <ᵇ CLONE_ARGS_SIZE_VER2))
      && (x.tasks.length != 1 || !(x.childrenSince i x).any (·.pid == a.result))
      && (x.tasks.length != 1 || (giveFds i 0 (pidfd.map (·, .unknown)) x).isSome)
      (onFds (fun t => (pidfd.foldr (fun y u => (u.note y).touch y.1) t).finish i) x)))
      admit j _ x := addUnborn i id c.clearTid j x
      admit j _ x := some { x with sharers := child j x :: x.sharers }
      admit j shift x := some (addCopy (child j x) barriers shift x)
      else x.spuriouslyWoken.filter (· != j) }
      files := x.inheritedFiles, barriers := barriers, locked := .const false, locksNew := false
      futexQueue := [], waitingOnMany := [], piLocks := [] })
      if x.signalPending i || x.spuriouslyWoken.contains i then j :: x.spuriouslyWoken
      nextFrame := x.nextFrame + stop
      notice j _ := .forked id j none }
      notice j _ := .started (j.getD 0) id }))) EAGAIN
      notice j x := .forked id j (some (x.inheritedFiles.map (·.number))) }
      pages := .ofFn fun page => (x.pages.get page).bind (copyPage stop x page)
      parentTid := word 3, childTid := word 2, tls := word 7, pidfd := word 1, cgroup := cgroup })
      remapping := [], expectedFaults := [], borrowed := .const false
      sealed := .ofFn fun page =>
      { x.vdsoMap with interruptedVdso := stopped, seeds := [] }, [child]⟩ :: x.otherSpaces }
      ||| CLONE_CHILD_CLEARTID ||| CLONE_DETACHED ||| CLONE_PARENT ||| CLONE_UNTRACED ||| CLONE_IO
      ||| CLONE_PTRACE ||| CSIGNAL)
    && (c.has CLONE_DETACHED || (c.has CLONE_PARENT_SETTID && c.pidfd == c.parentTid))) EINVAL
    ((giveFds i 0 pidfd x).getD
    (.spawn (.started · id) admit (← clobberOnReturn child) hold))) EAGAIN
    (askUninterruptibly .clone (fun id => isErrno id || isTaskId id) args)
    (child : (thread : Nat) → State → ProcessState) (regs : UserRegs) (inModel : Bool) :
    (child : (thread : Nat) → State → ProcessState) (regs : UserRegs) : M Unit := do
    (CLONE_SYSVSEM ||| CLONE_SETTLS ||| CLONE_PARENT_SETTID ||| CLONE_CHILD_SETTID
    (hold : Option (State → Bool)) : M Unit := do
    actions := if has flags CLONE_CLEAR_SIGHAND then flushSignalHandlers actions else actions
    addingFilter := []
    altStack := t.altStack, rseq := if sharesVm then 0#64 else t.rseq
    attrs := t.attrs.without (if c.has CLONE_NEWUSER then Attr.creds else []) }
    c
    else if fits then tryOnFds (fun t => (t.call i).map (t.copy i)) x else none
    ending := [], endsLate := false, firstThread := j, readings := [], openFiles := .empty
    failAny
    frame := if mark.wipeOnFork then x.nextFrame + page else m.frame, state := state }
    gpr := (u.gpr.set .rax 0#64).set .rsp sp, fs := fs
    if c.has CLONE_FILES then none else (ownFds (onFds (fun t => .of (t.forChild i) files) x)).fds
    if isErrno a.result then some (onFds (·.finish i) x)
    if t.tid == id then { t with setChildTid := some c.childTid } else t
    lastStacks := [], groupExit := none, inVfork := sharesVm, madeBy := t.tid, wakeFirst := []
    let files := FdFiles.of (.ofFn (x.since i table).fdInfo) x.fdTop
    let fits := pidfd.all (· <ᵇ 2 ^ 31)
    let pidfd := fdsIn (a.outputs.headD [])
    M Unit := do
    M Unit := do
    mayStart A cause flags
    modifyState (onFds (·.finish i))
    nextFrame := copy.nextFrame + shift
    otherSpaces := ⟨copy.relocate shift,
    parent := if c.has CLONE_PARENT then x.parent else some x.firstThread }
    pending := [], timers := .const .once, spuriouslyWoken := [j], picked := none, halting := []
    pid := id, isRoot := false, threads := [j], tasks := [task], unborn := [id], lastMasks := []
    rseqLen := t.rseqLen, rseqSig := t.rseqSig, rseqBytes := t.rseqBytes, seccomp := t.seccomp
    seccomp := t.seccomp, filterAdders := t.filterAdders, attrs := t.attrs }
    setChildTid := if c.has CLONE_CHILD_SETTID then some c.childTid else none
    Signals :=
    spuriouslyWoken :=
    stopped := false, unkillable := false }
    threads := j :: x.threads, tasks := task :: x.tasks
    tiles := .withConfig .initial u.tiles.config }
    touched := .ofFn fun frame => x.touched.get (if frame <ᵇ shift then frame else frame - shift)
    x.stillMaps v page && !(x.forkAdvice.get page).dontFork
    { flags := flags ||| exitSignal, stack := stack + stackSize
    { noteChange .fork nowhere x with
    { regs := child, inModel := true, copied _ := 0
    { regs := regs, inModel := inModel, copied := (·.nextFrame)
    { regs := regs, inModel := true, copied _ := 0
    || (has flags (CLONE_THREAD ||| CLONE_PARENT) && exitSignal != 0#64)
    || (has flags CLONE_INTO_CGROUP
    || (stack == 0#64) != (stackSize == 0#64)) EINVAL
    ||| CLONE_FS ||| CLONE_PARENT ||| CLONE_SYSVSEM ||| CLONE_UNTRACED ||| CLONE_IO ||| CLONE_NEWNS
    ||| CLONE_NEWCGROUP ||| CLONE_NEWUTS ||| CLONE_NEWIPC ||| CLONE_NEWUSER ||| CLONE_NEWPID
    ||| CLONE_NEWNET ||| CLONE_PTRACE ||| CLONE_DETACHED ||| CLONE_INTO_CGROUP ||| CLONE_FILES
    ⟨signals j x.signals, { childGroup i id c j x with fds := fds x }⟩
  (flags stack parentTid childTid tls pidfd cgroup : U64)
  .ofFn fun signo => .initial ((actions.get signo).handler == SIG_IGN)
  addTask i id clearTid j { x with unborn := id :: x.unborn }
  block fun x => !x.sharers.any (·.madeBy == (x.task i).tid) || x.dying
  block fun x => !x.unborn.contains (x.task i).tid
  cloneLike A cause i flags (clone scope i u
  CSIGNAL ||| CLONE_PIDFD ||| CLONE_SETTLS ||| CLONE_CHILD_CLEARTID ||| CLONE_CLEAR_SIGHAND
  deliverSignal i u
  demand (!(apart && (c.has CLONE_VM || scope.children regs)))
  demand (isForkClone c.flags || (isVforkClone c.flags && !(← get).inVfork))
  demand (isThreadClone c.flags && c.stack != 0#64 && !x.inVfork)
  demand (stack.toNat + stackSize.toNat ≤ᵇ (← get).userEnd)
  demand (word 8 ||| word 9 == 0#64 && !has flags CLONE_NEWTIME)
  demandReached (c.has CLONE_PARENT_SETTID) c.parentTid
  demandReached (c.has CLONE_PIDFD) c.pidfd
  demandUserAddress fs.base
  drain
  drain
  drain
  drain
  drain
  drain
  else forkCopy i c.flags id pidfd child regs (scope.children regs)
  else if c.has CLONE_PARENT_SETTID then spawnParentSettid i id child c.clearTid c.parentTid
  else if wipe && [PageState.lazyFree, .guard].contains state then .normal
  else some { m with
  else some { x with
  else spawnThread id (addTask i id c.clearTid) child none
  else state.settled
  failIf (!(← request (I := interface)
  failIf (!(← request (I := interface) (.fork
  failIf ((bytes.drop CLONE_ARGS_SIZE_VER2).any (· != 0#8)) E2BIG
  failIf (c.has CLONE_PIDFD
  failIf (has flags (CLONE_DETACHED ||| CSIGNAL) || SIGRTMAX <ᵇ exitSignal.toNat
  failIf (pageBytes <ᵇ size.toNat) E2BIG
  failIf (size.toNat <ᵇ CLONE_ARGS_SIZE_VER0) EINVAL
  forM (store32 · (t.tid.slice 0 32)) t.setChildTid.toList
  forM pinBuffer (outputs [room])
  hasFlags flags (CLONE_VM ||| CLONE_FS ||| CLONE_FILES ||| CLONE_SIGHAND ||| CLONE_THREAD)
  hasFlags flags 0#64 (forkOptionFlags ||| CLONE_PARENT_SETTID ||| CLONE_CHILD_SETTID)
  if !c.has CLONE_THREAD then cloneProcess scope i child c else cloneThread i child c
  if [PageState.guarding, .unguarding].contains state then .lost
  if c.has CLONE_CHILD_CLEARTID then c.childTid else 0#64
  if c.has CLONE_CHILD_SETTID then spawnChildSettid i id child c
  if c.has CLONE_VM then forkShare i c.flags id pidfd child regs
  if mark.dontFork || stop ≤ᵇ page then none
  if x.pidInUse id || x.ending.any (·.tid == id) || x.dying then none
  let a ← askClone i (if c.has CLONE_PIDFD then 1 else 0) (.value c.flags :: room :: group)
  let admit := fun j shift x => (child.admit j shift x).filter fun _ => !x.pidInUse id && !x.dying
  let alone := old.tasks.length == 1
  let apart := has (c.flags ||| (← get).unshared) CLONE_NEWPID
  let barriers := (← get).barriers
  let bytes ← copyFromUser a size.toNat
  let cgroup := word 10
  let child := fun j (x : State) =>
  let child := { u with
  let copy := dupMm barriers x.spacePages x.mm
  let ends := fun (a : SyscallReply) (x : State) =>
  let exitSignal := word 4
  let fds := fun (x : State) =>
  let file := if alone then ⟨some .pidfd, some O_RDWR, some true⟩ else FdInfo.unknown
  let flags := word 0
  let fs := if c.has CLONE_SETTLS then { u.fs with base := c.tls } else u.fs
  let group := if c.has CLONE_INTO_CGROUP then [.value c.cgroup] else []
  let id ← askThreadId
  let id ← ofWord a.result
  let mark := x.forkAdvice.get page
  let old ← getModifyState (expose i)
  let pidfd := (fdsIn (a.outputs.headD [])).map (·, file)
  let room ← marshalArg [] (.outEvenOnError 4, if c.has CLONE_PIDFD then c.pidfd else 0#64)
  let sharesVm := c.has CLONE_VM
  let signals := childSignals c.flags (← get).actions
  let sp := if c.stack == 0#64 then u.gpr.get .rsp else c.stack
  let stack := word 5
  let stackSize := word 6
  let start := do
  let state := copyPageState mark.wipeOnFork (if x.borrowed.get page then .lazyFree else m.state)
  let stopped := if has x.unshared CLONE_NEWTIME then [] else x.interruptedVdso
  let storing := fun (t : KernelTask) =>
  let t := (← get).task i
  let t := x.task i
  let t := x.task i
  let table := old.fds
  let task := { KernelTask.new j id c.clearTid t.blocked with
  let task := { KernelTask.new j id clearTid t.blocked with
  let word := fun n => u64At bytes (8 * n)
  let x ← get
  liftStack (fun page => (x.pages.get page).isSome) (setAsideFrames
  match ← awaitReply .threadId isThreadReply (·.dying) with
  mayBeInterrupted i unpick ERESTARTNOINTR
  modifyState (addChild flags id child.inModel)
  modifyState (setBorn id)
  modifyState fun x => countBirth id (loseFiles
  modifyState fun x => setBorn id { x with tasks := x.tasks.map storing }
  modifyState fun x => { loseFiles x with fds := x.fds.filter fun _ => !c.has CLONE_FILES }
  notify (.childVisible id)
  onFail start fun _ => notify (.refused cause.call)
  onTable i .copies holds ends
  pure id
  pure id
  spawnThread id (addUnborn i id clearTid) child (some (!·.unborn.contains id))
  startChild i flags id pidfd
  startChild i flags id pidfd
  store32 a (id.slice 0 32)
  unpinAndDrain
  unpinReads
  when (!(← request (.fork { child with admit := admit }))) do
  when (c.has CLONE_PARENT_SETTID) (copyOut c.parentTid (id.slice 0 32).toBytes)
  when (c.has CLONE_PARENT_SETTID) (store32 c.parentTid (id.slice 0 32))
  when (CLONE_ARGS_SIZE_VER2 <ᵇ size.toNat) (void (pinRead a size.toNat))
  when (x.pending.any (x.task i).accepts) (failInterrupted i ERESTARTNOINTR)
  when child.inModel (modifyState (onPid id (setBorn id)))
  when used do demand (!(← get).mayGrowTo (pageOf a))
  x.files.filter fun v => v.pages.toList.any fun page =>
  x.pidInUse id || x.processes.any (·.ending.any (·.tid == id))
  x.processes.any fun y => y.pid == id || y.tasks.any (·.tid == id)
  { x with
  { x with
  { x.group with
  | .error error => 0 <ᵇ error && error <ᵇ ERESTARTSYS
  | .ok id => isTaskId id
  | none => failAny
  | some a => orFail a
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Copying the address space -/
/-! ## Processes -/
/-! ## The calls -/
/-! ## Threads -/
/-! `fork`, `vfork` and `clone`. -/
/-- A child in the model needs a free number and a parent that is not dying. It runs once it is
/-- A failure to start a thread or process shows in the trace, as does a late restart. -/
/-- A new space for the child, whose private frames are `shift` above those of its parent. In
/-- As `addTask`, for a thread that waits for `setBorn`. -/
/-- Fails if the number `id` is in use or the process is dying. The new thread is woken for a
/-- For a child that runs as thread `j`. Its `actions` are copied before its memory. It may be woken
/-- In the child no call is changing a page, so a guard that was changing is `lost`. Wiping removes
/-- Linux may still find a thread that is ending. -/
/-- Linux stores to the word later than the model does, so the stack must have grown to it. -/
/-- Linux takes the number of the child and the descriptor for it after the reply, so other threads
/-- Optional for `isForkClone` and `isVforkClone`. -/
/-- The arguments are up to eleven words in memory, and those for chosen numbers must be zero. Linux
/-- The barriers are copied before the pages. The words that the call fills stay pinned, so the
/-- The caller waits until the child gives the address space back. -/
/-- The child gets the shapes of the tiles without their data. -/
/-- The child lacks the page, gets an unused frame for it, or has it as it is. No page lies past
/-- The child of thread `i`, as thread `j`. -/
/-- The first steps of a child. -/
/-- The mappings of files that a child gets. -/
/-- The number of the new thread may be stored by the thread itself, by its creator, by both or by
/-- The stack of the child starts higher if it lacks the lowest page. It grows into frames above
/-- The thread can get signals before its number is stored at `a`, and runs after. -/
/-- The thread starts in `retFromFork`, where it stores its number at `childTid`. Its creator may
/-- The word to clear when the child ends, or zero. -/
/-- The world copies or shares the descriptors and gives the number of the child. A child in the
/-- The world gives the number or refuses. In a dying process it need not reply. -/
@[expose] public section
`stop`. -/
a guard. -/
abbrev addUnborn (i : Nat) (id clearTid : U64) (j : Nat) (x : State) : Option State :=
abbrev CloneArgs.clearTid (c : CloneArgs) : U64 :=
abbrev CloneArgs.has (c : CloneArgs) (flag : U64) : Bool := Linux.has c.flags flag
another time namespace it cannot go on with a function of the vDSO. -/
child may find anything in them. -/
def addCopy (child : ProcessState) (barriers : List Nat) (shift : Nat) (x : State) : State :=
def addTask (i : Nat) (id clearTid : U64) (j : Nat) (x : State) : Option State :=
def askClone (i holds : Nat) (args : List Marshalled) : M SyscallReply :=
def askThreadId : M U64 := do
def childGroup (i : Nat) (id : U64) (c : CloneArgs) (j : Nat) (x : State) : ThreadGroup :=
def childSignals (flags : U64) (actions : Table Signo Sigaction) (j : Nat) (x : Signals) :
def clone (i : Nat) (u : UserRegs) (c : CloneArgs) : M U64 := do
def clone3 (i : Nat) (u : UserRegs) (a size : U64) : M U64 := do
def cloneLike (i : Nat) (flags : U64) (c : M U64) : M U64 := do
def cloneProcess (i : Nat) (regs : UserRegs) (c : CloneArgs) : M U64 := do
def cloneThread (i : Nat) (child : UserRegs) (c : CloneArgs) : M U64 := do
def copyPage (stop : Nat) (x : MmState) (page : Nat) (m : UserPage) : Option UserPage :=
def copyPageState (wipe : Bool) (state : PageState) : PageState :=
def demandReached (used : Bool) (a : U64) : M Unit :=
def dupMm (barriers : List Nat) (stop : Nat) (x : MmState) : MmState :=
def flushSignalHandlers (actions : Table Signo Sigaction) : Table Signo Sigaction :=
def forkCopy (i : Nat) (flags id : U64) (pidfd : NewFds)
def forkOptionFlags : U64 :=
def forkShare (i : Nat) (flags id : U64) (pidfd : NewFds)
def isForkClone (flags : U64) : Bool :=
def isThreadClone (flags : U64) : Bool :=
def isThreadReply : OrError U64 → Bool
def isVforkClone (flags : U64) : Bool := hasFlags flags (CLONE_VM ||| CLONE_VFORK) forkOptionFlags
def MmState.inheritedFiles (x : MmState) : List FileMap :=
def retFromFork (i : Nat) (u : UserRegs) : M UserRegs := do
def setBorn (id : U64) (x : State) : State := { x with unborn := x.unborn.filter (· != id) }
def spawnChildSettid (i : Nat) (id : U64) (child : UserRegs) (c : CloneArgs) : M Unit := do
def spawnParentSettid (i : Nat) (id : U64) (child : UserRegs) (clearTid a : U64) : M Unit := do
def spawnThread (id : U64) (admit : Nat → State → Option State) (child : UserRegs)
def startChild (i : Nat) (flags id : U64) (pidfd : NewFds) (child : ForkChild interface State) :
def State.pidInUse (x : State) (id : U64) : Bool :=
def State.pidKnown (x : State) (id : U64) : Bool :=
end X86.User.Linux
first tests that any later bytes are zero, so a longer buffer must not fault. -/
for a signal of its parent. -/
may free them first. -/
model must stay in the PID namespace. No one else may write the word for its descriptor. -/
module
namespace X86.User.Linux
neither. No thread starts if a signal was due. -/
public import X86User.Linux.Mm.Allocator
public import X86User.Linux.Return
signal only if its creator is. -/
store it at `parentTid`. -/
structure CloneArgs where
those for wiped pages. -/
variable (A : Allocator) (scope : Scope) (cause : SyscallArgs)
visible, and the parent gets any descriptor for it. -/

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Allocator
public import X86User.Linux.Return

/-! `fork`, `vfork` and `clone`. -/

@[expose] public section
namespace X86.User.Linux

structure CloneArgs where
  (flags stack parentTid childTid tls pidfd cgroup : U64)

abbrev CloneArgs.has (c : CloneArgs) (flag : U64) : Bool := Linux.has c.flags flag

/-- The word to clear when the child ends, or zero. -/
abbrev CloneArgs.clearTid (c : CloneArgs) : U64 :=
  if c.has CLONE_CHILD_CLEARTID then c.childTid else 0#64

/-! ## Threads -/

def isThreadClone (flags : U64) : Bool :=
  hasFlags flags (CLONE_VM ||| CLONE_FS ||| CLONE_FILES ||| CLONE_SIGHAND ||| CLONE_THREAD)
    (CLONE_SYSVSEM ||| CLONE_SETTLS ||| CLONE_PARENT_SETTID ||| CLONE_CHILD_SETTID
      ||| CLONE_CHILD_CLEARTID ||| CLONE_DETACHED ||| CLONE_PARENT ||| CLONE_UNTRACED ||| CLONE_IO
      ||| CLONE_PTRACE ||| CSIGNAL)

def State.pidInUse (x : State) (id : U64) : Bool :=
  x.processes.any fun y => y.pid == id || y.tasks.any (·.tid == id)

/-- Linux may still find a thread that is ending. -/
def State.pidKnown (x : State) (id : U64) : Bool :=
  x.pidInUse id || x.processes.any (·.ending.any (·.tid == id))

/-- Fails if the number `id` is in use or the process is dying. The new thread is woken for a
signal only if its creator is. -/
def addTask (i : Nat) (id clearTid : U64) (j : Nat) (x : State) : Option State :=
  let t := x.task i
  let task := { KernelTask.new j id clearTid t.blocked with
    seccomp := t.seccomp, filterAdders := t.filterAdders, attrs := t.attrs }
  if x.pidInUse id || x.ending.any (·.tid == id) || x.dying then none
  else some { x with
    threads := j :: x.threads, tasks := task :: x.tasks
    spuriouslyWoken :=
      if x.signalPending i || x.spuriouslyWoken.contains i then j :: x.spuriouslyWoken
      else x.spuriouslyWoken.filter (· != j) }

def isThreadReply : OrError U64 → Bool
  | .error error => 0 <ᵇ error && error <ᵇ ERESTARTSYS
  | .ok id => isTaskId id

/-- The world gives the number or refuses. In a dying process it need not reply. -/
def askThreadId : M U64 := do
  match ← awaitReply .threadId isThreadReply (·.dying) with
  | none => failAny
  | some a => orFail a

def spawnThread (id : U64) (admit : Nat → State → Option State) (child : UserRegs)
    (hold : Option (State → Bool)) : M Unit := do
  drain
  failIf (!(← request (I := interface)
    (.spawn (.started · id) admit (← clobberOnReturn child) hold))) EAGAIN

/-- As `addTask`, for a thread that waits for `setBorn`. -/
abbrev addUnborn (i : Nat) (id clearTid : U64) (j : Nat) (x : State) : Option State :=
  addTask i id clearTid j { x with unborn := id :: x.unborn }

def setBorn (id : U64) (x : State) : State := { x with unborn := x.unborn.filter (· != id) }

/-- The thread can get signals before its number is stored at `a`, and runs after. -/
def spawnParentSettid (i : Nat) (id : U64) (child : UserRegs) (clearTid a : U64) : M Unit := do
  spawnThread id (addUnborn i id clearTid) child (some (!·.unborn.contains id))
  store32 a (id.slice 0 32)
  drain
  modifyState (setBorn id)

/-- The thread starts in `retFromFork`, where it stores its number at `childTid`. Its creator may
store it at `parentTid`. -/
def spawnChildSettid (i : Nat) (id : U64) (child : UserRegs) (c : CloneArgs) : M Unit := do
  let storing := fun (t : KernelTask) =>
    if t.tid == id then { t with setChildTid := some c.childTid } else t
  drain
  failIf (!(← request (I := interface) (.fork
    { regs := child, inModel := true, copied _ := 0
      admit j _ x := addUnborn i id c.clearTid j x
      notice j _ := .started (j.getD 0) id }))) EAGAIN
  when (c.has CLONE_PARENT_SETTID) (store32 c.parentTid (id.slice 0 32))
  drain
  modifyState fun x => setBorn id { x with tasks := x.tasks.map storing }

/-- The number of the new thread may be stored by the thread itself, by its creator, by both or by
neither. No thread starts if a signal was due. -/
def cloneThread (i : Nat) (child : UserRegs) (c : CloneArgs) : M U64 := do
  let x ← get
  demand (isThreadClone c.flags && c.stack != 0#64 && !x.inVfork)
  let id ← askThreadId
  when (x.pending.any (x.task i).accepts) (failInterrupted i ERESTARTNOINTR)
  if c.has CLONE_CHILD_SETTID then spawnChildSettid i id child c
  else if c.has CLONE_PARENT_SETTID then spawnParentSettid i id child c.clearTid c.parentTid
  else spawnThread id (addTask i id c.clearTid) child none
  pure id

/-! ## Processes -/

/-- Optional for `isForkClone` and `isVforkClone`. -/
def forkOptionFlags : U64 :=
  CSIGNAL ||| CLONE_PIDFD ||| CLONE_SETTLS ||| CLONE_CHILD_CLEARTID ||| CLONE_CLEAR_SIGHAND
    ||| CLONE_FS ||| CLONE_PARENT ||| CLONE_SYSVSEM ||| CLONE_UNTRACED ||| CLONE_IO ||| CLONE_NEWNS
    ||| CLONE_NEWCGROUP ||| CLONE_NEWUTS ||| CLONE_NEWIPC ||| CLONE_NEWUSER ||| CLONE_NEWPID
    ||| CLONE_NEWNET ||| CLONE_PTRACE ||| CLONE_DETACHED ||| CLONE_INTO_CGROUP ||| CLONE_FILES

def isForkClone (flags : U64) : Bool :=
  hasFlags flags 0#64 (forkOptionFlags ||| CLONE_PARENT_SETTID ||| CLONE_CHILD_SETTID)

def isVforkClone (flags : U64) : Bool := hasFlags flags (CLONE_VM ||| CLONE_VFORK) forkOptionFlags

def flushSignalHandlers (actions : Table Signo Sigaction) : Table Signo Sigaction :=
  .ofFn fun signo => .initial ((actions.get signo).handler == SIG_IGN)

/-- For a child that runs as thread `j`. Its `actions` are copied before its memory. It may be woken
for a signal of its parent. -/
def childSignals (flags : U64) (actions : Table Signo Sigaction) (j : Nat) (x : Signals) :
    Signals :=
  { x with
    actions := if has flags CLONE_CLEAR_SIGHAND then flushSignalHandlers actions else actions
    pending := [], timers := .const .once, spuriouslyWoken := [j], picked := none, halting := []
    stopped := false, unkillable := false }

/-- The child of thread `i`, as thread `j`. -/
def childGroup (i : Nat) (id : U64) (c : CloneArgs) (j : Nat) (x : State) : ThreadGroup :=
  let t := x.task i
  let sharesVm := c.has CLONE_VM
  let task := { KernelTask.new j id c.clearTid t.blocked with
    setChildTid := if c.has CLONE_CHILD_SETTID then some c.childTid else none
    altStack := t.altStack, rseq := if sharesVm then 0#64 else t.rseq
    rseqLen := t.rseqLen, rseqSig := t.rseqSig, rseqBytes := t.rseqBytes, seccomp := t.seccomp
    attrs := t.attrs.without (if c.has CLONE_NEWUSER then Attr.creds else []) }
  { x.group with
    pid := id, isRoot := false, threads := [j], tasks := [task], unborn := [id], lastMasks := []
    lastStacks := [], groupExit := none, inVfork := sharesVm, madeBy := t.tid, wakeFirst := []
    ending := [], endsLate := false, firstThread := j, readings := [], openFiles := .empty
    addingFilter := []
    parent := if c.has CLONE_PARENT then x.parent else some x.firstThread }

/-! ## Copying the address space -/

/-- In the child no call is changing a page, so a guard that was changing is `lost`. Wiping removes
a guard. -/
def copyPageState (wipe : Bool) (state : PageState) : PageState :=
  if [PageState.guarding, .unguarding].contains state then .lost
  else if wipe && [PageState.lazyFree, .guard].contains state then .normal
  else state.settled

/-- The child lacks the page, gets an unused frame for it, or has it as it is. No page lies past
`stop`. -/
def copyPage (stop : Nat) (x : MmState) (page : Nat) (m : UserPage) : Option UserPage :=
  let mark := x.forkAdvice.get page
  let state := copyPageState mark.wipeOnFork (if x.borrowed.get page then .lazyFree else m.state)
  if mark.dontFork || stop ≤ᵇ page then none
  else some { m with
    frame := if mark.wipeOnFork then x.nextFrame + page else m.frame, state := state }

/-- The mappings of files that a child gets. -/
def MmState.inheritedFiles (x : MmState) : List FileMap :=
  x.files.filter fun v => v.pages.toList.any fun page =>
    x.stillMaps v page && !(x.forkAdvice.get page).dontFork


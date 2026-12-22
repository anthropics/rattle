
































































































    blocked := blocked, sigwaitSet := 0#64, savedMask := none, altStack := .disabled
    hasTiles := false, restartBlock := .unknown, retries := [], attrs := []
    otherSpaces := spaces.eraseP (·.users.any test) }
    otherSpaces := x.otherSpaces.map fun y => { y with vm := (f ⟨x.frames, y.vm⟩).vm } }
    robustList := 0#64, rseq := 0#64, rseqLen := 0#32, rseqSig := 0#32, rseqBytes := []
    seccomp := .allowAll, filterAdders := [] }
    sigpending := false, recounted := false, settled := false, exposed := false
    vm := (f x.mm).vm
    vm := space.vm, vdsoMap := space.vdsoMap, current := user, sharers := space.users.eraseP test
  ((x.focus x.spaces test).map f).getD x
  (`doubt`). A call that closes starts from all free. -/
  (begun done : Nat)
  (blocked sigwaitSet : U64)
  (dontFork wipeOnFork : Bool)
  (events data : Nat)
  (first count : Nat)
  (flagSets moves : CallCount)
  (gives marks : Table Nat Nat)
  (handler flags restorer mask : U64)
  (mapped resident : Nat)
  (mmapBase legacyBase : Nat)
  (offset frame : Nat)
  (parent pid : U64)
  (readable writable executable : Bool)
  (rseqLen rseqSig : Bits 32)
  (startBrk brk : Nat)
  (thread fd : Nat)
  (turn file : Option Nat)
  (waiting leaving : List Nat)
  (x.tasks ++ (x.sharers.filter (!·.dying)).flatMap (·.tasks)).map (·.thread)
  (x.tasks.find? (·.thread == i)).getD (.new i 0#64 0#64 0#64)
  .ofFn fun page => (pages.get page).map (·.promised)
  /-- `MADV_FREE` was used. -/
  /-- A call that waits under another mask let a signal in or changed the mask back, so
  /-- A private word at `clearChildTid` is cleared even in a `dying` process. -/
  /-- A signal for the process for which only the thread that it names was woken. -/
  /-- All its threads. Those that are letting go of memory have left `tasks`. -/
  /-- Among these is each page below the main stack that `endsRun`. -/
  /-- As in `Launch`, until `forgetFds`. -/
  /-- As in `Launch`. -/
  /-- As Linux counts it. It has not taken the lock while it is still waiting. None once it has
  /-- At each page, the number of the last file mapping put there. -/
  /-- Back the pages that were never used. -/
  /-- By index. None once it is surely closed, or lost. -/
  /-- Calls that a signal stopped. -/
  /-- Calls that set the flags, and those that may change the offset or count. -/
  /-- Change or inspect mapped pages. -/
  /-- Children of `fork`, by the registers with which they start. -/
  /-- Default actions spare process 1 of a PID namespace, until it faults without a handler. -/
  /-- Extend the main stack. -/
  /-- For all but the vDSO, since Linux may clear it at any time. -/
  /-- For each loaded segment, its last pages with no file behind them, if any. -/
  /-- Frames from here on are unused and hold zeros. -/
  /-- Frames set aside for pages that it gains, the newest first, or given to discarded pages. -/
  /-- Frames that may have come from a file, are loaded, stack, droppable or sealed, or were gained
  /-- Frames used since the start, if the allocator is `demandPaged`. -/
  /-- Freed pages that calls under way may fill. -/
  /-- How it left the model, if it has. -/
  /-- How many calls have given or marked the number. -/
  /-- How many children have become visible. -/
  /-- How many numbers it may have taken that do not show yet. -/
  /-- How many pages are `mappedSinceExec` or were ever gained by the stack, and how many are
  /-- How many records fit, if the reply shows them. -/
  /-- How often all files were lost: others may have got them, or calls raced on a number. -/
  /-- How often in a row a `boundedChance` may still come, by call. -/
  /-- How often others may have closed or replaced what it installed there. -/
  /-- How the first process ended, once it has. -/
  /-- How the process ends, once it is `dying`. -/
  /-- It changes what `execve` closes. -/
  /-- It fails with EINTR, as after `rt_sigreturn`. -/
  /-- It got the address space by `vfork`. -/
  /-- It has looked for signals since it started. -/
  /-- It has tried to use AMX tile data, with permission. -/
  /-- It holds while the number is live and `steady`. -/
  /-- It is the first process. -/
  /-- It may lie above the stack, as before Linux 6.9. -/
  /-- It may outlive its first number. -/
  /-- It repeats this call, once. The registers must still hold `args`. -/
  /-- It was made by `shmat`. -/
  /-- It was woken or its mask changed, so it acts as if a signal were due until it has looked. -/
  /-- Its lowest page, unless a call removed that. It has none below. -/
  /-- Less than `KERNEL_IMAGE_SIZE`. -/
  /-- Linux looks for room down from the first of these pages, then up from the second. -/
  /-- Live numbers given again beside a close, oldest first, each with the threads that were closing
  /-- Map `new`, or as many pages elsewhere in `room` if there is one. The pages `moved` are
  /-- New mappings are locked (`MCL_FUTURE`). -/
  /-- No number from here on is live. -/
  /-- No page was ever writable, nor, if it is private, covered by a writable shared mapping. -/
  /-- None while another process may share the table. -/
  /-- Nothing is claimed. -/
  /-- Nothing is claimed. -/
  /-- Oldest first. -/
  /-- Others may hold it, so nothing of it is sure. -/
  /-- Pages on which processors allow no more than their rights. -/
  /-- Pages that may be locked, as by `mlock`. -/
  /-- Parts of buffers that calls under way expect to fault. -/
  /-- POSIX timers, by number. -/
  /-- Programs that `execve` starts. -/
  /-- Requests to the allocator with the pages they got, and `noteChange`, newest first. -/
  /-- Sets of signals: those held back, and those that `sigtimedwait` is waiting for. -/
  /-- Signals for the process, with threads that were woken for them. -/
  /-- SIGSYS, with this error number in its details. -/
  /-- Start a thread or process, as the flags of `clone` say. -/
  /-- The `firstThread` of the parent that it got, if that was in the model. -/
  /-- The addresses of its functions, with the calls they stand for. -/
  /-- The area for restartable sequences, or zero. -/
  /-- The attributes of threads are followed. -/
  /-- The components that XSAVE stores, or zero if it is off. -/
  /-- The first page above it. -/
  /-- The flags of each `unshare` and `setns` so far, even in its ancestors and earlier programs. -/
  /-- The flags that `F_SETFL` sets. -/
  /-- The frames shared with files. -/
  /-- The frames that were loaded. -/
  /-- The head of the list of robust locks, or zero. -/
  /-- The index of the file last put at a number, if the process made or opened it. -/
  /-- The kinds of `membarrier` that are registered. -/
  /-- The length and signature given with `rseq`. -/
  /-- The lowest page at which a call may have split it. -/
  /-- The mappings of files that the world has not let go of, newest first. -/
  /-- The most that other calls may have held at one time since the request. -/
  /-- The next index. -/
  /-- The number of the next mapping of a file. -/
  /-- The number of the thread that made it, which waits for it after `vfork`. -/
  /-- The numbers of new threads that may not run yet. -/
  /-- The numbers of threads that have ended, with their last masks if these are known. -/
  /-- The offsets of the functions that may be called, with the calls they stand for. -/
  /-- The other users of the address space. -/
  /-- The pages of the vDSO and its data. -/
  /-- The pages that `mseal` has sealed. -/
  /-- The places in frames of the seeds of `getrandom`, with the addresses of those in use. -/
  /-- The set to block again after a call that waits under another. -/
  /-- The shared mappings that added a page of a file that is still mapped, newest first. -/
  /-- The size of the XSAVE area in the frame of a handler. -/
  /-- The sizes of their alternate signal stacks. -/
  /-- The slots at the request, but free ones used since are unknown, and a copy loses more
  /-- The soft limit (`RLIMIT_STACK`), in bytes. -/
  /-- The soft limit on new descriptors (`RLIMIT_NOFILE`), if it is known. -/
  /-- The thread ends with the signal as its status. -/
  /-- The thread whose call is adding it. -/
  /-- The thread with which it began. This names it, as numbers are given again. -/
  /-- The threads that added to it since the program or process started, oldest first. -/
  /-- The value of `births` when it had become visible. -/
  /-- The waiters that its futex calls serve first, in this order. -/
  /-- The word that gets its number before it first runs. -/
  /-- The word to clear when the thread ends, or zero. -/
  /-- The XSAVE areas stored in frames of handlers. -/
  /-- Those among them that wait on several words. -/
  /-- Those that have left and may still own locks. -/
  /-- Those that wait, oldest first, and those that are queued but no longer wait. -/
  /-- Threads in calls that map or unmap pages, and where free pages may be in use meanwhile. -/
  /-- Threads that are adding a filter, and whether it is for all. -/
  /-- Threads that have joined a stop, or taken a signal to start one. CONT empties the list. -/
  /-- Threads that may have been woken for a signal that is gone, so a wait may end for nothing and
  /-- Threads that wait on futexes, oldest first. -/
  /-- Threads whose last wait has no reply, or only a refusal. -/
  /-- Threads with the numbers that their calls look up. -/
  /-- Until a call or an act gives it another state. -/
  /-- Until it is written or dropped. Loads may find its bytes. -/
  /-- Until its file grows. A copy is then `lost`. -/
  /-- Until the guard is removed. -/
  /-- What a long area held when Linux last updated it. -/
  /-- Where `mremap` may have left pages that `pages` does not show. No range is ever dropped. -/
  /-- While a call discards it. The old frame lingers. -/
  /-- While a call installs a guard. If the call starts again, it is `lost`. -/
  /-- While a call maps it, or reads it again. -/
  /-- While a call removes a guard. -/
  /-- With other threads about, it has made a call that the end of the process may cut or wait for.
  /-- With permission to use AMX tile data, the size that a new alternate stack must exceed. -/
  /-- With the calls that change the entries for a number, and those that wait. -/
  `deliverOrLeave` delivers. -/
  `isResident`. -/
  aboveStack : Bool
  access : Option Nat
  actions : Table Signo Sigaction
  adder : Option Nat
  addingFilter : List (Nat × Bool)
  address : U64
  address : U64
  allocHistory : List (AllocRequest × Option PageRange)
  altStack : AltStack
  args : List U64
  attrs : Attrs
  barriers : List Nat
  base : U64
  births : Nat
  body : FileBody
  boot : Boot
  born : Option Nat
  borrowed : Table Nat Bool
  bss : List PageRange
  byte : Nat → Byte
  bytes : List Byte
  c.begun == c.done && later.begun == c.begun + own
  call : Sysno
  calls : List FdCall
  carried over, and those `removed` are unmapped. -/
  children : List KnownChild
  children : UserRegs → Bool
  clearChildTid : U64
  cloexec : Option Bool
  copied : Bool
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  ended. -/
  ending : List KernelTask
  endsLate : Bool
  entries : List (Nat × Sysno)
  expectedFaults : List (U64 × Buffer)
  exposed : Bool
  family : Family
  fdLimit : Option Nat
  fds : Option FdTable
  file : U64
  files : FdFiles
  files : List FileMap
  files : Table Nat (Option OpenFile)
  filterAdders : List Nat
  firstThread : Nat
  flags : Bits 32
  flags : Option Nat
  forkAdvice : Table Nat ForkAdvice
  frame : Nat
  frames : List FrameRange
  fsgsbase : Bool
  futexQueue : List (Nat × FutexKey)
  gone : Bool
  groupExit : Option ExitStatus
  halting : List Nat
  hasFreed : Bool
  hasTiles : Bool
  holds : Nat
  if x.sharers.isEmpty then x.otherSpaces else ⟨x.vm, x.vdsoMap, x.sharers⟩ :: x.otherSpaces
  immovable : List FrameRange
  info : Table Nat FdInfo
  initialFrames : FrameRange
  inModel : Bool
  interruptedVdso : List SavedRegs
  inVfork : Bool
  isPrivate : Bool
  isRoot : Bool
  it. -/
  keepsIds : Bool
  key : FutexKey
  kind : Option FileKind
  la57 : Bool
  lastMapping : Table Nat Nat
  lastMasks : List (U64 × Option U64)
  lastStacks : List U64
  let space ← spaces.find? (·.users.any test)
  let usable := m.state == .normal
  let user ← space.users.find? test
  limit : U64
  locked : Table Nat Bool
  locksNew : Bool
  losses : Nat
  low : Nat
  lowestFds : Bool
  made : Nat
  madeBy : U64
  mask : Bits 32
  match m.state with
  maybeMapped : List PageRange
  names : Table Nat (Option Nat)
  neverWritable : Bool
  nextFrame : Nat
  nextMapping : Nat
  number : Nat
  number : Nat
  Only `execve` clears this. -/
  openFiles : OpenFiles
  othersHeld : Nat
  otherSpaces : List Space
  overtaken : Table Nat Nat
  owner : Option Nat
  pageCache : List FileMap
  pages : PageMap
  pages : PageRange
  parent : Option Nat
  pending : List SigInfo
  picked : Option SigInfo
  pid : U64
  piLocks : List PiLock
  programs : NextProgram → Bool
  pure { x with
  readings : List Reading
  recounted : Bool
  refusals : List Errno
  regs : UserRegs
  remapping : List (U64 × PageRange)
  restartBlock : Restart
  retries : List (Sysno × Nat)
  reused : List (Nat × List Nat)
  rightsExact : Table Nat Bool
  robustList : U64
  room : Option Nat
  rootStatus : Option ExitStatus
  rseq : U64
  rseqBytes : List Byte
  runEnds : List Nat
  savedAuxv : Auxv
  savedMask : Option U64
  savedXsave : List SavedRegs
  sealed : Table Nat Bool
  seam : Nat
  seccomp : SeccompFilter
  seeds : List (Nat × Option Nat)
  seen : FdSlots
  segment : Bool
  setChildTid : Option U64
  settled : Bool
  shared : Bool
  shared : Bool
  shared : Table Nat Bool
  sharers : List ProcessState
  sigpending : Bool
  size : Bits 30
  size : U64
  slots : FdSlots
  spuriouslyWoken : List Nat
  stack : MainStack
  state : PageState
  status : Option ExitStatus
  stopped : Bool
  table : Option FdTable
  taken : List SigInfo
  tasks : List KernelTask
  they may leave signals to other threads. -/
  thread : Nat
  thread : Nat
  threads : List Nat
  tid : U64
  tileGrant : Option U64
  timers : Table (Bits 32) TimerState
  top : Nat
  top : Nat
  touched : Table Nat Bool
  unborn : List U64
  unkillable : Bool
  unshared : U64
  users : List (Nat × Nat)
  users : List ProcessState
  vdso : PageRange
  vdsoEntries : List (U64 × Sysno)
  vdsoFile : Option Vdso
  vdsoMap : VdsoMap
  vm : Vm
  waiters : List Nat
  waitingOnMany : List Nat
  wakeFirst : List Nat
  when such pages grew. -/
  wokenFor : List (Signo × Nat)
  work : FdWork
  xfeatures : U64
  xsaveSize : Nat
  { o with files := .const none, losses := o.losses + 1 }
  { thread := thread, tid := tid, setChildTid := none, clearChildTid := clearChildTid
  { x with
  { x with groupExit := (x.groupExit.filter (·.nextProgram.isNone)).or (some status) }
  { x with tasks := x.tasks.map fun t => if t.thread == i then f t else t }
  | .discarding old => if m.readable then some old else none
  | .lazyFree => if m.readable && !m.executable then some m.frame else none
  | _ => none
  | again (number : U64) (args : List U64)
  | closes (first count : Nat)
  | copied (child : FdSlots)
  | count (value : Option Nat) (semaphore : Bool)
  | discarding (old : Nat)
  | droppable
  | errno (code : Errno)
  | faultIn (used : PageRange)
  | growStack (gained : PageRange)
  | guard
  | guarding
  | interrupted
  | inTransition
  | killProcess
  | killThread (signo : Signo)
  | lazyFree
  | live | free | unknown
  | lost
  | map (cause : SyscallArgs) (moved removed new : PageRange) (room : Option PageRange)
  | marks (first count : Nat)
  | modify (cause : SyscallArgs) (pages : PageRange)
  | normal
  | offset (position : Option Nat)
  | other
  | pastEnd
  | replaces (number : Nat)
  | returns | fills | copies
  | stream
  | thread (cause : SyscallArgs) (flags : U64)
  | trap (code : Bits 16)
  | unguarding
  | unknown
  | unmap (cause : SyscallArgs) (pages : PageRange)
  | watches (list : List Watch) (changes : Table Nat CallCount) (waits : CallCount)
  ⟨if ignored then SIG_IGN else SIG_DFL, 0#64, 0#64, 0#64⟩
  ⟨m.frame, usable && m.readable, usable && m.writable, usable && m.executable, m.lingers⟩
  ⟨x.vm, x.vdsoMap, x.current :: x.sharers⟩ :: x.otherSpaces
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Address spaces -/
/-! ## All processes -/
/-! ## Descriptors -/
/-! ## Pages -/
/-! ## Processes -/
/-! ## The current process -/
/-! What Linux keeps: frames, address spaces, and the processes that use each. -/
/-- `live` is open unless a call under way closes it, `free` unused unless one holds it. -/
/-- A call between its request and its reply. -/
/-- A child lacks the page, or finds zeros in it. -/
/-- A child that a process in the model made, and whose end sends SIGCHLD. -/
/-- A lock that inherits priorities, while threads are queued for it. -/
/-- A page that is not `normal` is not promised, whatever its rights. The states say for how long.
/-- A read under way, perhaps of a `signalfd`, with the table at its start and the signals taken. -/
/-- A stack for handlers (`sigaltstack`). -/
/-- All threads of the processes in the space, with those that are ending. -/
/-- An address space, and the processes that use it. `vfork` adds a user. -/
/-- An entry of an `epoll` list. If known, `turn` is the `gives` of the number when it was added,
/-- By page number. -/
/-- Bytes at an address that stand for registers. -/
/-- Calls that change something: how many began, and got a reply. -/
/-- Change the mappings of every space, but not the frames. -/
/-- Change the process that passes the test, if there is one. It becomes current. -/
/-- Children that Linux keeps for their parents, unless a wait under way has collected them. -/
/-- Consecutive frame numbers. -/
/-- Consecutive page numbers. -/
/-- Every thread has been told to end, except one whose `execve` is replacing the program. -/
/-- It is surely one mapping. -/
/-- Memory, as one address space sees it. -/
/-- None was under way, and only `own` calls have begun since. -/
/-- Pages that were mapped to a file from its page `offset` on, which was read into the frames from
/-- The first status stays, but a process can still be killed on its way to another program. -/
/-- The library that Linux maps into a process. -/
/-- The mappings of one address space, on its host. -/
/-- The process and its threads. -/
/-- The process of thread `i` becomes the current one. -/
/-- The stack of the main thread, which grows on demand (`Linux/Mm/Stack`). -/
/-- The state with these spaces, in which the first process that passes the test is current. -/
/-- The users of the space: its threads, and those of the sharers that are not dying. -/
/-- The whole state, arranged around the current process and its address space. -/
/-- What `restart_syscall` does. -/
/-- What a call does. New numbers come as the result (`returns`) or in a buffer (`fills`). `clone`
/-- What a futex wait or wake names. -/
/-- What a new program starts with. -/
/-- What all address spaces share. -/
/-- What descriptors share after `dup`. -/
/-- What happens in place of a call that is turned down before it starts, as by `seccomp`. -/
/-- What is followed by kind: nothing, the offset of a `memfd`, the count of an `eventfd`, or an
/-- What is known of an open descriptor. `access` is as `accessOf` gives it. -/
/-- What is known of the file and mark at each number. -/
/-- What is left without the current process. -/
/-- What Linux keeps for a thread, starting with its index in the model and its number in the
/-- What Linux keeps of its `Host`. -/
/-- What stays in the model. The rest is part of the world. A child of `vfork` stays at least until
/-- What the allocator is asked. -/
/-- What the threads share about signals. -/
/-- Where the vDSO is, and the calls to it. -/
@[expose] public section
`copies` until its reply, and then has the slots of the child. -/
`epoll` list. -/
`frame` on. -/
`unpromised`, `lingers` and `pageFault` say what an access finds. -/
abbrev FdSlots := Table Nat FdState
abbrev FrameRange := PageRange
abbrev NewFds := List (Nat × FdInfo)
abbrev onPid (id : U64) : (State → State) → State → State := onProcess (·.pid == id)
abbrev PageMap := Table Nat (Option UserPage)
abbrev PageMap.space (pages : PageMap) : AddressSpace :=
abbrev SeccompFilter := (number : Nat) → (args : List U64) → Option SeccompAction
abbrev Sigaction.initial (ignored : Bool) : Sigaction :=
abbrev ThreadGroup.dying (g : ThreadGroup) : Bool := g.groupExit.isSome
and `file` an index in `OpenFiles.files`. A wait under way may still report one that is `gone`. -/
def AltStack.disabled : AltStack := ⟨0#64, SS_DISABLE, 0#64⟩
def CallCount.begin (c : CallCount) (n : Nat) : CallCount := { c with begun := c.begun + n }
def CallCount.calmUntil (c later : CallCount) (own : Nat) : Bool :=
def CallCount.finish (c : CallCount) (n : Nat) : CallCount := { c with done := c.done + n }
def CallCount.none : CallCount := ⟨0, 0⟩
def Family.empty : Family := ⟨[], 0, []⟩
def FdFiles.of (info : Table Nat FdInfo) (top : Nat) : FdFiles := ⟨info, .const 0, .const 0, top⟩
def FdInfo.unknown : FdInfo := ⟨none, none, none⟩
def FdTable.of (slots : FdSlots) (files : FdFiles) : FdTable := ⟨slots, [], [], files⟩
def KernelTask.new (thread : Nat) (tid clearChildTid blocked : U64) : KernelTask :=
def MainStack.limitPages (s : MainStack) : Nat := s.limit.toNat / pageBytes
def MainStack.whole (s : MainStack) : Bool := s.top ≤ᵇ s.seam
def onEachVm (f : MmState → MmState) (x : State) : State :=
def onMm (f : MmState → MmState) (x : State) : State := { x with mm := f x.mm }
def onProcess (test : ProcessState → Bool) (f : State → State) (x : State) : State :=
def onProcessOf (i : Nat) : (State → State) → State → State := onProcess (·.threads.contains i)
def OpenFiles.empty : OpenFiles := ⟨.const none, .const none, 0, 0, []⟩
def OpenFiles.lose (o : OpenFiles) : OpenFiles :=
def Scope.alone : Scope := ⟨fun _ => false, fun _ => false⟩
def SeccompFilter.allowAll : SeccompFilter := fun _ _ => none
def setGroupExit (status : ExitStatus) (x : State) : State :=
def State.alone (x : State) : Bool := x.sharers.isEmpty && x.otherSpaces.isEmpty
def State.focus (x : State) (spaces : List Space) (test : ProcessState → Bool) : Option State := do
def State.mmUsers (x : State) : List Nat :=
def State.processes (x : State) : List ProcessState := x.spaces.flatMap (·.users)
def State.singleThreaded (x : State) : Bool := x.tasks.length == 1 && x.sharers.isEmpty
def State.space (x : State) : AddressSpace := x.pages.space
def State.spaces (x : State) : List Space :=
def State.spacesLeft (x : State) : List Space :=
def State.spaceThreads (x : State) : List Nat := (x.current :: x.sharers).flatMap (·.threads)
def State.task (x : State) (i : Nat) : KernelTask :=
def switchTo (i : Nat) : State → State := onProcessOf i fun x => x
def updateTask (i : Nat) (f : KernelTask → KernelTask) (x : State) : State :=
def UserPage.lingers (m : UserPage) : Option Nat :=
def UserPage.promised (m : UserPage) : Mapping :=
def Vdso.image (v : Vdso) : File := ⟨v.size.toNat, v.byte⟩
end X86.User.Linux
inductive AllocRequest
inductive FdState
inductive FdWork
inductive FileBody
inductive PageState
inductive Restart
inductive SeccompAction
it gives the address space back. -/
kernel. -/
module
namespace X86.User.Linux
public import X86User.Abi.Commands
public import X86User.Linux.Attr
public import X86User.Linux.Interface
public import X86User.Machine.KernelProg
structure AltStack where
structure Boot extends settings : Settings where
structure CallCount where
structure Family where
structure FdCall where
structure FdFiles where
structure FdInfo where
structure FdTable where
structure FileMap where
structure ForkAdvice where
structure Frames where
structure FutexKey where
structure KernelTask where
structure KnownChild where
structure MainStack where
structure MmState extends frames : Frames, vm : Vm
structure OpenFile where
structure OpenFiles where
structure PageRange where
structure PiLock where
structure ProcessState extends signals : Signals, group : ThreadGroup
structure Reading where
structure SavedRegs where
structure Scope where
structure Sigaction where
structure Signals where
structure Space where
structure State extends mm : MmState, vdsoMap : VdsoMap, current : ProcessState where
structure SyscallArgs where
structure ThreadGroup where
structure UserPage where
structure Vdso where
structure VdsoMap where
structure Vm where
structure Watch where

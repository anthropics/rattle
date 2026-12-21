-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Commands
public import X86User.Linux.Attr
public import X86User.Linux.Interface
public import X86User.Machine.KernelProg

/-! What Linux keeps: frames, address spaces, and the processes that use each. -/

@[expose] public section
namespace X86.User.Linux

/-- What a futex wait or wake names. -/
structure FutexKey where
  address : U64
  isPrivate : Bool
  mask : Bits 32

/-- A lock that inherits priorities, while threads are queued for it. -/
structure PiLock where
  key : FutexKey
  /-- As Linux counts it. It has not taken the lock while it is still waiting. None once it has
  ended. -/
  owner : Option Nat
  /-- Those that wait, oldest first, and those that are queued but no longer wait. -/
  (waiting leaving : List Nat)

structure Sigaction where
  (handler flags restorer mask : U64)

/-- What a new program starts with. -/
abbrev Sigaction.initial (ignored : Bool) : Sigaction :=
  ⟨if ignored then SIG_IGN else SIG_DFL, 0#64, 0#64, 0#64⟩

/-- A stack for handlers (`sigaltstack`). -/
structure AltStack where
  base : U64
  flags : Bits 32
  size : U64

def AltStack.disabled : AltStack := ⟨0#64, SS_DISABLE, 0#64⟩

/-- What `restart_syscall` does. -/
inductive Restart
  /-- Nothing is claimed. -/
  | unknown
  /-- It fails with EINTR, as after `rt_sigreturn`. -/
  | interrupted
  /-- It repeats this call, once. The registers must still hold `args`. -/
  | again (number : U64) (args : List U64)

inductive SeccompAction
  | errno (code : Errno)
  /-- SIGSYS, with this error number in its details. -/
  | trap (code : Bits 16)
  /-- The thread ends with the signal as its status. -/
  | killThread (signo : Signo)
  | killProcess
  /-- Nothing is claimed. -/
  | other
  deriving DecidableEq

/-- What happens in place of a call that is turned down before it starts, as by `seccomp`. -/
abbrev SeccompFilter := (number : Nat) → (args : List U64) → Option SeccompAction

def SeccompFilter.allowAll : SeccompFilter := fun _ _ => none

/-- What Linux keeps for a thread, starting with its index in the model and its number in the
kernel. -/
structure KernelTask where
  thread : Nat
  tid : U64
  /-- The word that gets its number before it first runs. -/
  setChildTid : Option U64
  /-- The word to clear when the thread ends, or zero. -/
  clearChildTid : U64
  /-- The head of the list of robust locks, or zero. -/
  robustList : U64
  /-- The area for restartable sequences, or zero. -/
  rseq : U64
  /-- The length and signature given with `rseq`. -/
  (rseqLen rseqSig : Bits 32)
  /-- What a long area held when Linux last updated it. -/
  rseqBytes : List Byte
  /-- Sets of signals: those held back, and those that `sigtimedwait` is waiting for. -/
  (blocked sigwaitSet : U64)
  /-- The set to block again after a call that waits under another. -/
  savedMask : Option U64
  altStack : AltStack
  /-- It has tried to use AMX tile data, with permission. -/
  hasTiles : Bool
  /-- It was woken or its mask changed, so it acts as if a signal were due until it has looked. -/
  sigpending : Bool
  /-- A call that waits under another mask let a signal in or changed the mask back, so
  `deliverOrLeave` delivers. -/
  recounted : Bool
  /-- It has looked for signals since it started. -/
  settled : Bool
  /-- With other threads about, it has made a call that the end of the process may cut or wait for.
  Only `execve` clears this. -/
  exposed : Bool
  restartBlock : Restart
  /-- How often in a row a `boundedChance` may still come, by call. -/
  retries : List (Sysno × Nat)
  attrs : Attrs
  seccomp : SeccompFilter
  /-- The threads that added to it since the program or process started, oldest first. -/
  filterAdders : List Nat

def KernelTask.new (thread : Nat) (tid clearChildTid blocked : U64) : KernelTask :=
  { thread := thread, tid := tid, setChildTid := none, clearChildTid := clearChildTid
    robustList := 0#64, rseq := 0#64, rseqLen := 0#32, rseqSig := 0#32, rseqBytes := []
    blocked := blocked, sigwaitSet := 0#64, savedMask := none, altStack := .disabled
    sigpending := false, recounted := false, settled := false, exposed := false
    hasTiles := false, restartBlock := .unknown, retries := [], attrs := []
    seccomp := .allowAll, filterAdders := [] }

/-- Bytes at an address that stand for registers. -/
structure SavedRegs where
  address : U64
  bytes : List Byte
  regs : UserRegs

/-! ## Descriptors -/

/-- What is known of an open descriptor. `access` is as `accessOf` gives it. -/
structure FdInfo where
  kind : Option FileKind
  access : Option Nat
  cloexec : Option Bool

def FdInfo.unknown : FdInfo := ⟨none, none, none⟩

abbrev NewFds := List (Nat × FdInfo)

/-- What is known of the file and mark at each number. -/
structure FdFiles where
  /-- It holds while the number is live and `steady`. -/
  info : Table Nat FdInfo
  /-- How many calls have given or marked the number. -/
  (gives marks : Table Nat Nat)
  /-- No number from here on is live. -/
  top : Nat

def FdFiles.of (info : Table Nat FdInfo) (top : Nat) : FdFiles := ⟨info, .const 0, .const 0, top⟩

/-- `live` is open unless a call under way closes it, `free` unused unless one holds it. -/
inductive FdState
  | live | free | unknown
  deriving DecidableEq

abbrev FdSlots := Table Nat FdState

/-- What a call does. New numbers come as the result (`returns`) or in a buffer (`fills`). `clone`
`copies` until its reply, and then has the slots of the child. -/
inductive FdWork
  | returns | fills | copies
  | replaces (number : Nat)
  | closes (first count : Nat)
  /-- It changes what `execve` closes. -/
  | marks (first count : Nat)
  | copied (child : FdSlots)

/-- A call between its request and its reply. -/
structure FdCall where
  thread : Nat
  work : FdWork
  /-- How many numbers it may have taken that do not show yet. -/
  holds : Nat
  /-- The most that other calls may have held at one time since the request. -/
  othersHeld : Nat
  /-- The slots at the request, but free ones used since are unknown, and a copy loses more
  (`doubt`). A call that closes starts from all free. -/
  seen : FdSlots
  /-- How often others may have closed or replaced what it installed there. -/
  overtaken : Table Nat Nat

structure FdTable where
  slots : FdSlots
  calls : List FdCall
  /-- Live numbers given again beside a close, oldest first, each with the threads that were closing
  it. -/
  reused : List (Nat × List Nat)
  files : FdFiles

def FdTable.of (slots : FdSlots) (files : FdFiles) : FdTable := ⟨slots, [], [], files⟩

/-- A read under way, perhaps of a `signalfd`, with the table at its start and the signals taken. -/
structure Reading where
  (thread fd : Nat)
  table : Option FdTable
  /-- How many records fit, if the reply shows them. -/
  room : Option Nat
  taken : List SigInfo

/-- Calls that change something: how many began, and got a reply. -/
structure CallCount where
  (begun done : Nat)

def CallCount.none : CallCount := ⟨0, 0⟩

def CallCount.begin (c : CallCount) (n : Nat) : CallCount := { c with begun := c.begun + n }

def CallCount.finish (c : CallCount) (n : Nat) : CallCount := { c with done := c.done + n }

/-- None was under way, and only `own` calls have begun since. -/
def CallCount.calmUntil (c later : CallCount) (own : Nat) : Bool :=
  c.begun == c.done && later.begun == c.begun + own

/-- An entry of an `epoll` list. If known, `turn` is the `gives` of the number when it was added,
and `file` an index in `OpenFiles.files`. A wait under way may still report one that is `gone`. -/
structure Watch where
  number : Nat
  (turn file : Option Nat)
  (events data : Nat)
  /-- The thread whose call is adding it. -/
  adder : Option Nat
  gone : Bool
  deriving DecidableEq

/-- What is followed by kind: nothing, the offset of a `memfd`, the count of an `eventfd`, or an
`epoll` list. -/
inductive FileBody
  | stream
  | offset (position : Option Nat)
  | count (value : Option Nat) (semaphore : Bool)
  /-- With the calls that change the entries for a number, and those that wait. -/
  | watches (list : List Watch) (changes : Table Nat CallCount) (waits : CallCount)

/-- What descriptors share after `dup`. -/
structure OpenFile where
  /-- The flags that `F_SETFL` sets. -/
  flags : Option Nat
  body : FileBody
  /-- Calls that set the flags, and those that may change the offset or count. -/
  (flagSets moves : CallCount)
  /-- It may outlive its first number. -/
  copied : Bool
  /-- Others may hold it, so nothing of it is sure. -/
  shared : Bool

structure OpenFiles where
  /-- The index of the file last put at a number, if the process made or opened it. -/
  names : Table Nat (Option Nat)
  /-- By index. None once it is surely closed, or lost. -/
  files : Table Nat (Option OpenFile)
  /-- The next index. -/
  made : Nat
  /-- How often all files were lost: others may have got them, or calls raced on a number. -/
  losses : Nat
  /-- Threads with the numbers that their calls look up. -/
  users : List (Nat × Nat)

def OpenFiles.empty : OpenFiles := ⟨.const none, .const none, 0, 0, []⟩

def OpenFiles.lose (o : OpenFiles) : OpenFiles :=
  { o with files := .const none, losses := o.losses + 1 }

/-! ## Pages -/

/-- Consecutive page numbers. -/
structure PageRange where
  (first count : Nat)

/-- Consecutive frame numbers. -/
abbrev FrameRange := PageRange

/-- Pages that were mapped to a file from its page `offset` on, which was read into the frames from
`frame` on. -/
structure FileMap where
  number : Nat
  file : U64
  pages : PageRange
  (offset frame : Nat)
  shared : Bool
  /-- It was made by `shmat`. -/
  segment : Bool
  /-- No page was ever writable, nor, if it is private, covered by a writable shared mapping. -/
  neverWritable : Bool

/-- A page that is not `normal` is not promised, whatever its rights. The states say for how long.
`unpromised`, `lingers` and `pageFault` say what an access finds. -/
inductive PageState
  | normal
  /-- While a call maps it, or reads it again. -/
  | inTransition
  /-- While a call discards it. The old frame lingers. -/
  | discarding (old : Nat)
  /-- While a call installs a guard. If the call starts again, it is `lost`. -/
  | guarding
  /-- While a call removes a guard. -/
  | unguarding
  /-- Until it is written or dropped. Loads may find its bytes. -/
  | lazyFree
  /-- Until the guard is removed. -/
  | guard
  /-- Until a call or an act gives it another state. -/
  | lost
  /-- Until its file grows. A copy is then `lost`. -/
  | pastEnd
  /-- For all but the vDSO, since Linux may clear it at any time. -/
  | droppable
  deriving DecidableEq

structure UserPage where
  frame : Nat
  (readable writable executable : Bool)
  state : PageState

def UserPage.lingers (m : UserPage) : Option Nat :=
  match m.state with
  | .lazyFree => if m.readable && !m.executable then some m.frame else none
  | .discarding old => if m.readable then some old else none
  | _ => none

def UserPage.promised (m : UserPage) : Mapping :=
  let usable := m.state == .normal
  ⟨m.frame, usable && m.readable, usable && m.writable, usable && m.executable, m.lingers⟩

/-- By page number. -/
abbrev PageMap := Table Nat (Option UserPage)

abbrev PageMap.space (pages : PageMap) : AddressSpace :=
  .ofFn fun page => (pages.get page).map (·.promised)

/-! ## Address spaces -/

structure SyscallArgs where

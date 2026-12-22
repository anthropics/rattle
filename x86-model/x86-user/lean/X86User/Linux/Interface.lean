



























   request is `changed`. -/
   request is a `threadId` or `timeout`.
  (args env : List (List Byte))
  (asked own shared : U64)
  (file interpreter : List Byte)
  (path file interpreter : List Byte)
  /-- `execve` drops the signals of timers only as the program starts. -/
  /-- `getpid`, `gettid` or `sched_yield` has this result. -/
  /-- `MADV_GUARD_INSTALL` starts again by itself. -/
  /-- `mremap` lets go of the files at its target before it moves pages there. -/
  /-- `sendmmsg` stops after a whole message, or goes on after a short one. -/
  /-- `setTimer` and `signal` in one step, or nothing if the number is no signal. -/
  /-- A `membarrier` command that concerns other processes has done its work. -/
  /-- A buffer to be filled. -/
  /-- A buffer whose first byte faults. -/
  /-- A buffer, by its contents. -/
  /-- A call fails after its first effects. -/
  /-- A call that could succeed fails, a call or fault starts again, or the signal queue is full. -/
  /-- A call that starts a thread or process failed, or will start again. -/
  /-- A call that was killed or met a fault has written to its buffers, or the vDSO to its stack. -/
  /-- A freed page has lost its bytes. -/
  /-- A page is not in memory. -/
  /-- A page that is not promised counts as mapped. -/
  /-- A place in a list of threads, locks or pages to visit. -/
  /-- A set, and those in it that are pending for the thread and for the process. -/
  /-- A signal is taken inside a function of the vDSO. -/
  /-- A signal stopped a function of the vDSO. -/
  /-- A signal takes effect as it is sent. -/
  /-- A signal that is due is not noticed yet. -/
  /-- A signal that the thread sent found the queue full. -/
  /-- A system call, `cut` if it is interrupted. Some calls get other arguments than the program
  /-- A thread that has ended is still found. -/
  /-- A timer of the process has changed or expired. -/
  /-- A wait ends with nothing to show for it. -/
  /-- A waiter leaves its queue and joins again. -/
  /-- A wake finds a file behind a word that is not promised. -/
  /-- An address in a shared mapping, by its place in the file. -/
  /-- An input to the allocator, for `count` pages at `hint`, or below `limit` if there is one. -/
  /-- Any thread may now take the signal that was picked for one. -/
  /-- Any thread may take it. -/
  /-- As `finished`, but the process starts a new program in the model. -/
  /-- As `openMapping`, for a System V segment. The reply also has its size. -/
  /-- BUS or SEGV for a page that cannot be brought in or written. -/
  /-- Calls by which a program can notice a signal. -/
  /-- Details such as the sender or an address. -/
  /-- Find the program to run. `more` has the folder and flags of `execveat`. -/
  /-- Futex calls of the process serve these waiters first, as under real-time policies. -/
  /-- How often something may happen again. -/
  /-- In one step it finds `old` and leaves `new`, both given by offsets in the file. -/
  /-- In the space of the thread it finds one mapping with these rights or, with none, a gap. -/
  /-- It finds whether no thread has a signal to take. If so, none was woken for nothing. -/
  /-- It goes on as another program. -/
  /-- It is delivered as queued. -/
  /-- It is delivered with this count. -/
  /-- It is dropped. -/
  /-- It takes a pending signal for a thread that reads it from a descriptor, and may look first.
  /-- Linux grows the stack in the space of the thread, where no step of the model does. -/
  /-- Loading will fail once the old program is gone. -/
  /-- Nothing else holds the address space of a thread that ends. -/
  /-- Nothing is claimed about what happens next. -/
  /-- Open the file behind `fd` for a mapping. The reply names the file, and says whether the call
  /-- Others can find the new process. -/
  /-- Others may have written buffers of the call. `input` is what it sends or polls, as it is
  /-- Read up to `size` bytes of `file` from `offset`, for a new mapping. The reply is empty only
  /-- RF is set in the frame of a handler. -/
  /-- Stores through these mappings may now change their files. -/
  /-- The `size` bytes at `a` end in mapping `number` and are to gain `gained` more of its file.
  /-- The allocator refused with `error`. The two totals are those wanted, in pages. -/
  /-- The bytes for each buffer that the request lets the world write. -/
  /-- The cause (`si_code`), or none if the details found no room. -/
  /-- The details of the signal that it takes, as queued. -/
  /-- The error code of a page fault. -/
  /-- The error number and padding, if a process (`sigqueue`) or seccomp filter gave them. -/
  /-- The file it asked about is now mapped, with this number and address, or will not be. -/
  /-- The kernel lacks a feature. -/
  /-- The kernel's number for a thread. The first thread has that of the process. -/
  /-- The limit of a wait. The reply says that the time is up. -/
  /-- The number for a new thread. -/
  /-- The pages to which the stack tries to grow, in turn. -/
  /-- The process group is orphaned. -/
  /-- The process is ending, and may have stored to files. -/
  /-- The process of the thread has let go of its memory, but not yet of its descriptors, and
  /-- The signal for which a thread was woken is gone. -/
  /-- The signal that the call brings on its caller. -/
  /-- The thread acts as if it had a signal to take, as when it is frozen. -/
  /-- The thread has made a process with this number, which runs as `thread` if it is in the
  /-- The thread has started `thread` in its process. The kernel numbers it `id`. -/
  /-- The thread has stayed on its processor. -/
  /-- The thread is ending in a call. The reply comes after the last effect of that call. -/
  /-- The thread stops with its process. -/
  /-- The thread will not return. It starts to end the process with this status or, with none, the
  /-- The world hears that the process starts to end. -/
  /-- These mappings have ended. -/
  /-- This and the next are as in `Launch`. -/
  /-- Until `execve`, a thread that stops late as the process dies may find the word at the
  /-- Where no row says so, Linux takes a number for a descriptor or changes the limit, or others
  /-- With the first page, if there is a choice. -/
  `clearChildTid` of another cleared. -/
  Act := WorldAction
  allows := KernelChoice.allows
  Answer := KernelChoice.Ans
  args : List (List Byte)
  at the end of the file. -/
  auxv : Auxv
  auxv : Auxv
  blocked : U64
  blocked : U64
  changed := .changed
  Choice := KernelChoice
  code : Option (Bits 32)
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  deriving DecidableEq
  descriptors : List Nat
  descriptors : List Nat
  fails : Bool
  fields : Bits 256
  fixedLayout : Bool
  fixedLayout : Bool
  gave, and a few requests are questions of the model (`External/Special`). -/
  hold a file. -/
  leaves the model. -/
  may fail once the old pages are gone. -/
  model. It has copies of these mappings, or with none it shares the address space. -/
  modelled := WorldAction.modelled
  Notice := Notice
  now. -/
  outputs : List (List Byte)
  process is dying while its call is `cut`. -/
  processDirected : Bool
  Program := NextProgram
  queued : Option (Bits 32 × Bits 32)
  Reply := Request.Reply
  Request := Request
  result : U64
  signal : Option Signo
  signo : Signo
  Status := ExitStatus
  taken : Option (List Byte)
  target : U64
  With no bytes, the file is mapped anew from the page at `a`. -/
  With signal zero it only looks. -/
  | .anyErrno, number => validErrno number
  | .bits width => Bits width
  | .bytes _ => List Byte
  | .bytes size, contents => contents.length == size
  | .chance _ => Bool
  | .errno _ _ | .anyErrno => Errno
  | .errno usual others, number => (usual :: others).contains number
  | .execve _ _ _ _ _ => OrError Executable
  | .faultCode _ => U64
  | .growth _ => List Nat
  | .growth lowest, pages => pages.all (lowest ≤ᵇ ·)
  | .openMapping _ _ _ _ _ => OrError U64 × Bool
  | .openSegment _ _ => OrError (U64 × U64)
  | .readMapping _ _ _ => List Byte
  | .releaseMappings _ | .syncAtExit | .abandon | .timeout _ _ _ | .changed _ _ => Unit
  | .replaced g => some g
  | .syscall _ _ _ => SyscallReply
  | .threadId => OrError U64
  | .uid => Bits 32
  | .unmodelled => false
  | .upTo _ | .cpu _ | .index _ | .retries => Nat
  | .upTo most, v | .cpu most, v | .index most, v => v ≤ᵇ most
  | .verdict _ _ _ => AllocVerdict
  | _ => none
  | _ => true
  | _, _ => true
  | abandon
  | allocRefused (purpose : AllocPurpose) (mapped resident : Nat) (error : Errno)
  | allow (first : Nat)
  | answered (call : Sysno) (result : U64)
  | anyErrno
  | barrier (kind : Nat)
  | batchIrregular
  | bits (width : Nat)
  | bytes (size : Nat)
  | call (call : Sysno)
  | chance (c : Chance)
  | changed (call : Request) (input : List Byte)
  | childVisible (id : U64)
  | countsAsMapped
  | cpu (last : Nat)
  | dropPick (process : U64)
  | dropWakes (process : U64) (calm : Bool)
  | endHeard
  | ending (status : Option ExitStatus)
  | errno (usual : Errno) (others : List Errno)
  | execDone
  | execve (path : List Byte) (args env : List (List Byte)) (more : List U64) (cut : Bool)
  | exited (code : Byte)
  | expire (process : U64) (timer : Bits 32) (state : TimerState) (g : SigInfo)
  | fails
  | failsLate
  | fault
  | faultCode (address : U64)
  | faultIn
  | featureMissing
  | fileAccess (file : U64) (old new : Bytes)
  | fileOffset (file offset : U64)
  | findPages (thread : Nat) (a size : U64) (prot : Option U64)
  | finished (status : ExitStatus)
  | forgetFds (process : U64)
  | forked (id : U64) (thread : Option Nat) (mappings : Option (List Nat))
  | futexRetry
  | growing (number : Nat) (a size gained : U64)
  | growStack (thread : Nat) (a : U64)
  | growth (lowest : Nat)
  | guardsRestart
  | halted
  | immediate (g : SigInfo)
  | index (last : Nat)
  | input (contents : List Byte)
  | insideVdso
  | killed (signal : Signo)
  | lastUser
  | lateEnd (process : U64)
  | lazyFreeReclaimed
  | mapped (place : Option (Nat × U64))
  | mappingsWritable (numbers : List Nat)
  | notMigrated
  | notResident
  | once
  | openMapping (size prot flags fd offset : U64)
  | openSegment (id flags : U64)
  | orphaned
  | output (size : Nat)
  | pagingError (thread : Nat) (signo : Signo) (code : Bits 32) (detail : Bits 256)
  | partialWrite
  | queueFull
  | readMapping (file offset : U64) (size : Nat)
  | refuse (error : Errno)
  | refused (call : Sysno)
  | releaseMappings (numbers : List Nat)
  | repeats (overrun : Bits 32)
  | replaced (g : NextProgram)
  | resumeFlag
  | retries
  | setTimer (process : U64) (timer : Bits 32) (state : TimerState)
  | sigaction (signal : Signo) (action : List Byte)
  | signal (process : U64) (g : SigInfo)
  | signalStolen
  | signalUnnoticed
  | sigpending
  | sigprocmask (how : Nat) (set : U64)
  | sigtimedwait (set : U64)
  | spuriousWake
  | spuriousWake (thread : Nat)
  | stack
  | stale
  | started (thread : Nat) (id : U64)
  | syncAtExit
  | syscall (call : Sysno) (args : List Arg) (cut : Bool)
  | take (thread : Nat) (found : Option TaskView) (signo : Signo)
  | targetFirst
  | threadExited
  | threadId
  | timeout (realtime absolute : Bool) (time : List Byte)
  | timersLinger
  | truncate (file : U64) (size : Nat)
  | uid
  | unmodelled
  | upTo (most : Nat)
  | value (v : U64)
  | vdsoInterrupted (call : Sysno)
  | verdict (hint count : Nat) (limit : Option Nat)
  | wakeFindsFile
  | wakeOrder (process : U64) (threads : List Nat)
  | zombieFound
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Choices -/
/-! ## Shared with the world -/
/-! The interface of Linux. A request and its reply show in one of four orders.
/-- An answer to a request for memory. -/
/-- The auxiliary vector: keys and values, without the final zeros. -/
/-- The file to load, its interpreter, the entries for `Launch.auxv` and the arguments, which for
/-- The reply to a system call. `result` is a value or an error. -/
/-- What `execve` found, and the signals that its caller blocks. -/
/-- What a call finds of the signals of its thread. -/
/-- What becomes of the signal of a POSIX timer once a thread has taken it. -/
/-- What is asked of the world for a thread. -/
/-- What may happen or not. -/
/-- What memory was wanted for. -/
/-- What the kernel tells the world about its own calls. -/
/-- What the specification leaves to Linux. Only `allows` limits an answer: the names and hints say
/-- What the world does to a process unasked. It has a name for each file. -/
/-- What the world may reply. -/
1. The request, then the reply.
2. The request marked `cut`, after the plain one or alone, then the reply: the call was interrupted.
3. A reply alone: the call ended without waiting for the earlier stores of the thread, or the
4. A request, plain or `cut`, and no reply: the process is dying, a timed wait ended early, or the
@[expose] public section
a script are those of the program that runs it. -/
abbrev Auxv := List (U64 × U64)
abbrev interface : Interface where
abbrev KernelChoice.Ans : KernelChoice → Type
abbrev Request.Reply : Request → Type
def ExitStatus.nextProgram : ExitStatus → Option NextProgram
def KernelChoice.allows : (c : KernelChoice) → c.Ans → Bool
def WorldAction.modelled : WorldAction → Bool
end X86.User.Linux
inductive AllocPurpose
inductive AllocVerdict
inductive Arg
inductive Chance
inductive ExitStatus
inductive KernelChoice
inductive Notice
inductive Request
inductive TimerState
inductive WorldAction
module
namespace X86.User.Linux
public import X86User.Abi.Errno
public import X86User.Abi.Signal
public import X86User.Abi.Sysno
public import X86User.Machine.Interface
structure Executable where
structure NextProgram where
structure SigInfo where
structure SyscallReply where
structure TaskView where
what it is for. -/

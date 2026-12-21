-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Errno
public import X86User.Abi.Signal
public import X86User.Abi.Sysno
public import X86User.Machine.Interface

/-! The interface of Linux. A request and its reply show in one of four orders.
1. The request, then the reply.
2. The request marked `cut`, after the plain one or alone, then the reply: the call was interrupted.
3. A reply alone: the call ended without waiting for the earlier stores of the thread, or the
   request is a `threadId` or `timeout`.
4. A request, plain or `cut`, and no reply: the process is dying, a timed wait ended early, or the
   request is `changed`. -/

@[expose] public section
namespace X86.User.Linux

/-! ## Shared with the world -/

inductive Arg
  | value (v : U64)
  /-- A buffer, by its contents. -/
  | input (contents : List Byte)
  /-- A buffer to be filled. -/
  | output (size : Nat)
  /-- A buffer whose first byte faults. -/
  | fault
  /-- An address in a shared mapping, by its place in the file. -/
  | fileOffset (file offset : U64)
  deriving DecidableEq

/-- What is asked of the world for a thread. -/
inductive Request
  /-- A system call, `cut` if it is interrupted. Some calls get other arguments than the program
  gave, and a few requests are questions of the model (`External/Special`). -/
  | syscall (call : Sysno) (args : List Arg) (cut : Bool)
  /-- Find the program to run. `more` has the folder and flags of `execveat`. -/
  | execve (path : List Byte) (args env : List (List Byte)) (more : List U64) (cut : Bool)
  /-- Open the file behind `fd` for a mapping. The reply names the file, and says whether the call
  may fail once the old pages are gone. -/
  | openMapping (size prot flags fd offset : U64)
  /-- As `openMapping`, for a System V segment. The reply also has its size. -/
  | openSegment (id flags : U64)
  /-- Read up to `size` bytes of `file` from `offset`, for a new mapping. The reply is empty only
  at the end of the file. -/
  | readMapping (file offset : U64) (size : Nat)
  /-- These mappings have ended. -/
  | releaseMappings (numbers : List Nat)
  /-- The process is ending, and may have stored to files. -/
  | syncAtExit
  /-- The thread is ending in a call. The reply comes after the last effect of that call. -/
  | abandon
  /-- The limit of a wait. The reply says that the time is up. -/
  | timeout (realtime absolute : Bool) (time : List Byte)
  /-- The number for a new thread. -/
  | threadId
  /-- Others may have written buffers of the call. `input` is what it sends or polls, as it is
  now. -/
  | changed (call : Request) (input : List Byte)
  deriving DecidableEq

/-- The reply to a system call. `result` is a value or an error. -/
structure SyscallReply where
  result : U64
  /-- The bytes for each buffer that the request lets the world write. -/
  outputs : List (List Byte)
  /-- The signal that the call brings on its caller. -/
  signal : Option Signo

/-- The auxiliary vector: keys and values, without the final zeros. -/
abbrev Auxv := List (U64 × U64)

/-- The file to load, its interpreter, the entries for `Launch.auxv` and the arguments, which for
a script are those of the program that runs it. -/
structure Executable where
  (file interpreter : List Byte)
  auxv : Auxv
  args : List (List Byte)
  /-- Loading will fail once the old program is gone. -/
  fails : Bool
  /-- This and the next are as in `Launch`. -/
  fixedLayout : Bool
  descriptors : List Nat

/-- What the world may reply. -/
abbrev Request.Reply : Request → Type
  | .syscall _ _ _ => SyscallReply
  | .execve _ _ _ _ _ => OrError Executable
  | .openMapping _ _ _ _ _ => OrError U64 × Bool
  | .threadId => OrError U64
  | .openSegment _ _ => OrError (U64 × U64)
  | .readMapping _ _ _ => List Byte
  | .releaseMappings _ | .syncAtExit | .abandon | .timeout _ _ _ | .changed _ _ => Unit

structure SigInfo where
  /-- The kernel's number for a thread. The first thread has that of the process. -/
  target : U64
  /-- Any thread may take it. -/
  processDirected : Bool
  signo : Signo
  /-- The cause (`si_code`), or none if the details found no room. -/
  code : Option (Bits 32)
  /-- Details such as the sender or an address. -/
  fields : Bits 256
  /-- The error number and padding, if a process (`sigqueue`) or seccomp filter gave them. -/
  queued : Option (Bits 32 × Bits 32)
  deriving DecidableEq

/-- What memory was wanted for. -/
inductive AllocPurpose
  | call (call : Sysno)
  | stack
  | faultIn

/-- What `execve` found, and the signals that its caller blocks. -/
structure NextProgram where
  (path file interpreter : List Byte)
  auxv : Auxv
  (args env : List (List Byte))
  blocked : U64
  fixedLayout : Bool
  descriptors : List Nat

inductive ExitStatus
  | exited (code : Byte)
  | killed (signal : Signo)
  /-- It goes on as another program. -/
  | replaced (g : NextProgram)

def ExitStatus.nextProgram : ExitStatus → Option NextProgram
  | .replaced g => some g
  | _ => none

/-- What the kernel tells the world about its own calls. -/
inductive Notice
  /-- A call that starts a thread or process failed, or will start again. -/
  | refused (call : Sysno)
  /-- A signal that the thread sent found the queue full. -/
  | queueFull
  /-- `MADV_GUARD_INSTALL` starts again by itself. -/
  | guardsRestart
  /-- The thread will not return. It starts to end the process with this status or, with none, the
  process is dying while its call is `cut`. -/
  | ending (status : Option ExitStatus)
  /-- The allocator refused with `error`. The two totals are those wanted, in pages. -/
  | allocRefused (purpose : AllocPurpose) (mapped resident : Nat) (error : Errno)
  /-- The thread has started `thread` in its process. The kernel numbers it `id`. -/
  | started (thread : Nat) (id : U64)
  | threadExited
  /-- The thread has made a process with this number, which runs as `thread` if it is in the
  model. It has copies of these mappings, or with none it shares the address space. -/
  | forked (id : U64) (thread : Option Nat) (mappings : Option (List Nat))
  /-- Others can find the new process. -/
  | childVisible (id : U64)
  /-- The process of the thread has let go of its memory, but not yet of its descriptors, and
  leaves the model. -/
  | finished (status : ExitStatus)
  /-- As `finished`, but the process starts a new program in the model. -/
  | execDone
  /-- The `size` bytes at `a` end in mapping `number` and are to gain `gained` more of its file.
  With no bytes, the file is mapped anew from the page at `a`. -/
  | growing (number : Nat) (a size gained : U64)
  /-- The file it asked about is now mapped, with this number and address, or will not be. -/
  | mapped (place : Option (Nat × U64))
  /-- Stores through these mappings may now change their files. -/
  | mappingsWritable (numbers : List Nat)
  /-- Calls by which a program can notice a signal. -/
  | sigaction (signal : Signo) (action : List Byte)
  | sigprocmask (how : Nat) (set : U64)
  | sigpending
  | sigtimedwait (set : U64)
  /-- A signal stopped a function of the vDSO. -/
  | vdsoInterrupted (call : Sysno)
  /-- A `membarrier` command that concerns other processes has done its work. -/
  | barrier (kind : Nat)

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Children
public import X86User.Linux.External.Marshal

/-! `wait4` and `waitid`. The world replies, as Linux could. -/

@[expose] public section
namespace X86.User.Linux

/-! ## Requests -/

/-- The children that a wait is for. -/
inductive WaitTarget
  | all
  | process (id : U64)
  /-- Zero is the group of the caller. -/
  | group (id : U64)
  /-- The process behind a descriptor, which is not known here. -/
  | pidfd
  deriving DecidableEq

structure WaitCall where
  call : Sysno
  target : WaitTarget
  options : U64
  (output usage : Arg)
  /-- The error for bad arguments. -/
  refused : Option Errno

/-- As a 32-bit number, -1 is any child, and other negative ones name a group. -/
def WaitTarget.ofWait4 (id : U64) : WaitTarget :=
  if id == 0xFFFFFFFF#64 then .all
  else if id.bit 31 then .group (0x100000000#64 - id)
  else if id == 0#64 then .group id else .process id

def WaitTarget.ofWaitid (kind : Nat) (id : U64) : WaitTarget :=
  if kind == P_ALL then .all
  else if kind == P_PID then .process id
  else if kind == P_PGID then .group id else .pidfd

def WaitTarget.mayFind (id : U64) : WaitTarget → Bool
  | .process named => named == id
  | _ => true

def waitOptions : U64 := WNOHANG ||| WUNTRACED ||| WCONTINUED ||| WNOTHREAD ||| WALL ||| WCLONE

def wait4Error (id options : U64) : Option Errno :=
  if !hasFlags options 0#64 waitOptions then some EINVAL
  else if id == 0x80000000#64 then some ESRCH else none

def waitidError (kind : Nat) (id options : U64) : Option Errno :=
  if hasFlags options 0#64 (waitOptions ||| WEXITED ||| WNOWAIT)
    && has options (WEXITED ||| WUNTRACED ||| WCONTINUED) && kind ≤ᵇ P_PIDFD
    && (kind == P_ALL || !id.bit 31) && (kind != P_PID || id != 0#64) then none
  else some EINVAL

def WaitCall.ofRequest : Request → Option WaitCall
  | .syscall .wait4 [.value id, room, .value options, usage] _ =>
    some ⟨.wait4, .ofWait4 id, options ||| WEXITED, room, usage, wait4Error id options⟩
  | .syscall .waitid [.value kind, .value id, room, .value options, usage] _ =>
    some ⟨.waitid, .ofWaitid kind.toNat id, options, room, usage, waitidError kind.toNat id options⟩
  | _ => none

/-! ## Replies -/

inductive ChildEvent
  | exited (code : Nat)
  | killed (signo : Signo) (dumped : Bool)
  | stopped
  /-- A stop that is, or may be, for a tracer. -/
  | trapped
  | continued

def ChildEvent.ofStatus (word : Nat) : ChildEvent :=
  if word == 0xFFFF then .continued
  else if word % 256 == 0x7F then .trapped
  else if word % 256 == 0 then .exited (word / 256)
  else if word <ᵇ 128 then .killed word false else .killed (word - 128) true

def ChildEvent.ofCode (code : Bits 32) (status : Nat) : Option ChildEvent :=
  [(CLD_EXITED, .exited status), (CLD_KILLED, .killed status false),
    (CLD_DUMPED, .killed status true), (CLD_TRAPPED, .trapped), (CLD_STOPPED, .stopped),
    (CLD_CONTINUED, .continued)].lookup code

def ChildEvent.fits (options : U64) : ChildEvent → Bool
  | .exited code => has options WEXITED && code <ᵇ 256
  | .killed signo dumped => has options WEXITED && validSigno signo && (!dumped || dumpsCore signo)
  | .stopped => has options WUNTRACED
  | .trapped => true
  | .continued => has options WCONTINUED

inductive WaitOutcome
  | nothing
  | found (child : U64) (event : Option ChildEvent)
  /-- The reply does not show whether or which. -/
  | hidden

def Arg.isOutput : Arg → Bool
  | .output _ => true
  | _ => false

/-- A buffer is full, or there is none. -/
def Arg.filledBy (bytes : List Byte) : Arg → Bool
  | .output size => bytes.length == size

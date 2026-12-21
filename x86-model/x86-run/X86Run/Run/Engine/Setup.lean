-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Linux.Monad
import X86User.Exec.Interp

/-! What is fixed during a run, and how numbers are drawn from a seed. -/
namespace X86.User
open Linux

/-- The call that makes the request. -/
def Linux.Request.call : Request → Sysno
  | .syscall call .. => call
  | .execve .. => .execve
  | .openMapping .. | .openSegment .. | .readMapping .. => .mmap
  | .releaseMappings _ => .munmap
  | .syncAtExit | .abandon => .exit_group
  | .timeout .. => .futex
  | .threadId => .clone
  | .changed q _ => q.call

def Linux.Request.cut : Request → Bool
  | .syscall _ _ cut | .execve _ _ _ _ cut => cut
  | _ => false

/-- Four bytes each. -/
def numbersIn (bytes : List Byte) (found : List Nat := []) : List Nat :=
  match bytes with
  | a :: b :: c :: d :: rest => numbersIn rest ((Bits.ofBytes 32 [a, b, c, d]).toNat :: found)
  | _ => found.reverse

/-- The host replies as for a system call. This is its reply as an answer to `q`, if it fits. For
`execve` the result is `fixedLayout`. A mapping may fail late, unless with EBADF or EPERM. -/
def Linux.SyscallReply.answer (a : SyscallReply) (q : Request) : Option q.Reply :=
  let orError {α} (y : Option α) : Option (OrError α) :=
    if isErrno a.result then some (.error (-a.result).toNat) else y.map .ok
  match q, a.outputs with
  | .syscall .., _ => a
  | .execve .., file :: linker :: bytes :: kept :: args =>
    let auxv := (List.range (bytes.length / 16)).map fun k =>
      (u64At bytes (16 * k), u64At bytes (16 * k + 8))
    orError (some ⟨file, linker, auxv, args, false, a.result == 1, numbersIn kept⟩)
  | .execve .., _ => orError none
  | .openMapping .., [] =>
    let late := isErrno a.result && ![EBADF, EPERM].contains (-a.result).toNat
    (orError (some a.result)).map (·, late)
  | .threadId, [] => orError (some a.result)
  | .openSegment .., [size] => orError (some (a.result, u64At size 0))
  | .readMapping .., [bytes] => guardThen (a.result.toNat == bytes.length) bytes
  | .releaseMappings _, _ | .syncAtExit, _ | .abandon, _ | .timeout .., _ | .changed .., _ =>
    some ()
  | _, _ => none

namespace Runner


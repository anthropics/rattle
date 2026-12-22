














      (u64At bytes (16 * k), u64At bytes (16 * k + 8))
    % (bound + 1)
    (orError (some a.result)).map (·, late)
    if isErrno a.result then some (.error (-a.result).toNat) else y.map .ok
    let auxv := (List.range (bytes.length / 16)).map fun k =>
    let late := isErrno a.result && ![EBADF, EPERM].contains (-a.result).toNat
    Option { a : UserMachineAction host.lastCore interface κ // a.Valid host kernel s }) := none
    orError (some ⟨file, linker, auxv, args, false, a.result == 1, numbersIn kept⟩)
    some ()
  (if bound < 2 ^ 30 then (splitmix64 seed >>> 2).toNat else randomNat seed (bound.log2 / 64 + 1))
  (setup.host.cfg.profile d).pick (setup.wish d)
  /-- A further reason to stop the run before the next step of the thread. -/
  /-- A step to take in place of the usual one of the interpreter. -/
  /-- A thread or process has this ID. -/
  /-- An error to give without asking the host. -/
  /-- Run whole instructions and write stores at once, where possible. This field and those
  /-- The answer to a choice of the kernel, given the steps taken so far. -/
  /-- The choices of the processor to take where the manuals allow both. -/
  /-- The host serves this many threads at a time. -/
  /-- The state without the signals that are left to other threads. -/
  /-- The thread, in this state, ends its turn early. -/
  below let a caller of `runCommand` explore other runs. -/
  divert : Option (∀ s : UserMachine interface κ, (thread : Nat) → (seed : UInt64) →
  fail : Request → (time : Nat) → (seed : UInt64) → Option U64 := fun _ _ _ => none
  fast : Bool := true
  host : UserConfig
  inUse : κ → U64 → Bool
  kernel : Kernel interface κ
  let orError {α} (y : Option α) : Option (OrError α) :=
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  lingers : κ → (thread : Nat) → Thread interface κ → (seed : UInt64) → Bool := fun _ _ _ _ => false
  match bytes with
  match q, a.outputs with
  maxThreads : Nat
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  objects : Option (UserMachine interface κ → (thread : Nat) → Option String) := none
  ownSignals : (thread : Nat) → κ → κ
  pick : κ → (time : Nat) → (seed : UInt64) → (c : KernelChoice) → c.Ans
  system : (hasTiles : Option Bool) → SystemRegs
  userMode : ∀ x, ThreadMode host x (system x)
  valid : host.Valid .manual
  wish : Choice → Bool
  x ^^^ (x >>> 31)
  | .changed q _ => q.call
  | .execve .. => .execve
  | .execve .., _ => orError none
  | .execve .., file :: linker :: bytes :: kept :: args =>
  | .openMapping .. | .openSegment .. | .readMapping .. => .mmap
  | .openMapping .., [] =>
  | .openSegment .., [size] => orError (some (a.result, u64At size 0))
  | .readMapping .., [bytes] => guardThen (a.result.toNat == bytes.length) bytes
  | .releaseMappings _ => .munmap
  | .releaseMappings _, _ | .syncAtExit, _ | .abandon, _ | .timeout .., _ | .changed .., _ =>
  | .syncAtExit | .abandon => .exit_group
  | .syscall .., _ => a
  | .syscall _ _ cut | .execve _ _ _ _ cut => cut
  | .syscall call .. => call
  | .threadId => .clone
  | .threadId, [] => orError (some a.result)
  | .timeout .. => .futex
  | 0 => 0
  | _ => false
  | _ => found.reverse
  | _, _ => none
  | a :: b :: c :: d :: rest => numbersIn rest ((Bits.ofBytes 32 [a, b, c, d]).toNat :: found)
  | words + 1 => randomNat seed words <<< 64 + (splitmix64 (seed + words.toUInt64)).toNat
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! What is fixed during a run, and how numbers are drawn from a seed. -/
/-- Four bytes each. -/
/-- The call that makes the request. -/
/-- The host replies as for a system call. This is its reply as an answer to `q`, if it fits. For
`execve` the result is `fixedLayout`. A mapping may fail late, unless with EBADF or EPERM. -/
def emptyOracle : KernelOracle interface := ⟨fun _ => none, 0, fun _ => none, none, []⟩
def Linux.Request.call : Request → Sysno
def Linux.Request.cut : Request → Bool
def Linux.SyscallReply.answer (a : SyscallReply) (q : Request) : Option q.Reply :=
def nextSeed (seed : UInt64) : UInt64 := seed + 0x9E3779B97F4A7C15
def numbersIn (bytes : List Byte) (found : List Nat := []) : List Nat :=
def randomNat (seed : UInt64) : (words : Nat) → Nat
def Setup.takes {κ : Type} (setup : Setup κ) (d : Choice) : Bool :=
def splitmix64 (x : UInt64) : UInt64 :=
def uniform (bound : Nat) (seed : UInt64) : Nat :=
end Runner
end X86.User
import X86User.Exec.Interp
import X86User.Linux.Monad
namespace Runner
namespace X86.User
open Linux
structure Setup (κ : Type) where
theorem uniform_le (bound seed) : uniform bound seed ≤ bound :=

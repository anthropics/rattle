









    (if oneCpu then drain else barrier (·.mmUsers) syncCore)
    demand (kind != MEMBARRIER_CMD_GET_REGISTRATIONS)
    drain
    else returnZero (barrier (·.processes.flatMap (·.threads)) (syncCore := false))
    fail (if expedited.contains kind then EPERM else EINVAL)
    if x.boot.nohzFull then fail EINVAL
    if x.boot.nohzFull then pure 0x3FE#64 else pure 0x3FF#64
    notify (.barrier kind)
    returnZero (modifyState fun y => { y with barriers := kind / 2 :: y.barriers })
    returnZero (privateBarrier (kind == MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE) oneCpu)
   MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE, MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ]
  [MEMBARRIER_CMD_GLOBAL_EXPEDITED, MEMBARRIER_CMD_PRIVATE_EXPEDITED,
  drain
  else
  else if expedited.any (2 * · == kind) then
  else if kind == MEMBARRIER_CMD_GLOBAL then
  else if kind == MEMBARRIER_CMD_GLOBAL_EXPEDITED then unmodelled
  else if kind == MEMBARRIER_CMD_QUERY then
  else if x.barriers.contains kind then
  if flags != 0 && !oneCpu then fail EINVAL
  inAnyOrder (membarrierIpi syncCore) (threads x) (threads x).length
  let again := kind == 2 * global && (← get).barriers.contains global
  let global := MEMBARRIER_CMD_GLOBAL_EXPEDITED
  let oneCpu := kind == MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ && flags == MEMBARRIER_CMD_FLAG_CPU
  let result ← orderThreads kind flags
  let x ← get
  let x ← get
  pure result
  request (.drainOther j)
  when (!again && [MEMBARRIER_CMD_GLOBAL, 2 * global].contains kind) do
  when ((← get).mmUsers.length != 1 || syncCore)
  when syncCore (request (.flushCode fun _ thread _ => thread == j))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `membarrier`. -/
/-- A barrier for the caller's address space. Aimed at `oneCpu`, it may reach no other thread. -/
/-- As far as threads can tell, the stores of each reach memory at some time during the call. -/
/-- Each command is one bit, and the query lists them. The command that registers for a barrier has
/-- Registering again does nothing. -/
/-- Thread `j` is drained. With `syncCore` it first drops the code it fetched early. -/
@[expose] public section
def barrier (threads : State → List Nat) (syncCore : Bool) : M Unit := do
def expedited : List Nat :=
def membarrier (kind flags : Nat) : M U64 := do
def membarrierIpi (syncCore : Bool) (j : Nat) : M Unit := do
def orderThreads (kind flags : Nat) : M U64 := do
def privateBarrier (syncCore oneCpu : Bool) : M Unit := do
end X86.User.Linux
missing under `nohzFull`. -/
module
namespace X86.User.Linux
public import X86User.Linux.Monad
twice its number. `MEMBARRIER_CMD_GLOBAL` orders all processes and needs no registering, but is

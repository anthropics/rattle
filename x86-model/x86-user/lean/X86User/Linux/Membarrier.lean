-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Monad

/-! `membarrier`. -/

@[expose] public section
namespace X86.User.Linux

/-- Thread `j` is drained. With `syncCore` it first drops the code it fetched early. -/
def membarrierIpi (syncCore : Bool) (j : Nat) : M Unit := do
  when syncCore (request (.flushCode fun _ thread _ => thread == j))
  request (.drainOther j)

/-- As far as threads can tell, the stores of each reach memory at some time during the call. -/
def barrier (threads : State → List Nat) (syncCore : Bool) : M Unit := do
  drain
  let x ← get
  inAnyOrder (membarrierIpi syncCore) (threads x) (threads x).length

/-- A barrier for the caller's address space. Aimed at `oneCpu`, it may reach no other thread. -/
def privateBarrier (syncCore oneCpu : Bool) : M Unit := do
  when ((← get).mmUsers.length != 1 || syncCore)
    (if oneCpu then drain else barrier (·.mmUsers) syncCore)

def expedited : List Nat :=
  [MEMBARRIER_CMD_GLOBAL_EXPEDITED, MEMBARRIER_CMD_PRIVATE_EXPEDITED,
   MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE, MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ]

/-- Each command is one bit, and the query lists them. The command that registers for a barrier has

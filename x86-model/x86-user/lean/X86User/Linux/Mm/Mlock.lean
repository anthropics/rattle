-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Touch

/-! Calls about where pages are kept: `mbind`, locking and `mincore`. -/

@[expose] public section
namespace X86.User.Linux

variable (A : Allocator) (cause : SyscallArgs)

/-- Advice on where to place pages. -/
def mbind (a size nodes : U64) (nodeBytes : Nat) : M Unit := do
  when (nodes != 0#64) (void (pinRead nodes nodeBytes))
  when (misaligned a) (failAmong EINVAL [EPERM])
  let x ← get
  demand (x.inSpace (.of a size) && x.anonymous (.of a size))
  askAllocator A cause (.of a size) ENOMEM [EPERM, EIO, EFAULT, EINVAL]

def setHomeNode (a size : U64) : M Unit := do
  failIf (misaligned a) EINVAL
  let x ← get
  demand (x.inSpace (.of a size) && x.anonymous (.of a size))
  modifyOrFail A cause (.of a size) [ENOENT, EINVAL, EOPNOTSUPP] fun x => x

/-- A failure may leave pages locked. -/
def mlock (a size : U64) (onFault : Bool) : M Unit := do
  let p := PageRange.around a size.toNat
  demand ((← get).inSpace p)
  modifyMm (setLocked p true)
  demandCopiesStay p
  askAllocator A cause p ENOMEM [EPERM, EAGAIN]
  when (!onFault) (faultIn A p)














      locked := if has flags MCL_CURRENT then .const true else x.locked
      locksNew := has flags MCL_FUTURE }
    { noteChange .munlockall nowhere x with locked := .const false, locksNew := false }
    { x with
    || !hasFlags flags 0#64 (MCL_CURRENT ||| MCL_FUTURE ||| MCL_ONFAULT)) EINVAL
  askAllocator A cause (.of a size) ENOMEM [EPERM, EIO, EFAULT, EINVAL]
  askAllocator A cause p ENOMEM [EPERM, EAGAIN]
  demand (!A.demandPaged)
  demand ((← get).inSpace p)
  demand (p.count * pageBytes <ᵇ 2 ^ 64)
  demand (x.inSpace (.of a size) && x.anonymous (.of a size))
  demand (x.inSpace (.of a size) && x.anonymous (.of a size))
  demandCopiesStay p
  failIf (!has flags (MCL_CURRENT ||| MCL_FUTURE)
  failIf ((← get).userEnd <ᵇ a.toNat + size.toNat) ENOMEM
  failIf (misaligned a) EINVAL
  failIf (misaligned a) EINVAL
  let p := PageRange.around a size.toNat
  let p := PageRange.around a size.toNat
  let p := PageRange.of a size
  let x ← get
  let x ← get
  modifyMm (setLocked p true)
  modifyMm fun x =>
  modifyOrFail A cause (.of a size) [ENOENT, EINVAL, EOPNOTSUPP] fun x => x
  modifyOrFail A cause nowhere [EPERM] fun x =>
  modifyOrFail A cause p [EINVAL] (setLocked p false)
  onFail (askAndVisit A cause EAGAIN [EFAULT] p) fun _ => havoc bytes p.count
  pin bytes p.count
  storeEach residency bytes p.count
  when (!onFault) (faultIn A p)
  when (has flags MCL_CURRENT) (demandCopiesStay everywhere)
  when (misaligned a) (failAmong EINVAL [EPERM])
  when (nodes != 0#64) (void (pinRead nodes nodeBytes))
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Calls about where pages are kept: `mbind`, locking and `mincore`. -/
/-- A failure may leave pages locked. -/
/-- Advice on where to place pages. -/
/-- It changes no rights and splits nothing. The pages it brings in are not counted, so the
/-- One byte for each page. -/
/-- The size must not wrap as it is rounded up. -/
@[expose] public section
allocator must not be `demandPaged`. -/
def mbind (a size nodes : U64) (nodeBytes : Nat) : M Unit := do
def mincore (a size bytes : U64) : M Unit := do
def mlock (a size : U64) (onFault : Bool) : M Unit := do
def mlockall (flags : U64) : M Unit := do
def munlock (a size : U64) : M Unit := do
def munlockall : M Unit :=
def residency : M Byte := do return Bits.ofBool 8 (!(← chance .notResident))
def setHomeNode (a size : U64) : M Unit := do
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.Mm.Touch
variable (A : Allocator) (cause : SyscallArgs)

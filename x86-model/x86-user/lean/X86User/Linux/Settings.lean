







    && 0 <ᵇ c.guard && STK_LIM.toNat ≤ᵇ c.stackRoom
    && 0 <ᵇ c.lowestPage && c.lowestPage ≤ᵇ gibPages
    && c.vdsoStack + 8 ≤ᵇ pageBytes && c.vvar * pageBytes ≤ᵇ KERNEL_IMAGE_SIZE
    extraStack := MAX_ARG_STRLEN / pageBytes, vdsoStack := 256, vvar := 6, nohzFull := false
    overflowUid := 65534, overflowGid := 65534 }
  (overflowUid overflowGid : Nat)
  /-- `execve` maps at most this many pages of stack beyond those that it is sure to map, unless the
  /-- A page at or above `mmap_min_addr` and `LSM_MMAP_MIN_ADDR`. -/
  /-- Linux has no call from this number up, but for x32. -/
  /-- Linux marked some processor at boot to run without the tick (`tick_nohz_full_enabled`), online
  /-- No processor that Linux counts as possible, even an absent one, has a higher number. -/
  /-- The bytes of stack that a function of the vDSO may use or reserve. -/
  /-- The mappings for data below the vDSO have no more pages, used or not. -/
  /-- The pages that stay free below a stack (`stack_guard_gap`). -/
  /-- What a user or group with no number in the namespace shows as (`overflowuid`). It counts
  calls : Nat
  extraStack : Nat
  first stack pointer is lower. For a script, Linux drops the first argument after copying it. -/
  guard : Nat
  lowestPage : Nat
  maxCpu : Nat
  nohzFull : Bool
  NR_syscalls ≤ᵇ c.calls && c.calls ≤ᵇ X32_SYSCALL_BIT
  only with `Launch.keepsIds`. -/
  or not. -/
  taskSize / 6 - c.guard * pageBytes - stackShift - stackJitter - brkShift
  vdsoStack : Nat
  vvar : Nat
  { maxCpu, calls := NR_syscalls, lowestPage := 16, guard := 256
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The numbers that depend on how Linux is built and booted. -/
/-- Files end by five sixths of the space. The last sixth holds the shifts of the heap and the
/-- Linux 6.18 as it is usually built. -/
/-- The second GiB, which `MAP_32BIT` searches, may be mapped. A gap keeps a buffer from running out
@[expose] public section
def Settings.stackRoom (c : Settings) : Nat :=
def Settings.usual (maxCpu : Nat) : Settings :=
def Settings.valid (c : Settings) : Bool :=
end X86.User.Linux
module
namespace X86.User.Linux
of a mapping into unreached stack. `execve` maps less than `STK_LIM` of stack. The vDSO's stack and
public import X86User.Abi.Elf
public import X86User.Abi.Limits
public import X86User.Abi.Sysno
stack, the gap, and this many bytes for the stack. -/
structure Settings where
the return address span at most two pages. -/

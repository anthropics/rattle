-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Elf
public import X86User.Abi.Limits
public import X86User.Abi.Sysno

/-! The numbers that depend on how Linux is built and booted. -/

@[expose] public section
namespace X86.User.Linux

structure Settings where
  /-- No processor that Linux counts as possible, even an absent one, has a higher number. -/
  maxCpu : Nat
  /-- Linux has no call from this number up, but for x32. -/
  calls : Nat
  /-- A page at or above `mmap_min_addr` and `LSM_MMAP_MIN_ADDR`. -/
  lowestPage : Nat
  /-- The pages that stay free below a stack (`stack_guard_gap`). -/
  guard : Nat
  /-- `execve` maps at most this many pages of stack beyond those that it is sure to map, unless the
  first stack pointer is lower. For a script, Linux drops the first argument after copying it. -/
  extraStack : Nat
  /-- The bytes of stack that a function of the vDSO may use or reserve. -/
  vdsoStack : Nat
  /-- The mappings for data below the vDSO have no more pages, used or not. -/
  vvar : Nat

























-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Numbers that Linux fixes, most of them for the address space. Sizes are in bytes unless pages
/-- `arch_align_stack` lowers an address by less than this, then aligns it to 16. -/
/-- A third of the space, rounded up to a page. -/
/-- Address randomization (ASLR) moves a base by less than this. -/
/-- ASLR lowers the stack by at most this (`STACK_RND_MASK`), before `stackJitter`. -/
/-- ASLR raises the heap by at most this (`arch_randomize_brk`). -/
/-- Linux keeps at least this above `mmap_base` (`SIZE_128M`). -/
/-- Linux may align a large mapping to this. -/
/-- Linux tries up to six files. On each, `binfmt_misc` may add two arguments and decline, and on
/-- One more than the last call of Linux 6.18. -/
/-- The entries that the auxiliary vector can hold (`AT_VECTOR_SIZE`). -/
/-- The pages below 47 bits. With four-level paging, user memory is all but the last. -/
/-- The pages in a GiB. `MAP_32BIT` searches the second GiB. -/
/-- The pages that `execve` maps below the strings (`stack_expand`). -/
/-- The pages under the longest transfer (`MAX_RW_COUNT`). -/
/-- The same below 56 bits, for five-level paging. -/
/-- The vDSO and its data, each no larger than the kernel. -/
/-- Two thirds of the space (`ELF_ET_DYN_BASE`), rounded down to a page. -/
@[expose] public section
abbrev addedArgs : Nat := 22
abbrev ARCH_MMAP_RND_BITS_MAX : Nat := 32
abbrev auxvEntries : Nat := 28
abbrev brkShift : Nat := 2 ^ 30
abbrev ELF_ET_DYN_BASE : Nat := 0x555555554000
abbrev hugePage : Nat := 2 ^ 21
abbrev KERNEL_IMAGE_SIZE : Nat := 2 ^ 30
abbrev maxPages : Nat := 2 ^ 44
abbrev maxShift : Nat := 2 ^ ARCH_MMAP_RND_BITS_MAX * 4096
abbrev minStackRoom : Nat := 2 ^ 27
abbrev NR_syscalls : Nat := 470
abbrev stackExpand : Nat := 32
abbrev stackJitter : Nat := 8192
abbrev stackShift : Nat := 0x3FFFFF * 4096
abbrev TASK_UNMAPPED_BASE : Nat := 0x2AAAAAAAB000
abbrev transferPages : Nat := 2 ^ 19
abbrev userPages : Nat := 2 ^ 35
abbrev vdsoRoom : Nat := 2 * KERNEL_IMAGE_SIZE
are named. -/
def gibPages : Nat := 2 ^ 18
def taskSize : Nat := 2 ^ 47 - pageBytes
end X86.User
five a script may add two more. -/
module
namespace X86.User
public import X86.Base.Address

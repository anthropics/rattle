-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address

/-! Numbers that Linux fixes, most of them for the address space. Sizes are in bytes unless pages
are named. -/

@[expose] public section
namespace X86.User

/-- The pages below 47 bits. With four-level paging, user memory is all but the last. -/
abbrev userPages : Nat := 2 ^ 35

/-- The same below 56 bits, for five-level paging. -/
abbrev maxPages : Nat := 2 ^ 44

def taskSize : Nat := 2 ^ 47 - pageBytes

/-- Two thirds of the space (`ELF_ET_DYN_BASE`), rounded down to a page. -/
abbrev ELF_ET_DYN_BASE : Nat := 0x555555554000

/-- A third of the space, rounded up to a page. -/
abbrev TASK_UNMAPPED_BASE : Nat := 0x2AAAAAAAB000

/-- The pages in a GiB. `MAP_32BIT` searches the second GiB. -/
def gibPages : Nat := 2 ^ 18

abbrev ARCH_MMAP_RND_BITS_MAX : Nat := 32

/-- Address randomization (ASLR) moves a base by less than this. -/
abbrev maxShift : Nat := 2 ^ ARCH_MMAP_RND_BITS_MAX * 4096

/-- `arch_align_stack` lowers an address by less than this, then aligns it to 16. -/
abbrev stackJitter : Nat := 8192

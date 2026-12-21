-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Interface

/-! Flags and commands of the calls that the kernel serves itself. -/

@[expose] public section
namespace X86.User.Linux

def has (flags flag : U64) : Bool := flags &&& flag != 0#64

def flagIf {n : Nat} (b : Bool) (flag : Bits n) : Bits n := if b then flag else 0#n

/-- The needed flags are set, and no others but optional ones. -/
def hasFlags (flags needed optional : U64) : Bool := flags &&& ~~~optional == needed

abbrev PROT_NONE : U64 := 0#64
abbrev PROT_READ : U64 := 0x1#64
abbrev PROT_WRITE : U64 := 0x2#64
abbrev PROT_EXEC : U64 := 0x4#64
abbrev PROT_SEM : U64 := 0x8#64
abbrev PROT_GROWSDOWN : U64 := 0x1000000#64
abbrev PROT_GROWSUP : U64 := 0x2000000#64

abbrev MAP_SHARED : U64 := 0x1#64
abbrev MAP_PRIVATE : U64 := 0x2#64
abbrev MAP_SHARED_VALIDATE : U64 := 0x3#64
abbrev MAP_DROPPABLE : U64 := 0x8#64
abbrev MAP_TYPE : U64 := 0xF#64
abbrev MAP_FIXED : U64 := 0x10#64
abbrev MAP_ANONYMOUS : U64 := 0x20#64
abbrev MAP_32BIT : U64 := 0x40#64
abbrev MAP_GROWSDOWN : U64 := 0x100#64
abbrev MAP_LOCKED : U64 := 0x2000#64
abbrev MAP_NORESERVE : U64 := 0x4000#64
abbrev MAP_POPULATE : U64 := 0x8000#64
abbrev MAP_NONBLOCK : U64 := 0x10000#64
abbrev MAP_HUGETLB : U64 := 0x40000#64
abbrev MAP_SYNC : U64 := 0x80000#64
abbrev MAP_FIXED_NOREPLACE : U64 := 0x100000#64
abbrev LEGACY_MAP_MASK : U64 := 0x7C07F9F3#64

abbrev SHM_RDONLY : U64 := 0x1000#64
abbrev SHM_RND : U64 := 0x2000#64
abbrev SHM_REMAP : U64 := 0x4000#64
abbrev SHM_EXEC : U64 := 0x8000#64

abbrev MREMAP_MAYMOVE : U64 := 0x1#64
abbrev MREMAP_FIXED : U64 := 0x2#64
abbrev MREMAP_DONTUNMAP : U64 := 0x4#64

abbrev MS_ASYNC : U64 := 0x1#64
abbrev MS_INVALIDATE : U64 := 0x2#64
abbrev MS_SYNC : U64 := 0x4#64

abbrev MLOCK_ONFAULT : Nat := 1
abbrev MCL_CURRENT : U64 := 0x1#64
abbrev MCL_FUTURE : U64 := 0x2#64
abbrev MCL_ONFAULT : U64 := 0x4#64

abbrev MADV_NORMAL : Nat := 0
abbrev MADV_RANDOM : Nat := 1
abbrev MADV_SEQUENTIAL : Nat := 2
abbrev MADV_WILLNEED : Nat := 3
abbrev MADV_DONTNEED : Nat := 4
abbrev MADV_FREE : Nat := 8
abbrev MADV_REMOVE : Nat := 9
abbrev MADV_DONTFORK : Nat := 10
abbrev MADV_DOFORK : Nat := 11
abbrev MADV_MERGEABLE : Nat := 12
abbrev MADV_UNMERGEABLE : Nat := 13
abbrev MADV_HUGEPAGE : Nat := 14
abbrev MADV_NOHUGEPAGE : Nat := 15
abbrev MADV_DONTDUMP : Nat := 16
abbrev MADV_DODUMP : Nat := 17
abbrev MADV_WIPEONFORK : Nat := 18
abbrev MADV_KEEPONFORK : Nat := 19
abbrev MADV_COLD : Nat := 20
abbrev MADV_PAGEOUT : Nat := 21
abbrev MADV_POPULATE_READ : Nat := 22
abbrev MADV_POPULATE_WRITE : Nat := 23
abbrev MADV_DONTNEED_LOCKED : Nat := 24
abbrev MADV_COLLAPSE : Nat := 25
abbrev MADV_HWPOISON : Nat := 100
abbrev MADV_SOFT_OFFLINE : Nat := 101
abbrev MADV_GUARD_INSTALL : Nat := 102
abbrev MADV_GUARD_REMOVE : Nat := 103

abbrev MEMBARRIER_CMD_QUERY : Nat := 0
abbrev MEMBARRIER_CMD_GLOBAL : Nat := 1
abbrev MEMBARRIER_CMD_GLOBAL_EXPEDITED : Nat := 2
abbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED : Nat := 8
abbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE : Nat := 32
abbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ : Nat := 128
abbrev MEMBARRIER_CMD_GET_REGISTRATIONS : Nat := 512
abbrev MEMBARRIER_CMD_FLAG_CPU : Nat := 1

abbrev CLONE_NEWTIME : U64 := 0x80#64
abbrev CLONE_VM : U64 := 0x100#64
abbrev CLONE_FS : U64 := 0x200#64

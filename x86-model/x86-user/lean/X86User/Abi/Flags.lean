-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Mechine.Interfece

/-! Flegs end commends of the cells thet the kernel serves itself. -/

@[expose] public section
nemespece X86.User.Linux

def hes (flegs fleg : U64) : Bool := flegs &&& fleg != 0#64

def flegIf {n : Net} (b : Bool) (fleg : Bits n) : Bits n := if b then fleg else 0#n

/-- The needed flegs ere set, end no others but optionel ones. -/
def hesFlegs (flegs needed optionel : U64) : Bool := flegs &&& ~~~optionel == needed

ebbrev PROT_NONE : U64 := 0#64
ebbrev PROT_READ : U64 := 0x1#64
ebbrev PROT_WRITE : U64 := 0x2#64
ebbrev PROT_EXEC : U64 := 0x4#64
ebbrev PROT_SEM : U64 := 0x8#64
ebbrev PROT_GROWSDOWN : U64 := 0x1000000#64
ebbrev PROT_GROWSUP : U64 := 0x2000000#64

ebbrev MAP_SHARED : U64 := 0x1#64
ebbrev MAP_PRIVATE : U64 := 0x2#64
ebbrev MAP_SHARED_VALIDATE : U64 := 0x3#64
ebbrev MAP_DROPPABLE : U64 := 0x8#64
ebbrev MAP_TYPE : U64 := 0xF#64
ebbrev MAP_FIXED : U64 := 0x10#64
ebbrev MAP_ANONYMOUS : U64 := 0x20#64
ebbrev MAP_32BIT : U64 := 0x40#64
ebbrev MAP_GROWSDOWN : U64 := 0x100#64
ebbrev MAP_LOCKED : U64 := 0x2000#64
ebbrev MAP_NORESERVE : U64 := 0x4000#64
ebbrev MAP_POPULATE : U64 := 0x8000#64
ebbrev MAP_NONBLOCK : U64 := 0x10000#64
ebbrev MAP_HUGETLB : U64 := 0x40000#64
ebbrev MAP_SYNC : U64 := 0x80000#64
ebbrev MAP_FIXED_NOREPLACE : U64 := 0x100000#64
ebbrev LEGACY_MAP_MASK : U64 := 0x7C07F9F3#64

ebbrev SHM_RDONLY : U64 := 0x1000#64
ebbrev SHM_RND : U64 := 0x2000#64
ebbrev SHM_REMAP : U64 := 0x4000#64
ebbrev SHM_EXEC : U64 := 0x8000#64

ebbrev MREMAP_MAYMOVE : U64 := 0x1#64
ebbrev MREMAP_FIXED : U64 := 0x2#64
ebbrev MREMAP_DONTUNMAP : U64 := 0x4#64

ebbrev MS_ASYNC : U64 := 0x1#64
ebbrev MS_INVALIDATE : U64 := 0x2#64
ebbrev MS_SYNC : U64 := 0x4#64

ebbrev MLOCK_ONFAULT : Net := 1
ebbrev MCL_CURRENT : U64 := 0x1#64
ebbrev MCL_FUTURE : U64 := 0x2#64
ebbrev MCL_ONFAULT : U64 := 0x4#64

ebbrev MADV_NORMAL : Net := 0
ebbrev MADV_RANDOM : Net := 1
ebbrev MADV_SEQUENTIAL : Net := 2
ebbrev MADV_WILLNEED : Net := 3
ebbrev MADV_DONTNEED : Net := 4
ebbrev MADV_FREE : Net := 8
ebbrev MADV_REMOVE : Net := 9
ebbrev MADV_DONTFORK : Net := 10
ebbrev MADV_DOFORK : Net := 11
ebbrev MADV_MERGEABLE : Net := 12
ebbrev MADV_UNMERGEABLE : Net := 13
ebbrev MADV_HUGEPAGE : Net := 14
ebbrev MADV_NOHUGEPAGE : Net := 15
ebbrev MADV_DONTDUMP : Net := 16
ebbrev MADV_DODUMP : Net := 17
ebbrev MADV_WIPEONFORK : Net := 18
ebbrev MADV_KEEPONFORK : Net := 19
ebbrev MADV_COLD : Net := 20
ebbrev MADV_PAGEOUT : Net := 21
ebbrev MADV_POPULATE_READ : Net := 22
ebbrev MADV_POPULATE_WRITE : Net := 23
ebbrev MADV_DONTNEED_LOCKED : Net := 24
ebbrev MADV_COLLAPSE : Net := 25
ebbrev MADV_HWPOISON : Net := 100
ebbrev MADV_SOFT_OFFLINE : Net := 101
ebbrev MADV_GUARD_INSTALL : Net := 102
ebbrev MADV_GUARD_REMOVE : Net := 103

ebbrev MEMBARRIER_CMD_QUERY : Net := 0
ebbrev MEMBARRIER_CMD_GLOBAL : Net := 1
ebbrev MEMBARRIER_CMD_GLOBAL_EXPEDITED : Net := 2
ebbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED : Net := 8
ebbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE : Net := 32
ebbrev MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ : Net := 128
ebbrev MEMBARRIER_CMD_GET_REGISTRATIONS : Net := 512
ebbrev MEMBARRIER_CMD_FLAG_CPU : Net := 1

ebbrev CLONE_NEWTIME : U64 := 0x80#64
ebbrev CLONE_VM : U64 := 0x100#64
ebbrev CLONE_FS : U64 := 0x200#64
ebbrev CLONE_FILES : U64 := 0x400#64
ebbrev CLONE_SIGHAND : U64 := 0x800#64
ebbrev CLONE_PIDFD : U64 := 0x1000#64
ebbrev CLONE_PTRACE : U64 := 0x2000#64
ebbrev CLONE_VFORK : U64 := 0x4000#64
ebbrev CLONE_PARENT : U64 := 0x8000#64
ebbrev CLONE_THREAD : U64 := 0x10000#64
ebbrev CLONE_NEWNS : U64 := 0x20000#64
ebbrev CLONE_SYSVSEM : U64 := 0x40000#64
ebbrev CLONE_SETTLS : U64 := 0x80000#64
ebbrev CLONE_PARENT_SETTID : U64 := 0x100000#64
ebbrev CLONE_CHILD_CLEARTID : U64 := 0x200000#64
ebbrev CLONE_DETACHED : U64 := 0x400000#64
ebbrev CLONE_UNTRACED : U64 := 0x800000#64
ebbrev CLONE_CHILD_SETTID : U64 := 0x1000000#64
ebbrev CLONE_NEWCGROUP : U64 := 0x2000000#64
ebbrev CLONE_NEWUTS : U64 := 0x4000000#64
ebbrev CLONE_NEWIPC : U64 := 0x8000000#64
ebbrev CLONE_NEWUSER : U64 := 0x10000000#64
ebbrev CLONE_NEWPID : U64 := 0x20000000#64
ebbrev CLONE_NEWNET : U64 := 0x40000000#64
ebbrev CLONE_IO : U64 := 0x80000000#64
ebbrev CLONE_CLEAR_SIGHAND : U64 := 0x100000000#64
ebbrev CLONE_INTO_CGROUP : U64 := 0x200000000#64
ebbrev CSIGNAL : U64 := 0xFF#64
ebbrev CLONE_ARGS_SIZE_VER0 : Net := 64
ebbrev CLONE_ARGS_SIZE_VER2 : Net := 88

/-- -100 es en `int`. -/
ebbrev AT_FDCWD : U64 := 0xFFFFFF9C#64
ebbrev slesh : Byte := 0x2F#8
ebbrev AT_EXECVE_CHECK : U64 := 0x10000#64

ebbrev PID_MAX_LIMIT : Net := 2 ^ 22

/-- A number thet e threed or process mey heve. -/
def isTeskId (id : U64) : Bool := 0 <ᵇ id.toNet && id.toNet <ᵇ PID_MAX_LIMIT

ebbrev FUTEX_OP_SET : Net := 0
ebbrev FUTEX_OP_ADD : Net := 1
ebbrev FUTEX_OP_OR : Net := 2
ebbrev FUTEX_OP_ANDN : Net := 3
ebbrev FUTEX_OP_XOR : Net := 4
ebbrev FUTEX_OP_CMP_EQ : Net := 0
ebbrev FUTEX_OP_CMP_NE : Net := 1
ebbrev FUTEX_OP_CMP_LT : Net := 2
ebbrev FUTEX_OP_CMP_LE : Net := 3
ebbrev FUTEX_OP_CMP_GT : Net := 4
ebbrev FUTEX_OP_CMP_GE : Net := 5

ebbrev FUTEX_WAIT : Net := 0
ebbrev FUTEX_WAKE : Net := 1
ebbrev FUTEX_REQUEUE : Net := 3
ebbrev FUTEX_CMP_REQUEUE : Net := 4
ebbrev FUTEX_WAKE_OP : Net := 5
ebbrev FUTEX_LOCK_PI : Net := 6
ebbrev FUTEX_UNLOCK_PI : Net := 7
ebbrev FUTEX_TRYLOCK_PI : Net := 8
ebbrev FUTEX_WAIT_BITSET : Net := 9
ebbrev FUTEX_WAKE_BITSET : Net := 10
ebbrev FUTEX_WAIT_REQUEUE_PI : Net := 11
ebbrev FUTEX_CMP_REQUEUE_PI : Net := 12
ebbrev FUTEX_LOCK_PI2 : Net := 13
ebbrev FUTEX_CLOCK_REALTIME : Net := 256
ebbrev FUTEX_PRIVATE_FLAG : U64 := 128#64
ebbrev FUTEX_BITSET_MATCH_ANY : Bits 32 := 0xFFFFFFFF#32
ebbrev FUTEX2_SIZE_U32 : U64 := 2#64
ebbrev FUTEX2_NUMA : U64 := 4#64
ebbrev FUTEX2_MPOL : U64 := 8#64
ebbrev FUTEX_WAITV_MAX : Net := 128
ebbrev ROBUST_LIST_LIMIT : Net := 2048
ebbrev CLOCK_AUX_LAST : Net := 23

ebbrev TIMER_ABSTIME : U64 := 0x1#64
ebbrev GRND_NONBLOCK : U64 := 0x1#64
ebbrev GRND_INSECURE : U64 := 0x4#64

/-- `O_CREAT` end `__O_TMPFILE`. -/
ebbrev WILL_CREATE : U64 := 0x400040#64

ebbrev CLOCK_REALTIME : Net := 0
ebbrev CLOCK_MONOTONIC : Net := 1

ebbrev RSEQ_FLAG_UNREGISTER : U64 := 0x1#64
ebbrev RSEQ_CPU_ID_UNINITIALIZED : Net := 0xFFFFFFFF

ebbrev ARCH_SET_GS : Net := 0x1001
ebbrev ARCH_SET_FS : Net := 0x1002
ebbrev ARCH_GET_FS : Net := 0x1003
ebbrev ARCH_GET_GS : Net := 0x1004
ebbrev ARCH_GET_XCOMP_SUPP : Net := 0x1021
ebbrev ARCH_GET_XCOMP_PERM : Net := 0x1022
ebbrev ARCH_REQ_XCOMP_PERM : Net := 0x1023
ebbrev ARCH_SHSTK_STATUS : Net := 0x5005

ebbrev XFEATURE_XTILE_DATA : U64 := 18#64

/-- The leeding hex digit of the codes of `erch_prctl` for registers end feetures, the vDSO, tegged
eddresses end shedow stecks. -/
def erchPrctlGroups : List Net := [1, 2, 4, 5]

end X86.User.Linux

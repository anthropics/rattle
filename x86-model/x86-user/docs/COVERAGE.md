# What is not covered

The main cases: a program that meets none of them may still be left out. `loadable` and `Modelled` decide. See also U1–U13 in `CLAIM.md`. No C library's start-up is claimed to be `Defined`.

An access is *promised* if `State.space` grants it, and *sure to fault* if `mustFault` holds. A *free* page is unmapped in the model. To *pass on* memory is to give it to a call. To *discard*, *wipe* or *guard* pages is `madvise`, as is *freeing* where listed with these, and to *protect* them is `mprotect`. *Unreached* stack is free pages to which the main stack may grow (`mayGrowTo`). Lines that ask for promised memory spare touching it, and copies by Linux where room is sure (The main stack). *Beside* means at the same time as.

## Files that are not `loadable`

- 32-bit programs.
- Files that do not fit in every layout (`fitsWith`): fixed ones past about 106 TiB, movable ones that pass about 5 TiB with their alignment and interpreter. Fixed files in page zero. Files whose first segment has no bytes of the file. An empty segment above the rest, in a fixed file or a program with an interpreter. Movable files, other than programs with an interpreter, whose first segment is not the lowest or, in a program with no alignment past a page, starts inside a page. An entry point past the last segment.
- Files whose interpreter is itself on this list, or is fixed and may meet them, gaps included, or the stack (`sparedBy`). Fixed files that reach from the addresses of a movable interpreter to about 5 TiB, unless it starts at zero (`leavesRoom`).
- A stack limit that, in whole pages, does not exceed what may lie above the first stack pointer (`Launch.aboveRsp`).

The claim also needs `Host.Valid`: valid settings (such as a gap below the stack), a `UserConfig.Valid` setup (such as processors with the same `featureLeaves`), no AMD family 15h, a vDSO whose symbols name its entries (`Vdso.valid`), and RDTSC on if `Vdso.entries` has clocks.

## Programs that are not `Defined`

### Code

- What is stuck in user code (`../../x86/docs/COVERAGE.md`), such as a transaction that starts.
- INT3 or INT 3 with a prefix, or written by another thread as it traps.
- Reading, writing or passing on a segment that is only executable, giving it `PROT_EXEC` again, and INT3, IRET or a protection fault there.
- Any other INT n, INT1, CLI, STI, ports, MWAIT, a SYSENTER that does not fault, entering an enclave, withdrawing rights to key 0 in PKRU, and a misaligned locked access where Linux watches for it.
- Reading segment descriptors, even by loading a selector, but for the IRET of `iret` in `Linux/Kernel` under `UserConfig.linuxGdt` (.NET after exceptions).
- A call while single-stepping.
- SMSW, SGDT, XGETBV, XEND and their kin, where they raise a protection fault.
- Running code that changed while it was executable, with no `membarrier` (SYNC_CORE), `mprotect` that leaves no mapping of it executable (or removes write from its private page), serializing instruction of the same thread, or start of that thread or program in between. A return from a handler does not count. Lighter rules, as for a thread's own stores, are in `../../x86/docs/CLAIM.md` (A21) and `CLAIM.md` (L20).

### Calls

Calls, commands and arguments that `Linux/` neither carries out nor fails, unless a seccomp filter turns them down. Of the 366 calls that Linux 6.18 implements, 46 have no entry at all. Examples, missing in whole or part:

- `ptrace`, `io_setup`, `io_uring`, `perf_event_open`, `bpf`, `userfaultfd`, `vmsplice`, `futex_wait`, `futex_wake`, `futex_requeue`, and `process_vm_writev` to a thread or another process in the model,
- most of `ioctl`, commands of `fcntl` from 1039 up, some of `prctl` and `arch_prctl`, most personalities, names from `PROCMAP_QUERY`, binary options of `mount`,
- getting a socket outside `socketFamilies`, options outside `socketOptions` (but for `SO_PEERPIDFD` and setting `SO_ATTACH_FILTER`), `recvmmsg` with `MSG_OOB`, receiving with `MSG_SOCK_DEVMEM`, sending with `MSG_ZEROCOPY` or `MSG_PROBE`,
- shadow stacks, a `pkey_alloc` that succeeds, `pkey_mprotect`, merging of pages, using the expedited global `membarrier` or listing its registrations,
- `PROT_EXEC` alone, other `PROT` bits in `mmap`, `MAP_GROWSDOWN`, `MAP_DROPPABLE` with `MAP_LOCKED`, `MFD_HUGETLB`, `SHM_HUGETLB`, a `MAP_HUGETLB` that succeeds or, with `MAP_FIXED`, is not in whole pages of 2 MiB, `mremap` flags without `MREMAP_MAYMOVE`,
- most of `PR_SET_MM`, `AT_EXECVE_CHECK`, and `clone3` with chosen numbers, a time namespace or a control group for a thread,
- numbers from 470 up that are below `Settings.calls`, and the 548 from `X32_SYSCALL_BIT` up (or `Settings.calls`, if more), which may name x32 calls. `Launch.seccomp` can give ENOSYS for those that the kernel lacks (L14). Other numbers of no call give ENOSYS (`unassigned`).

### Arguments

- A bad pointer, unless each page of the buffer is promised or sure to fault, and stays so meanwhile. Covered all the same: a probe by `rt_sigprocmask` with a bad `how`, a private futex wake, and what Futexes below exempts.
  - If the bad buffer goes to the world, it must be a `Param.buffer` whose first byte faults, even for reading if it is `inout`. Only its first 2 GiB count. The path of `execve` must fault at once too.
  - Even so, most bad pointers are not `Defined` for words that `clone` and `clone3` fill, `rseq`, `mincore`, locks that inherit priorities, what `futex_waitv` waits on, `mbind`, the vectors of `execve`, details for `pidfd_send_signal`, `PROCMAP_QUERY`, options of `mount`, filters, what pairs (`iovec`) name, received addresses, options and their lengths, signal masks for waits on descriptors, and headers or sizes that the model unpacks.
- A read-only `inout` argument, such as the time limit of `recvmmsg`. Covered: that of `select`, `pselect6` or `ppoll`, if all of it is promised for reading and a store to each of its pages is sure to fault until the call returns (`withTimeLeft`).
- A count, read as unsigned, that runs past promised memory. Covered: `select` over 1024, which is cut to the table of descriptors.
- Pairs, a header, an address length or a time limit that overlap what is read or received. Receiving with the header, length or limit in a shared mapping.
- An address past the end of user memory (47 bits, or 56 with five-level paging), or a range that reaches it, in many calls, such as `arch_prctl`.
- Entering a restartable sequence (setting `rseq_cs`), or leaving `rseq_cs` set after one. An `rseq` area that serves two threads, has flags set or cannot be written, or one of over 32 bytes that the program changes.

### Pinned buffers

- Unmapping, moving, replacing or, unless it follows a file or is `alwaysReadOnly`, discarding memory that Linux has pinned, as for a call, or withdrawing the right it needs.
- Writing it, but for the data of `write`, `send` and most of their kin, the list of `poll` and most of what a world call outside the vDSO only fills, if it could never be run (`pinData`). These need a world that describes `changed`. The time of a futex wait (but see Signals) or `sigtimedwait` and aligned pointers for `execve` that still name strings may change too. A locked instruction that changes nothing in an input is not a write.
- Running memory that a call may be filling, updating it by a locked instruction that may change a value (`lock or` of zero cannot), or passing it on. Covered: passing it on as data to send or, if it is filled under `pinData`, a list to poll, and two calls that both fill it under `pinData`.
- Passing a call bytes, other than the word of a futex, that the world or another process can cut off or, unless they are such data, write meanwhile.

This holds even where Linux copes. Among threads it is met by `unsetenv`, or a `setenv` that frees, beside `posix_spawn`, one variable for all callers of `time`, and unmapping what was sent, or reusing its `iovec` or `msghdr`, before the call has returned or gone on to a later message.

### Pages

- An access that is neither promised nor sure to fault, as while another thread changes the page, maps over it or, unless it follows a file, discards it (but for a load from anonymous memory). Where zeros are mapped over a range that `staysData`, that leaves only a store to the old page, or passing it on.
- Touching or passing on a free page while another thread may map or unmap it.
- Mapping or discarding a file or shared memory, or `shmdt`, while another thread changes the same pages.
- Touching a page on which guarding stopped midway, until it is guarded, unmapped or mapped anew.
- Some uses of pages that a failed call may have left half changed, until they are mapped anew.
- Uses of a page given up by `MADV_FREE` that `Linux/Mm/Freed` does not serve, such as running it, any use while it is executable, and most ways of passing it on. A call that fills part of it pins all of it.
- A fixed mapping (not `MAP_FIXED_NOREPLACE`) where the vDSO or the stack may be, on pages that the program has not mapped, as PHP and some sanitizers make. With a vast stack limit or none, the vDSO may lie as low as 5 TiB (`ProcessImage.foundAt`), less what the files take.
- Mapping, locking or `mbind` in page zero. `mseal` of a System V segment.
- Unless the first page of the source is `surelyUnmapped` or sealed, `mremap` to an address that is not aligned, or of a range with a hole (but for growing with no flags or shrinking a mapped file).

### Advice

Removing guards counts as guarding, `set_mempolicy_home_node` as `mbind`.

- `mbind` over a hole, or discarding, freeing or guarding over one that is not `surelyFree`.
- Guarding or `mbind` on mapped files and shared memory.
- Using a page loaded from a file once it was discarded, unless it was `alwaysReadOnly`.
- `MADV_REMOVE` from a hole or past one shared mapping. `MADV_MERGEABLE`, `MADV_HWPOISON` and `MADV_SOFT_OFFLINE`, unless of no bytes.
- On pages that were loaded, are main stack or droppable, or are sealed and show no file:
  - `mremap` (but for growing with no flags, or from a sealed page), and using what such growth gains,
  - discarding, `MADV_REMOVE`, freeing, guarding, wiping and `mbind`, except on pages of `Vm.bss` that are not sealed. Covered: discarding what was loaded from a file, and discarding, freeing or guarding a range of unsealed stack.

### The main stack

It starts at `MainStack.low`, 128 KiB below the lowest page of the arguments and up to `Settings.extraStack` pages more, or at the first stack pointer if that is lower (less if the limit is small). Touching unreached stack grows it, and passing it on may. Room to grow is sure (`mustGrowTo`) unless the page is past the limit counted from the top, as it may be after a call that may split the stack, below `lowestPage`, below a `maybeMapped` range, or within `Settings.guard` pages above one or above a mapping whose rights are not known. A mapping that lands or grows below it, as after a large `realloc` with no vDSO between, takes room away.

- Touching, passing on or remapping a hole in it.
- Touching unreached stack once the lowest page was unmapped, replaced or not inherited, unless the next page left is one that the stack gained and kept, with no hole on the way (`liftStack`). No room is sure then.
- Using pages gained while the rights of the lowest page were in doubt, as when another thread protects it or maps over it, until they are protected.
- Passing on unreached stack, other than to a probe by `rt_sigprocmask`, or placing a frame or the stack of the vDSO there, unless that is sure to fault, or the room stays sure, and the lowest page is not removed, while Linux holds it. A frame or buffer that Linux fails for lack of memory, or for another limit, ends the claim (L18).
- Giving it a different soft limit, other than from the only thread in its address space. Setting stack limits by the number of another thread or process.

### Mapped files

A mapping is what one call made, or a run of its pages that were discarded and read again. A shared one is writable once any of its pages is, and keeps all its pages until the last is unmapped. A private one counts as ever writable once a writable shared one covers any of its pages. Shared ones, and private ones that were never writable, *follow* the file.

- Storing to, running or passing on a page wholly past the end of the file, or loading while a call protects it. Other loads fault or get any value.
- Using a page of a private mapping, even a written copy, until it is discarded with no writer mapped:
  - once a process in the model has had that page in a writable shared mapping beside it,
  - if the mapping was ever writable, once anyone has written to that page of the file or grown the file over it.
- Growing other than whole mappings, or moving one to a fixed place or with `MREMAP_DONTUNMAP`. Some forms of `mremap` from size zero.
- `shmdt` at the start of a mapped file, but for a segment that is still whole and that only `shmat` maps.

### Signals

- Editing the selectors in the frame of a handler, the pointer to its XSAVE area, or more of that area than the x87 and SSE registers. Making a frame by hand.
- Saving tile data for a handler (`hasTiles`).
- `sigqueue` with a code outside `queueCodes` and `isOwnCode`, and `pidfd_send_signal` with one outside `queueCodes` or a negative descriptor, as `PIDFD_SELF`.
- Calls of `restart_syscall` by the program. Freeing or changing the time of a wait that may restart, as after a stop or a signal that it does not handle.

### Threads and processes

- Starting a thread with no stack or outside `isThreadClone`. Giving it its own descriptors, even after the others were joined.
- Ending a thread, even by `execve`, whose word to clear is misaligned, or neither promised nor sure to fault, if its address space has another thread or a shared mapping.
- Children that share handlers. `CLONE_VM` or `CLONE_VFORK` without the other. A child in the model, which every child of `vfork` is, with `CLONE_NEWPID` or once any thread, even before `execve`, has unshared or joined a PID namespace, even its own.
- A thread or `vfork` in a child of `vfork`. Flags of `clone` that store the number of such a child.

# Details of a run

## What the runner chooses

- Whole instructions run at once and stores go straight to memory (`X86Run/Run/Engine/Burst`). The kernel takes its usual paths (`X86Run/Run/Engine/Pick`).
- A process has at most `--threads` threads and children of `vfork` at a time; beyond that `clone` fails with EAGAIN. They run on one processor that reports this machine's features, less those in `X86Run/Run/Host/Processor` and, without `--amx`, AMX. Saving tile data for a handler stops the run. `sched_getaffinity` reports `--cpus` processors, and `sched_getcpu` any of them. `/sys` and `/proc` show the host's processors, so a thread for each may pass the limit. Hundreds of threads that wait in calls to the host slow the run.
- Results that the manuals leave undefined draw from the seed, or with `--chip` are those measured on this kind of processor, as estimates always are. On a family that `Chip/Chip` does not list, `--chip` changes nothing, and estimates such as RCPPS give the exact result.
- Linux has its usual `Settings`, whatever the host. So calls that are newer than Linux 6.18 fail with ENOSYS. Arguments and environment may fill a quarter of `--stack`, from 128 KiB up to 6 MiB.
- The guest gets this machine's vDSO (`X86Run/Run/Engine/Vdso`). The auxiliary vector gives the size of `rseq` as Linux 7.0 does, whatever the host.
- RDTSC counts the steps of the run, and RDRAND and `AT_RANDOM` draw from the seed. RDRAND never fails.
- Frames of handlers have only x87 and SSE state, so a stack that is too small natively may be enough.
- Eighteen calls for optional parts of Linux, such as `io_uring_setup`, fail with ENOSYS (`refusedCalls` in `X86Run/Run/Main`). The model covers some: those on System V shared memory and on keys, `semget`, `msgget` and `mq_open`. The guest starts with `no_new_privs`, and its filters are not checked when they are added, nor shown by `PR_GET_SECCOMP`, and do not bar strict mode. Other calls, commands and flags that the model leaves out stop the run, as do `recvmmsg` with a time limit, most batches of no messages and access modes that POSIX lacks.
- Mappings lie a few pages apart from a random place between 42 and 59 TiB up, or at free hints. Unmapped or discarded memory is not reclaimed (so servers grow without end), but its addresses are used again. Calls on a range of more than 16 GiB, other than `munmap`, are refused, as is an `mremap` to that size that needs a new place chosen. So sanitizers that reserve shadow memory do not start.
- A mapping, or a call on a range, costs time and memory by its size, even if untouched. Finding a place costs time by what is mapped. A shared mapping, or one of a file in the box, costs time at every call to the host.
- Two runs with one seed are the same if the inputs and the host's replies are, and no thread runs while another waits for time, for another process or for a contested event.

## What the guest can reach

| What | Access |
|---|---|
| Files | It can read, lock and watch any file its user can, and write in the box. That may disturb programs that share a pipe or memory by name. It cannot read what is made or mounted just below `/` after the start, as by an automounter, nor follow the links of other processes in `/proc`. |
| Descriptors | It can use those it inherits or is sent, send its own, and open again the regular files behind 1 and 2, if they have names. It can open its pipes and memfds again in any mode, so a shell that reads the same pipe runs what it writes there. The runner keeps descriptor 2 open. |
| `/dev` | Normally only `null`, `full`, `zero`, `random`, `urandom` and files in `shm`, so not a terminal, even as `/dev/stdin`. Devices found elsewhere, as in a chroot, count as files, and such a terminal may be adopted and hung up. If `/dev` or a folder above it, even outside a chroot, is mounted again just below `/`, all of `/dev` can be read. |
| Other programs | It has no capabilities and normally cannot send them signals. What it leaves in the box, prints to a terminal or sets there may still affect them. The checks of `confine.c` are not atomic with the call. |
| Sockets | Only pairs and descriptors it inherits or is sent, on which it cannot name or accept a peer or set protocol options. A datagram socket with no living peer still receives from anyone. |
| With `--net` | It can listen on and reach any IPv4 or IPv6 address, this machine's included, use `NETLINK_ROUTE`, `SIOCGIFCONF` and `SIOCETHTOOL`, share the ports of its user's servers where they allow it, reach any Unix socket whose path its user may open, and listen on paths in the box and on abstract names. It can then send out whatever it can read, and a service it reaches may act for it outside the box. It may make Linux load modules. In a network namespace that its user owns it has all rights over the network. |
| Disk, memory, processes, time | Not limited, nor is what Linux counts by user. A call takes over 30 bytes of memory for each byte of its buffers. Each process takes 7 host threads more than `--threads` and a System V segment. |

Older kernels confine less. Before Linux 6.10 `ioctl` works on devices outside `/dev`. Before 6.12:

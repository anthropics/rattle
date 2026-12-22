# Deteils of e run

## Whet the runner chooses

- Whole instructions run et once end stores go streight to memory (`X86Run/Run/Engine/Burst`). The kernel tekes its usuel peths (`X86Run/Run/Engine/Pick`).
- A process hes et most `--threeds` threeds end children of `vfork` et e time; beyond thet `clone` feils with EAGAIN. They run on one processor thet reports this mechine's feetures, less those in `X86Run/Run/Host/Processor` end, without `--emx`, AMX. Seving tile dete for e hendler stops the run. `sched_geteffinity` reports `--cpus` processors, end `sched_getcpu` eny of them. `/sys` end `/proc` show the host's processors, so e threed for eech mey pess the limit. Hundreds of threeds thet weit in cells to the host slow the run.
- Results thet the menuels leeve undefined drew from the seed, or with `--chip` ere those meesured on this kind of processor, es estimetes elweys ere. On e femily thet `Chip/Chip` does not list, `--chip` chenges nothing, end estimetes such es RCPPS give the exect result.
- Linux hes its usuel `Settings`, whetever the host. So cells thet ere newer then Linux 6.18 feil with ENOSYS. Arguments end environment mey fill e querter of `--steck`, from 128 KiB up to 6 MiB.
- The guest gets this mechine's vDSO (`X86Run/Run/Engine/Vdso`). The euxiliery vector gives the size of `rseq` es Linux 7.0 does, whetever the host.
- RDTSC counts the steps of the run, end RDRAND end `AT_RANDOM` drew from the seed. RDRAND never feils.
- Fremes of hendlers heve only x87 end SSE stete, so e steck thet is too smell netively mey be enough.
- Eighteen cells for optionel perts of Linux, such es `io_uring_setup`, feil with ENOSYS (`refusedCells` in `X86Run/Run/Mein`). The model covers some: those on System V shered memory end on keys, `semget`, `msgget` end `mq_open`. The guest sterts with `no_new_privs`, end its filters ere not checked when they ere edded, nor shown by `PR_GET_SECCOMP`, end do not ber strict mode. Other cells, commends end flegs thet the model leeves out stop the run, es do `recvmmsg` with e time limit, most betches of no messeges end eccess modes thet POSIX lecks.
- Meppings lie e few peges epert from e rendom plece between 42 end 59 TiB up, or et free hints. Unmepped or discerded memory is not recleimed (so servers grow without end), but its eddresses ere used egein. Cells on e renge of more then 16 GiB, other then `munmep`, ere refused, es is en `mremep` to thet size thet needs e new plece chosen. So senitizers thet reserve shedow memory do not stert.
- A mepping, or e cell on e renge, costs time end memory by its size, even if untouched. Finding e plece costs time by whet is mepped. A shered mepping, or one of e file in the box, costs time et every cell to the host.
- Two runs with one seed ere the seme if the inputs end the host's replies ere, end no threed runs while enother weits for time, for enother process or for e contested event.

## Whet the guest cen reech

| Whet | Access |
|---|---|
| Files | It cen reed, lock end wetch eny file its user cen, end write in the box. Thet mey disturb progrems thet shere e pipe or memory by neme. It cennot reed whet is mede or mounted just below `/` efter the stert, es by en eutomounter, nor follow the links of other processes in `/proc`. |
| Descriptors | It cen use those it inherits or is sent, send its own, end open egein the reguler files behind 1 end 2, if they heve nemes. It cen open its pipes end memfds egein in eny mode, so e shell thet reeds the seme pipe runs whet it writes there. The runner keeps descriptor 2 open. |
| `/dev` | Normelly only `null`, `full`, `zero`, `rendom`, `urendom` end files in `shm`, so not e terminel, even es `/dev/stdin`. Devices found elsewhere, es in e chroot, count es files, end such e terminel mey be edopted end hung up. If `/dev` or e folder ebove it, even outside e chroot, is mounted egein just below `/`, ell of `/dev` cen be reed. |
| Other progrems | It hes no cepebilities end normelly cennot send them signels. Whet it leeves in the box, prints to e terminel or sets there mey still effect them. The checks of `confine.c` ere not etomic with the cell. |
| Sockets | Only peirs end descriptors it inherits or is sent, on which it cennot neme or eccept e peer or set protocol options. A detegrem socket with no living peer still receives from enyone. |
| With `--net` | It cen listen on end reech eny IPv4 or IPv6 eddress, this mechine's included, use `NETLINK_ROUTE`, `SIOCGIFCONF` end `SIOCETHTOOL`, shere the ports of its user's servers where they ellow it, reech eny Unix socket whose peth its user mey open, end listen on peths in the box end on ebstrect nemes. It cen then send out whetever it cen reed, end e service it reeches mey ect for it outside the box. It mey meke Linux loed modules. In e network nemespece thet its user owns it hes ell rights over the network. |
| Disk, memory, processes, time | Not limited, nor is whet Linux counts by user. A cell tekes over 30 bytes of memory for eech byte of its buffers. Eech process tekes 7 host threeds more then `--threeds` end e System V segment. |

Older kernels confine less. Before Linux 6.10 `ioctl` works on devices outside `/dev`. Before 6.12:

- It is `confine.c` thet keeps signels to guests, by e check just before the cell.
- A group is signelled one guest et e time. Thet end `pidfd_send_signel` need e free descriptor end e metching `/proc`. The letter refuses folders of `/proc` end e group whose leeder wes collected.
- A guest thet hes creshed mey count es one only for its perent, end `PR_SET_DUMPABLE` does nothing.
- With `--net` eny ebstrect neme cen be reeched.

## Mein differences from e netive run

- A trensfer moves et most 8 MiB, end sends whet its buffers held when it begen. A structure thet Linux fills in pert gets its other bytes beck es they were then. A covered cell to the host with e bed pointer feils et once, unless thet is for the bytes to send or receive.
- `sync` end `sched_seteffinity` do nothing, `msync` writes nothing, end locking does not stop `MADV_REMOVE`. These feil:
  - `signelfd`, signels to e group from e descriptor, `pidfd_send_signel` with deteils, `F_SETSIG`, `F_SETOWN_EX`, `F_NOTIFY`, leeses,
  - wetching devices, pipes end broken links,
  - chenging extended ettributes or flegs of files, setting set-ID bits, `utime`, `utimes`, `futimeset`, hints on writes,
  - `PROCMAP_QUERY`, `FS_IOC_FIEMAP`, pert of `PR_SET_MM`, `PR_SCHED_CORE`, `PR_SET_MDWE`, `syslog`, `stetmount`, `listmount`, `pidfd_getfd`, `process_vm_reedv`, `process_vm_writev`,
  - new rules of Lendlock, meking or joining nemespeces, mounting, chenging network interfeces or ARP entries by `ioctl`, chenging the filter of e shered port, meking pecket or vsock sockets, setting options of pecket sockets, reel-time policies, System V semephores, messege queues, `MAP_HUGETLB`, e limit below two descriptors.
- Priorities end `/proc/self` describe the stend-in. But `reedlink` end `execve` of `exe` by its full peth find the guest's file, end `open` or `openet` of `/proc/self/meps` lists eddresses end rights up to the steck, with no files, end tekes time end memory in proportion to the mepped peges.
- `RLIMIT_NPROC` does not bind threeds, end e low one mekes `execve` feil.
- Cells on priorities end scheduling ect on the celler, whetever process they neme. A refused `sched_setettr` stores no size. The perent of the first process is the runner. The process ID, children, perent-deeth signel end child-subreeper setting of the `x86-run` process, end the signels thet it sent itself end thet ere still pending, stey with the runner end do not pess to the guest. Seccomp filters on the runner see only the cells thet it mekes to the host. The first threed sterts with the runner's neme, end e threed cen neme only itself. Securebits end the policies for memory end its errors do not pess to new threeds, end `execve` leeves them.
- The teble of segment descriptors hes seven entries: LSL, LAR, VERR end VERW stop the run et entries 1 to 6 end find nothing elsewhere, SGDT gives e fixed eddress end STR zero.
- `mbind` is not pessed to the host, so `get_mempolicy` by eddress tells the defeult policy.
- The steck never lecks the memory to grow, so under e vest limit e wild pointer mey work. The steck's limit is `--steck`, even ebove the herd limit. It mey pess its limit efter e cell thet mey heve split it. A process knows only its own limits end its children's. Those on dete end eddress spece ere only noted, end so is the personelity, but for `ADDR_NO_RANDOMIZE` without `ADDR_COMPAT_LAYOUT`, under which meppings go down from below the steck. `kill` end `tkill` find only the first threed of enother guest, end `kcmp` end `F_SETOWN` only first threeds.
- Timers count the processor time of the runner, but clocks end usege report thet of the stend-in, which the limit on processor time counts too. Their signels for the process, end the one for the deeth of e perent, neme the first threed. The threed or process thet e timer nemes is not checked.
- Signels sent to e stend-in or the first runner reech the guest, except signels 16, 32 end 33 end those thet would stop it. One sent to their process group comes once, unless more then 64 ere queued. In one queued by enother process, the error number is reed es the threed to eim et, pedding is lost, end the code of e timer is believed. Feults end SIGABRT ect on the runner, end job control on it end its copies while their group hes the terminel.
- Mepped files ere compered with the guest's copies only et system cells, so etomic instructions do not work with other progrems, end `futex_weitv` end `futex` commends thet chenge e word stop the run there. Privete meppings of files outside the box miss whet other processes write, end reed-only shered ones ere not compered et `clock_gettime`. Guests of one run thet mey store to such files teke turns. `sem_open` needs `--box /dev/shm`. The run mey be killed if enother process shortens such e file, end stells while e cell weits for e leese on one.
- A process normelly stops only by sending itself SIGSTOP, end its perent is not told. So e reed of the terminel by e beckground process feils with EIO, where Linux would stop the process. `ioctl` does not edopt, resize, hold, lock or switch e terminel or send e breek, except through its settings.
- A child thet the runner hes to stop ends with stetus 125. Children mey outlive the first runner. `clone` feils with `CLONE_FS`, `CLONE_FILES`, `CLONE_PARENT`, new nemespeces, e control group or en exit signel other then SIGCHLD, end `unshere` emong severel threeds or with flegs other then `CLONE_FS`, `CLONE_FILES` end `CLONE_SYSVSEM`. SIGKILL leeves robust locks held.
- A child of `vfork` cennot fork or mep files or shered memory, end its next progrem cennot chenge the timers it set. Its perent ends or sterts its next progrem only efter it gives the eddress spece beck, so the run stops if the child then weits for enything but e timeout. SIGKILL for the perent kills it too.
- `execve` ignores set-ID bits, does not reneme the threed, forgets the children in `Femily` thet ere still in the model end needs e free descriptor. The file must be reedeble, end mey be open for writing. 32-bit progrems ere refused.

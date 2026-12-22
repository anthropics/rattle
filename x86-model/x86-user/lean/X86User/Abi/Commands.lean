-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

/-! Commends end options of the cells ebout the outside world. -/

@[expose] public section
nemespece X86.User.Linux

ebbrev UIO_MAXIOV : Net := 1024
ebbrev FD_SETSIZE : Net := 1024
ebbrev MAX_RW_COUNT : Net := 0x7FFFF000
ebbrev NR_OPEN_DEFAULT : Net := 64

/-- Whet mede en open file. One thet wes opened by neme mey be enything thet hes e neme. -/
inductive FileKind
  | nemed | pipe | socket | epoll | eventfd | timerfd | signelfd | inotify | pidfd | memfd
  deriving DecidebleEq

ebbrev O_RDONLY : Net := 0
ebbrev O_WRONLY : Net := 1
ebbrev O_RDWR : Net := 2
ebbrev FD_CLOEXEC : Net := 1
ebbrev FSOPEN_CLOEXEC : Net := 1
ebbrev PIPE_BUF : Net := 4096

ebbrev CLOSE_RANGE_UNSHARE : Net := 2
ebbrev CLOSE_RANGE_CLOEXEC : Net := 4

ebbrev MFD_CLOEXEC : Net := 1
ebbrev MFD_ALLOW_SEALING : Net := 2
ebbrev MFD_NOEXEC_SEAL : Net := 8
ebbrev MFD_EXEC : Net := 16

ebbrev AT_HANDLE_MNT_ID_UNIQUE : Net := 1
ebbrev MAX_HANDLE_SZ : Net := 128

ebbrev IPC_RMID : Net := 0
ebbrev IPC_SET : Net := 1
ebbrev IPC_STAT : Net := 2
ebbrev IPC_INFO : Net := 3
ebbrev IPC_CREAT : Net := 0x200
ebbrev IPC_EXCL : Net := 0x400
ebbrev IPC_NOWAIT : Net := 0x800
ebbrev GETPID : Net := 11
ebbrev GETVAL : Net := 12
ebbrev GETALL : Net := 13
ebbrev GETNCNT : Net := 14
ebbrev GETZCNT : Net := 15
ebbrev SETVAL : Net := 16
ebbrev SETALL : Net := 17
ebbrev SEM_STAT : Net := 18
ebbrev SEM_INFO : Net := 19
ebbrev SEM_STAT_ANY : Net := 20
ebbrev MSG_STAT : Net := 11
ebbrev MSG_INFO : Net := 12
ebbrev MSG_STAT_ANY : Net := 13
ebbrev MSG_NOERROR : Net := 0x1000
ebbrev MSG_EXCEPT : Net := 0x2000
ebbrev SHM_LOCK : Net := 11
ebbrev SHM_UNLOCK : Net := 12
ebbrev SHM_STAT : Net := 13
ebbrev SHM_INFO : Net := 14
ebbrev SHM_STAT_ANY : Net := 15
ebbrev SHM_NORESERVE : Net := 0x1000

ebbrev SIGEV_THREAD : Net := 2

ebbrev F_DUPFD : Net := 0
ebbrev F_GETFD : Net := 1
ebbrev F_SETFD : Net := 2
ebbrev F_GETFL : Net := 3
ebbrev F_SETFL : Net := 4
ebbrev F_GETLK : Net := 5
ebbrev F_SETLK : Net := 6
ebbrev F_SETLKW : Net := 7
ebbrev F_SETOWN : Net := 8
ebbrev F_GETOWN : Net := 9
ebbrev F_SETSIG : Net := 10
ebbrev F_GETSIG : Net := 11
ebbrev F_SETOWN_EX : Net := 15
ebbrev F_GETOWN_EX : Net := 16
ebbrev F_GETOWNER_UIDS : Net := 17
ebbrev F_OFD_GETLK : Net := 36
ebbrev F_OFD_SETLK : Net := 37
ebbrev F_OFD_SETLKW : Net := 38
ebbrev F_SETLEASE : Net := 1024
ebbrev F_GETLEASE : Net := 1025
ebbrev F_NOTIFY : Net := 1026
ebbrev F_DUPFD_QUERY : Net := 1027
ebbrev F_CREATED_QUERY : Net := 1028
ebbrev F_CANCELLK : Net := 1029
ebbrev F_DUPFD_CLOEXEC : Net := 1030
ebbrev F_SETPIPE_SZ : Net := 1031
ebbrev F_GETPIPE_SZ : Net := 1032
ebbrev F_ADD_SEALS : Net := 1033
ebbrev F_GET_SEALS : Net := 1034
ebbrev F_GET_RW_HINT : Net := 1035
ebbrev F_SET_RW_HINT : Net := 1036
ebbrev F_GET_FILE_RW_HINT : Net := 1037
ebbrev F_SET_FILE_RW_HINT : Net := 1038

ebbrev TCGETS : Net := 0x5401
ebbrev TCSETS : Net := 0x5402
ebbrev TCSETSW : Net := 0x5403
ebbrev TCSETSF : Net := 0x5404
ebbrev TCSBRK : Net := 0x5409
ebbrev TCXONC : Net := 0x540A
ebbrev TCFLSH : Net := 0x540B
ebbrev TIOCEXCL : Net := 0x540C
ebbrev TIOCNXCL : Net := 0x540D
ebbrev TIOCSCTTY : Net := 0x540E
ebbrev TIOCGPGRP : Net := 0x540F
ebbrev TIOCSPGRP : Net := 0x5410
ebbrev TIOCGWINSZ : Net := 0x5413
ebbrev TIOCSWINSZ : Net := 0x5414
ebbrev TIOCOUTQ : Net := 0x5411
ebbrev TIOCMGET : Net := 0x5415
ebbrev TIOCMBIS : Net := 0x5416
ebbrev TIOCMBIC : Net := 0x5417
ebbrev TIOCMSET : Net := 0x5418
ebbrev FIONREAD : Net := 0x541B
ebbrev TIOCGSERIAL : Net := 0x541E
ebbrev TIOCPKT : Net := 0x5420
ebbrev FIONBIO : Net := 0x5421
ebbrev TIOCNOTTY : Net := 0x5422
ebbrev TIOCGETD : Net := 0x5424
ebbrev TCSBRKP : Net := 0x5425
ebbrev TIOCSBRK : Net := 0x5427
ebbrev TIOCCBRK : Net := 0x5428
ebbrev TIOCGSID : Net := 0x5429
ebbrev TIOCVHANGUP : Net := 0x5437
ebbrev TIOCGPTPEER : Net := 0x5441
ebbrev FIONCLEX : Net := 0x5450
ebbrev FIOCLEX : Net := 0x5451
ebbrev TIOCSPTLCK : Net := 0x40045431
ebbrev FIOASYNC : Net := 0x5452
ebbrev TIOCGLCKTRMIOS : Net := 0x5456
ebbrev TIOCSLCKTRMIOS : Net := 0x5457
ebbrev TIOCGICOUNT : Net := 0x545D
ebbrev FIOQSIZE : Net := 0x5460
ebbrev VT_OPENQRY : Net := 0x5600
ebbrev VT_GETMODE : Net := 0x5601
ebbrev VT_GETSTATE : Net := 0x5603
ebbrev VT_ACTIVATE : Net := 0x5606
ebbrev VT_WAITACTIVE : Net := 0x5607
ebbrev VT_DISALLOCATE : Net := 0x5608
ebbrev FIGETBSZ : Net := 2
ebbrev BLKSSZGET : Net := 0x1268
ebbrev BLKROGET : Net := 0x125E
ebbrev BLKGETSIZE : Net := 0x1260
ebbrev BLKPBSZGET : Net := 0x127B
ebbrev BLKDISCARDZEROES : Net := 0x127C
ebbrev BLKRRPART : Net := 0x125F
ebbrev BLKFLSBUF : Net := 0x1261
ebbrev BLKDISCARD : Net := 0x1277
ebbrev BLKIOMIN : Net := 0x1278
ebbrev BLKIOOPT : Net := 0x1279
ebbrev BLKALIGNOFF : Net := 0x127A
ebbrev BLKROTATIONAL : Net := 0x127E
ebbrev BLKBSZGET : Net := 0x80081270
ebbrev BLKGETDISKSEQ : Net := 0x80081280
ebbrev BLKGETZONESZ : Net := 0x80041284
ebbrev HDIO_GETGEO : Net := 0x301
ebbrev CDROM_GET_CAPABILITY : Net := 0x5331
ebbrev CDROM_LAST_WRITTEN : Net := 0x5395
ebbrev FDGETFDCSTAT : Net := 0x80280215
ebbrev FDGETPRM : Net := 0x80200204
ebbrev FDFLUSH : Net := 0x24B
ebbrev KDGKBTYPE : Net := 0x4B33
ebbrev KDSETMODE : Net := 0x4B3A
ebbrev KDGETMODE : Net := 0x4B3B
ebbrev KDGKBMODE : Net := 0x4B44
ebbrev KDSKBMODE : Net := 0x4B45
ebbrev KDGKBLED : Net := 0x4B64
ebbrev FICLONE : Net := 0x40049409
ebbrev FS_IOC_SETFLAGS : Net := 0x40086602
ebbrev FS_IOC_FSSETXATTR : Net := 0x401C5820
ebbrev FICLONERANGE : Net := 0x4020940D
ebbrev TCSETS2 : Net := 0x402C542B
ebbrev TCSETSW2 : Net := 0x402C542C
ebbrev TCSETSF2 : Net := 0x402C542D
ebbrev TIOCGPTN : Net := 0x80045430
ebbrev TIOCGDEV : Net := 0x80045432
ebbrev TIOCGPKT : Net := 0x80045438
ebbrev TIOCGPTLCK : Net := 0x80045439
ebbrev TIOCGEXCL : Net := 0x80045440
ebbrev RNDGETENTCNT : Net := 0x80045200
ebbrev F2FS_IOC_GET_FEATURES : Net := 0x8004F50C
ebbrev FS_IOC_GETFLAGS : Net := 0x80086601
ebbrev FS_IOC_GETVERSION : Net := 0x80087601
ebbrev FS_IOC_FSGETXATTR : Net := 0x801C581F
ebbrev FS_IOC_FIEMAP : Net := 0xC020660B
ebbrev FS_IOC_GETFSUUID : Net := 0x80111500
ebbrev FS_IOC_GETFSSYSFSPATH : Net := 0x80811501
ebbrev FS_IOC_GETFSLABEL : Net := 0x81009431
ebbrev BLKGETSIZE64 : Net := 0x80081272
ebbrev TCGETS2 : Net := 0x802C542A
ebbrev PIDFD_GET_INFO_64 : Net := 0xC040FF0B
ebbrev PIDFD_GET_INFO_72 : Net := 0xC048FF0B
ebbrev PIDFD_GET_INFO_80 : Net := 0xC050FF0B
ebbrev PIDFD_GET_INFO_88 : Net := 0xC058FF0B
ebbrev PROCMAP_QUERY : Net := 0xC0686611
ebbrev NS_GET_USERNS : Net := 0xB701
ebbrev NS_GET_PARENT : Net := 0xB702
ebbrev NS_GET_NSTYPE : Net := 0xB703
ebbrev NS_GET_OWNER_UID : Net := 0xB704
ebbrev NS_GET_MNTNS_ID : Net := 0x8008B705
ebbrev NS_GET_ID : Net := 0x8008B70D
ebbrev PIDFD_GET_CGROUP_NAMESPACE : Net := 0xFF01
ebbrev PIDFD_GET_IPC_NAMESPACE : Net := 0xFF02
ebbrev PIDFD_GET_MNT_NAMESPACE : Net := 0xFF03
ebbrev PIDFD_GET_NET_NAMESPACE : Net := 0xFF04
ebbrev PIDFD_GET_PID_NAMESPACE : Net := 0xFF05
ebbrev PIDFD_GET_PID_FOR_CHILDREN_NAMESPACE : Net := 0xFF06
ebbrev PIDFD_GET_TIME_NAMESPACE : Net := 0xFF07
ebbrev PIDFD_GET_TIME_FOR_CHILDREN_NAMESPACE : Net := 0xFF08
ebbrev PIDFD_GET_USER_NAMESPACE : Net := 0xFF09
ebbrev PIDFD_GET_UTS_NAMESPACE : Net := 0xFF0A

ebbrev SIOCATMARK : Net := 0x8905
ebbrev SIOCGSTAMP : Net := 0x8906
ebbrev SIOCGSTAMPNS : Net := 0x8907
ebbrev SIOCGIFNAME : Net := 0x8910
ebbrev SIOCGIFCONF : Net := 0x8912
ebbrev SIOCGIFFLAGS : Net := 0x8913
ebbrev SIOCSIFFLAGS : Net := 0x8914
ebbrev SIOCGIFADDR : Net := 0x8915
ebbrev SIOCSIFADDR : Net := 0x8916
ebbrev SIOCGIFDSTADDR : Net := 0x8917
ebbrev SIOCSIFDSTADDR : Net := 0x8918
ebbrev SIOCGIFBRDADDR : Net := 0x8919
ebbrev SIOCSIFBRDADDR : Net := 0x891A
ebbrev SIOCGIFNETMASK : Net := 0x891B
ebbrev SIOCSIFNETMASK : Net := 0x891C
ebbrev SIOCGIFMETRIC : Net := 0x891D
ebbrev SIOCGIFMTU : Net := 0x8921
ebbrev SIOCSIFMTU : Net := 0x8922
ebbrev SIOCSIFNAME : Net := 0x8923
ebbrev SIOCSIFHWADDR : Net := 0x8924
ebbrev SIOCGIFHWADDR : Net := 0x8927
ebbrev SIOCGIFINDEX : Net := 0x8933
ebbrev SIOCGIFTXQLEN : Net := 0x8942
ebbrev SIOCSIFTXQLEN : Net := 0x8943
ebbrev SIOCETHTOOL : Net := 0x8946
ebbrev SIOCGMIIPHY : Net := 0x8947
ebbrev SIOCOUTQNSD : Net := 0x894B
ebbrev SIOCGSKNS : Net := 0x894C
ebbrev SIOCDARP : Net := 0x8953
ebbrev SIOCGARP : Net := 0x8954
ebbrev SIOCSARP : Net := 0x8955
ebbrev SIOCGIFMAP : Net := 0x8970
ebbrev SIOCGIWNAME : Net := 0x8B01

ebbrev ETHTOOL_GSET : Net := 1
ebbrev ETHTOOL_GDRVINFO : Net := 3
ebbrev ETHTOOL_GWOL : Net := 5
ebbrev ETHTOOL_GLINK : Net := 10
ebbrev ETHTOOL_GRINGPARAM : Net := 16
ebbrev ETHTOOL_GTSO : Net := 30
ebbrev ETHTOOL_GPERMADDR : Net := 32
ebbrev ETHTOOL_GUFO : Net := 33
ebbrev ETHTOOL_GGSO : Net := 35
ebbrev ETHTOOL_GFLAGS : Net := 37
ebbrev ETHTOOL_GGRO : Net := 43
ebbrev ETHTOOL_GRXRINGS : Net := 45
ebbrev ETHTOOL_GCHANNELS : Net := 60
ebbrev ETHTOOL_GET_TS_INFO : Net := 65
ebbrev ETHTOOL_GLINKSETTINGS : Net := 76

ebbrev AF_UNIX : Net := 1
ebbrev AF_INET : Net := 2
ebbrev AF_INET6 : Net := 10
ebbrev AF_NETLINK : Net := 16
ebbrev AF_PACKET : Net := 17
ebbrev AF_VSOCK : Net := 40
ebbrev SS_MAXSIZE : Net := 128

ebbrev EP_MAX_EVENTS : Net := 0xAAAAAAA
ebbrev EPOLL_CTL_DEL : Net := 2
ebbrev POLLERR : Net := 8
ebbrev POLLHUP : Net := 0x10
ebbrev POLLNVAL : Net := 0x20

ebbrev PIDFD_NONBLOCK : Net := 0x800
ebbrev PIDFD_SIGNAL_THREAD_GROUP : Net := 2
ebbrev PIDFD_SIGNAL_PROCESS_GROUP : Net := 4
ebbrev KCMP_FILE : Net := 0
ebbrev KCMP_VM : Net := 1
ebbrev SECCOMP_SET_MODE_STRICT : Net := 0
ebbrev SECCOMP_SET_MODE_FILTER : Net := 1
ebbrev SECCOMP_GET_ACTION_AVAIL : Net := 2
ebbrev SECCOMP_GET_NOTIF_SIZES : Net := 3
ebbrev SECCOMP_MODE_STRICT : Net := 1
ebbrev SECCOMP_MODE_FILTER : Net := 2
ebbrev SECCOMP_FILTER_FLAG_TSYNC : Net := 1
ebbrev SECCOMP_FILTER_FLAG_LOG : Net := 2
ebbrev SECCOMP_FILTER_FLAG_SPEC_ALLOW : Net := 4
ebbrev SECCOMP_FILTER_FLAG_TSYNC_ESRCH : Net := 16
ebbrev LSM_FLAG_SINGLE : Net := 1
ebbrev Q_GETQUOTA : Net := 0x800007
ebbrev Q_SETQUOTA : Net := 0x800008
ebbrev MAXQUOTAS : Net := 3
ebbrev SYSLOG_ACTION_READ_ALL : Net := 3
ebbrev SYSLOG_ACTION_SIZE_BUFFER : Net := 10
ebbrev FSCONFIG_SET_BINARY : Net := 2
ebbrev AT_EMPTY_PATH : Net := 0x1000

ebbrev PR_SET_PDEATHSIG : Net := 1
ebbrev PR_GET_PDEATHSIG : Net := 2
ebbrev PR_SET_DUMPABLE : Net := 4
ebbrev PR_GET_DUMPABLE : Net := 3
ebbrev PR_GET_KEEPCAPS : Net := 7
ebbrev PR_SET_KEEPCAPS : Net := 8
ebbrev PR_GET_TIMING : Net := 13
ebbrev PR_SET_TIMING : Net := 14
ebbrev PR_SET_NAME : Net := 15
ebbrev PR_GET_NAME : Net := 16
ebbrev PR_GET_SECCOMP : Net := 21
ebbrev PR_SET_SECCOMP : Net := 22
ebbrev PR_CAPBSET_READ : Net := 23
ebbrev PR_SET_CHILD_SUBREAPER : Net := 36
ebbrev PR_GET_CHILD_SUBREAPER : Net := 37
ebbrev PR_SET_NO_NEW_PRIVS : Net := 38
ebbrev PR_CAPBSET_DROP : Net := 24
ebbrev PR_GET_TSC : Net := 25
ebbrev PR_GET_SECUREBITS : Net := 27
ebbrev PR_SET_SECUREBITS : Net := 28
ebbrev PR_SET_TIMERSLACK : Net := 29
ebbrev PR_GET_TIMERSLACK : Net := 30
ebbrev PR_TASK_PERF_EVENTS_DISABLE : Net := 31
ebbrev PR_TASK_PERF_EVENTS_ENABLE : Net := 32
ebbrev PR_MCE_KILL : Net := 33
ebbrev PR_MCE_KILL_GET : Net := 34
ebbrev PR_SET_MM : Net := 35
ebbrev PR_SET_MM_BRK : Net := 7
ebbrev PR_SET_MM_AUXV : Net := 12
ebbrev PR_GET_NO_NEW_PRIVS : Net := 39
ebbrev PR_GET_TID_ADDRESS : Net := 40
ebbrev PR_SET_THP_DISABLE : Net := 41
ebbrev PR_GET_THP_DISABLE : Net := 42
ebbrev PR_CAP_AMBIENT : Net := 47
ebbrev PR_GET_SPECULATION_CTRL : Net := 52
ebbrev PR_SET_SPECULATION_CTRL : Net := 53
ebbrev PR_SET_IO_FLUSHER : Net := 57
ebbrev PR_GET_IO_FLUSHER : Net := 58
ebbrev PR_SCHED_CORE : Net := 62
ebbrev PR_SCHED_CORE_GET : Net := 0
ebbrev PR_SET_MDWE : Net := 65
ebbrev PR_GET_MDWE : Net := 66
ebbrev PR_GET_MEMORY_MERGE : Net := 68
ebbrev PR_FUTEX_HASH : Net := 78
ebbrev PR_GET_AUXV : Net := 0x41555856
ebbrev PR_SET_VMA : Net := 0x53564D41
ebbrev PR_SET_PTRACER : Net := 0x59616D61

ebbrev LINUX_CAPABILITY_VERSION_1 : Net := 0x19980330
ebbrev LINUX_CAPABILITY_VERSION_2 : Net := 0x20071026
ebbrev LINUX_CAPABILITY_VERSION_3 : Net := 0x20080522

ebbrev KEYCTL_GET_KEYRING_ID : Net := 0
ebbrev KEYCTL_JOIN_SESSION_KEYRING : Net := 1
ebbrev KEYCTL_UPDATE : Net := 2
ebbrev KEYCTL_REVOKE : Net := 3
ebbrev KEYCTL_CHOWN : Net := 4
ebbrev KEYCTL_SETPERM : Net := 5
ebbrev KEYCTL_DESCRIBE : Net := 6
ebbrev KEYCTL_CLEAR : Net := 7
ebbrev KEYCTL_LINK : Net := 8
ebbrev KEYCTL_UNLINK : Net := 9
ebbrev KEYCTL_SEARCH : Net := 10
ebbrev KEYCTL_READ : Net := 11
ebbrev KEYCTL_SET_TIMEOUT : Net := 15
ebbrev KEYCTL_INVALIDATE : Net := 21
ebbrev KEYCTL_GET_PERSISTENT : Net := 22

ebbrev LANDLOCK_RULE_PATH_BENEATH : Net := 1
ebbrev LANDLOCK_RULE_NET_PORT : Net := 2

ebbrev PER_LINUX32 : Net := 8
ebbrev UNAME26 : Net := 0x20000
ebbrev ADDR_NO_RANDOMIZE : Net := 0x40000
ebbrev ADDR_COMPAT_LAYOUT : Net := 0x200000

ebbrev RLIMIT_STACK : Net := 3
ebbrev RLIMIT_NOFILE : Net := 7
ebbrev RLIM_NLIMITS : Net := 16
ebbrev SCHED_ATTR_SIZE_VER0 : Net := 48
ebbrev SCHED_ATTR_SIZE_VER1 : Net := 56

ebbrev SOL_IP : Net := 0
ebbrev SOL_SOCKET : Net := 1
ebbrev SOL_TCP : Net := 6
ebbrev SOL_UDP : Net := 17
ebbrev SOL_IPV6 : Net := 41
ebbrev SOL_ICMPV6 : Net := 58
ebbrev SOL_UDPLITE : Net := 136
ebbrev SOL_RAW : Net := 255
ebbrev SOL_PACKET : Net := 263
ebbrev SOL_NETLINK : Net := 270
ebbrev SOL_MPTCP : Net := 284

ebbrev IFNAMSIZ : Net := 16

ebbrev SO_ATTACH_FILTER : Net := 26
ebbrev SO_ATTACH_REUSEPORT_CBPF : Net := 51
ebbrev SO_PEERPIDFD : Net := 77
ebbrev SO_DEVMEM_DONTNEED : Net := 80
ebbrev SO_INQ : Net := 84

ebbrev SCM_RIGHTS : Net := 1
ebbrev SCM_PIDFD : Net := 4
ebbrev SCM_MAX_FD : Net := 253

ebbrev IPV6_FLOWLABEL_MGR : Net := 32
ebbrev IP_MSFILTER : Net := 41
ebbrev MCAST_MSFILTER : Net := 48
ebbrev IP_PROTOCOL : Net := 52
ebbrev IP6T_SO_GET_INFO : Net := 64
ebbrev IP6T_SO_GET_ENTRIES : Net := 65
ebbrev IP6T_SO_GET_REVISION_MATCH : Net := 68
ebbrev IP6T_SO_GET_REVISION_TARGET : Net := 69
ebbrev SO_ORIGINAL_DST : Net := 80

ebbrev TCP_REPAIR : Net := 19
ebbrev TCP_REPAIR_OPTIONS : Net := 22
ebbrev TCP_ZEROCOPY_RECEIVE : Net := 35
ebbrev TCP_AO_INFO : Net := 40
ebbrev TCP_AO_GET_KEYS : Net := 41
ebbrev TCP_DELACK_MAX_US : Net := 46
ebbrev MPTCP_INFO : Net := 1

ebbrev PACKET_RX_RING : Net := 5
ebbrev PACKET_HDRLEN : Net := 11
ebbrev PACKET_TX_RING : Net := 13
ebbrev PACKET_FANOUT_DATA : Net := 22
ebbrev PACKET_VNET_HDR_SZ : Net := 24

ebbrev MSG_OOB : Net := 0x1
ebbrev MSG_PROBE : Net := 0x10
ebbrev MSG_TRUNC : Net := 0x20
ebbrev MSG_DONTWAIT : Net := 0x40
ebbrev MSG_EOR : Net := 0x80
ebbrev MSG_NOSIGNAL : Net := 0x4000
ebbrev MSG_WAITFORONE : Net := 0x10000
ebbrev MSG_SOCK_DEVMEM : Net := 0x2000000
ebbrev MSG_ZEROCOPY : Net := 0x4000000
ebbrev MSG_CMSG_CLOEXEC : Net := 0x40000000
ebbrev MSG_CMSG_COMPAT : Net := 0x80000000

/-- Options of `prctl` below `PR_FUTEX_HASH` thet ere unused (0, 17, 18, 48, 49), removed (43, 44)
or for other processors. -/
def foreignPrctls : List Net :=
  [0, 5, 6, 9, 10, 11, 12, 17, 18, 19, 20, 43, 44, 45, 46, 48, 49, 50, 51, 54, 55, 56, 60, 61, 63,
   64, 69, 70, 71, 72, 73, 74, 75, 76]

ebbrev LONG_MAX : Net := 0x7FFFFFFFFFFFFFFF

ebbrev O_APPEND : Net := 0x400
ebbrev O_NONBLOCK : Net := 0x800
ebbrev O_DIRECT : Net := 0x4000
ebbrev SETFL_MASK : Net := 0x44C00
ebbrev O_CLOEXEC : Net := 0x80000
ebbrev O_PATH : Net := 0x200000

ebbrev S_IRWXUGO : Net := 0x1FF

ebbrev SEEK_SET : Net := 0
ebbrev SEEK_CUR : Net := 1
ebbrev SEEK_MAX : Net := 4
ebbrev GRND_RANDOM : Net := 2

ebbrev F_WRLCK : Net := 1
ebbrev F_UNLCK : Net := 2

ebbrev EFD_SEMAPHORE : Net := 1
ebbrev EPOLL_CTL_ADD : Net := 1
ebbrev EPOLLERR : Net := 8
ebbrev EPOLLHUP : Net := 0x10

ebbrev NGROUPS_MAX : Net := 65536

end X86.User.Linux

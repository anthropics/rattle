-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Wait
public import X86User.Linux.External.Checks

/-! The table of calls about the outside world. A call may have several rows, and the first that
accepts its arguments counts. Where a size or an address is kept in memory, the model reads it first
and passes it to the row as an argument. More rules by call are in `Replies` (results and output),
`FdPromises` and `OpenFiles` (descriptors) and `AttrUses` (users).

How a row reads: `fd` and `lateFd` say when Linux looks up a descriptor. A result may be any error
unless it is `infallible` or `failsWith` a list. `cutWith`, `prompt` and `noWait` say what a signal
does. -/

@[expose] public section
namespace X86.User.Linux

namespace Rows
open Signature Checks Check Param Extent Result Raise FdNeed NewFile Mark

/-! ## Files -/

/-- Moving data. `splice` and `tee` of no bytes take no lock. `doSyscall` lets `process_vm_writev`
name only processes outside the model or, with a last argument of one, that of the caller. -/
def transfers : List Signature := [
  (locking .read wide [fd readable, outReceived 2, long]).onFds .reads,
  ((locking .write wide [fd writable, inCounted 2, long]).raising [sigpipe, sigxfsz]).onFds
    .writes,
  locking .pread64 wide [lateFd seekable, outReceived 2, long, long],
  mayGrowFile .pwrite64 wide [lateFd seekable, inCounted 2, long, long],
  (locking .readv wide [fd readable, outIovec 2, iovcnt 1]).onFds .scatters,
  (locking .writev wide [fd writable, inIovec 2, iovcnt 1]).raising [sigpipe, sigxfsz],
  locking .preadv wide [lateFd seekable, outIovec 2, iovcnt 1, long],
  mayGrowFile .pwritev wide [lateFd seekable, inIovec 2, iovcnt 1, long],
  (locking .preadv2 wide [lateFd file, outIovec 2, iovcnt 1, long, long, int]).onFds .scatters,
  (locking .pwritev2 wide
    [lateFd file, inIovec 2, iovcnt 1, long, long, int]).raising [sigpipe, sigxfsz],
  (locking .sendfile wide
    [lateFd writable, fd readable, position, maxCount]).raising [sigpipe, sigxfsz],
  mayGrowFile .copy_file_range wide [fd file, position, fd file, position, maxCount, int],
  locking .getdents wide [fd file, outShaped 2 .dirents, int],
  locking .getdents64 wide [fd file, outShaped 2 .dirents, int],
  lockless .process_vm_readv wide
    [int, outIovec 2, iovcnt 1, perhaps (inArray (items 4 16)), long, long],
  lockless .process_vm_writev wide
    [int, inIovec 2, iovcnt 1, perhaps (inArray (items 4 16)), long, long, null],
  lockless .process_vm_writev wide
    [int, inIovec 2, iovcnt 1, outIovec 4, perhaps (iovcnt 3), long, long],
  lockless .getrandom (cutWith [ERESTARTSYS] (failsWith [] (sameOrPages 1)))
    [outCounted 1 1, long, flags GRND_RANDOM],
  lockless .getrandom (failsWith [EAGAIN] (sameOrPages 1))
    [outCounted 1 1, long, checked randomFlags int],
  lockless .splice zero [int, long, int, long, null],
  lockless .tee zero [int, int, null, int],
  (locking .splice wide
    [lateFd file, position, lateFd file, position, maxCount, int]).raising [sigpipe, sigxfsz],
  (locking .tee wide [lateFd file, lateFd file, maxCount, int]).raising [sigpipe]]

/-- Making, adjusting and closing descriptors. `flock` with unknown flags takes no lock. -/
def descriptors : List Signature := [
  (opening .open_ (opened 1) (ifCloexec 1) [cString, int, int]).raising [sigxfsz],
  (opening .creat (made .named O_WRONLY) no [cString, int]).raising [sigxfsz],
  (opening .openat (opened 2) (ifCloexec 2) [dirFd, cString, int, int]).raising [sigxfsz],
  (opening .openat2 (opened 2) (ifCloexec 2) [dirFd, cString, inSized 3, long]).raising [sigxfsz],
  (lockingAlone .close (cutWith [EINTR] zero) [fd any]).onFds (.closes 0 0),
  (lockingAlone .close_range (noWait zero)
    [int, int, flags CLOSE_RANGE_UNSHARE]).onFds (.closes 0 1),
  (locking .close_range (prompt zero)
    [int, int, flags (CLOSE_RANGE_UNSHARE + CLOSE_RANGE_CLOEXEC)]).onFds (.marks 0 1 yes),
  (lockingAlone .dup (prompt small) [fd entry]).onFds (.returns none copy no),
  (lockingAlone .dup2 (prompt (same 1)) [fd entry, int]).onFds (.replaces 1 no),
  (lockingAlone .dup3 (prompt (same 1)) [lateFd entry, int, int]).onFds (.replaces 1 (ifCloexec 2)),
  making .pidfd_getfd taken yes [lateFd file, int, int],
  (lockingAlone .pipe (prompt zero) [outStruct 8]).onFds (.fills 0 2 pipeEnds no),
  (lockingAlone .pipe2 (prompt zero) [outStruct 8, int]).onFds (.fills 0 2 pipeEnds (ifCloexec 1)),
  making .eventfd (made .eventfd O_RDWR) no [int],
  making .eventfd2 (made .eventfd O_RDWR) (ifCloexec 1) [int, int],
  making .memfd_create (made .memfd O_RDWR) (ifFlag 1 MFD_CLOEXEC)
    [cString, flags (MFD_CLOEXEC + MFD_ALLOW_SEALING + MFD_NOEXEC_SEAL + MFD_EXEC)],
  (locking .lseek wide [fd seekable, long, checked (range 0 SEEK_MAX) int]).onFds .uses,
  locking .flock zero [lateFd file, flags 15],
  lockless .flock zero [int, int]]

/-- Flushing files, their size, and advice on caching them. -/
def storage : List Signature := [
  locking .fsync zero [fd file],
  locking .fdatasync zero [fd file],
  lockless .msync zero [long, null, int],
  locking .msync zero [long, long, int],
  locking .sync zero [],
  locking .syncfs zero [fd file],
  locking .sync_file_range zero [fd file, long, long, int],
  mayGrowFile .ftruncate zero [lateFd writable, long],
  mayGrowFile .fallocate zero [fd file, int, long, long],
  locking .fadvise64 zero [fd file, long, long, int],
  locking .readahead zero [fd file, long, long]]

/-- Locks and leases, which file systems serve, and the owner, which may be negative. -/
def fileLocks : List Signature := [
  locking .fcntl zero [fd file, const F_GETLK, inout (fixed 32)],
  locking .fcntl zero [fd file, const F_SETLK, inStruct 32],
  locking .fcntl zero [fd file, const F_SETLKW, inStruct 32],
  locking .fcntl wide [fd file, const F_GETOWN],
  locking .fcntl zero [fd file, const F_OFD_GETLK, inout (fixed 32)],
  locking .fcntl zero [fd file, const F_OFD_SETLK, inStruct 32],
  locking .fcntl zero [fd file, const F_OFD_SETLKW, inStruct 32],
  locking .fcntl zero [fd file, const F_SETLEASE, int]]

/-- One row for each other command that Linux has, then rows for numbers that use no memory. -/
def fcntls : List Signature := prompts [
  (lockingAlone .fcntl (atLeast 2)
    [fd entry, const F_DUPFD, int]).onFds (.returns (some 2) copy no),
  (locking .fcntl (failsWith [EBADF] (passing (bits FD_CLOEXEC)))
    [fd entry, const F_GETFD]).onFds .getsMark,
  (locking .fcntl (failsWith [EBADF] zero) [fd entry, const F_SETFD, int]).onFds
    (.marks 0 0 (ifFlag 2 FD_CLOEXEC)),
  (locking .fcntl unsigned [fd entry, const F_GETFL]).onFds .getsAccess,
  locking .fcntl zero [fd file, const F_SETFL, int],
  locking .fcntl zero [fd file, const F_SETOWN, int],
  locking .fcntl zero [fd file, const F_SETSIG, int],
  locking .fcntl small [fd file, const F_GETSIG],
  locking .fcntl zero [fd file, const F_SETOWN_EX, inStruct 8],
  locking .fcntl zero [fd file, const F_GETOWN_EX, outStruct 8],
  locking .fcntl zero [fd file, const F_GETOWNER_UIDS, outStruct 8],
  locking .fcntl small [fd file, const F_GETLEASE],
  locking .fcntl zero [fd file, const F_NOTIFY, int],
  locking .fcntl small [fd entry, const F_CREATED_QUERY],
  (lockingAlone .fcntl (atLeast 2)
    [fd entry, const F_DUPFD_CLOEXEC, int]).onFds (.returns (some 2) copy yes),
  locking .fcntl small [fd entry, const F_DUPFD_QUERY, lateFd entry],
  locking .fcntl unsigned [fd file, const F_SETPIPE_SZ, int],
  locking .fcntl unsigned [fd file, const F_GETPIPE_SZ],
  locking .fcntl zero [fd file, const F_ADD_SEALS, int],
  locking .fcntl small [fd file, const F_GET_SEALS],
  locking .fcntl zero [fd file, const F_GET_RW_HINT, outStruct 8],
  locking .fcntl zero [fd file, const F_SET_RW_HINT, inStruct 8],
  locking .fcntl zero [fd file, const F_CANCELLK],
  locking .fcntl zero [fd file, const F_GET_FILE_RW_HINT],
  locking .fcntl zero [fd file, const F_SET_FILE_RW_HINT],
  locking .fcntl zero [fd file, flags (F_SETLEASE - 1)]]

/-- `ioctl` on terminals. `FIONREAD` and `TIOCOUTQ` also serve other descriptors. -/
def terminalIoctls : List Signature := [
  locking .ioctl zero [fd file, const TCGETS, outStruct 36],
  locking .ioctl zero [fd file, const TCSETS, inStruct 36],
  locking .ioctl zero [fd file, const TCSETSW, inStruct 36],
  locking .ioctl zero [fd file, const TCSETSF, inStruct 36],
  locking .ioctl small [fd file, const TCSBRK, long],
  locking .ioctl small [fd file, const TCSBRKP, long],
  locking .ioctl small [fd file, const TIOCSBRK],
  locking .ioctl small [fd file, const TIOCCBRK],
  locking .ioctl zero [fd file, const TCXONC, long],
  locking .ioctl zero [fd file, const TCFLSH, long],
  locking .ioctl zero [fd file, const TCGETS2, outStruct 44],
  locking .ioctl zero [fd file, const TCSETS2, inStruct 44],
  locking .ioctl zero [fd file, const TCSETSW2, inStruct 44],
  locking .ioctl zero [fd file, const TCSETSF2, inStruct 44],
  locking .ioctl zero [fd file, const TIOCGPGRP, outStruct 4],
  locking .ioctl zero [fd file, const TIOCSPGRP, inStruct 4],
  locking .ioctl zero [fd file, const TIOCGSID, outStruct 4],
  locking .ioctl zero [fd file, const TIOCSCTTY, int],
  locking .ioctl zero [fd file, const TIOCNOTTY],
  locking .ioctl zero [fd file, const TIOCVHANGUP],
  locking .ioctl zero [fd file, const TIOCGETD, outStruct 4],
  locking .ioctl zero [fd file, const TIOCGDEV, outStruct 4],
  locking .ioctl zero [fd file, const TIOCEXCL],
  locking .ioctl zero [fd file, const TIOCNXCL],
  locking .ioctl zero [fd file, const TIOCPKT, inStruct 4],
  locking .ioctl zero [fd file, const TIOCGEXCL, outStruct 4],
  locking .ioctl zero [fd file, const TIOCGPKT, outStruct 4],
  locking .ioctl zero [fd file, const TIOCGPTLCK, outStruct 4],
  locking .ioctl zero [fd file, const VT_OPENQRY, outStruct 4],
  locking .ioctl zero [fd file, const VT_GETMODE, outStruct 8],
  locking .ioctl zero [fd file, const VT_ACTIVATE, long],
  locking .ioctl zero [fd file, const VT_WAITACTIVE, long],
  locking .ioctl zero [fd file, const VT_DISALLOCATE, long],
  locking .ioctl zero [fd file, const KDGETMODE, outStruct 4],
  locking .ioctl zero [fd file, const KDSETMODE, long],
  locking .ioctl zero [fd file, const KDSKBMODE, int],
  locking .ioctl zero [fd file, const VT_GETSTATE, outPartial 6],
  locking .ioctl zero [fd file, const KDGKBTYPE, outStruct 1],
  locking .ioctl zero [fd file, const KDGKBMODE, outStruct 4],
  locking .ioctl zero [fd file, const KDGKBLED, outStruct 1],
  locking .ioctl zero [fd file, const TIOCGLCKTRMIOS, outStruct 36],
  locking .ioctl zero [fd file, const TIOCSLCKTRMIOS, inStruct 36],
  locking .ioctl zero [fd file, const TIOCGWINSZ, outStruct 8],
  locking .ioctl zero [fd file, const TIOCSWINSZ, inStruct 8],
  locking .ioctl zero [fd file, const TIOCGPTN, outStruct 4],
  locking .ioctl zero [fd file, const TIOCSPTLCK, inStruct 4],
  opening .ioctl (opened 2) (ifCloexec 2) [fd file, const TIOCGPTPEER, int],
  locking .ioctl zero [fd file, const FIONREAD, outStruct 4],
  locking .ioctl zero [fd file, const TIOCOUTQ, outStruct 4],
  locking .ioctl zero [fd file, const TIOCMGET, outStruct 4],
  locking .ioctl zero [fd file, const TIOCMBIS, inStruct 4],
  locking .ioctl zero [fd file, const TIOCMBIC, inStruct 4],
  locking .ioctl zero [fd file, const TIOCMSET, inStruct 4],
  locking .ioctl zero [fd file, const TIOCGSERIAL, outStruct 72],
  locking .ioctl zero [fd file, const TIOCGICOUNT, outStruct 80]]

/-- `ioctl` on files and other descriptors. The size of the buffer of `FS_IOC_FIEMAP` is added as a
fourth argument. -/
def fileIoctls : List Signature := [
  locking .ioctl zero [fd file, const FIONBIO, inStruct 4],
  locking .ioctl zero [fd file, const FIOASYNC, inStruct 4],
  (locking .ioctl zero [fd file, const FIONCLEX]).onFds (.marks 0 0 no),
  (locking .ioctl zero [fd file, const FIOCLEX]).onFds (.marks 0 0 yes),
  mayGrowFile .ioctl zero [fd file, const FICLONE, lateFd file],
  mayGrowFile .ioctl zero [fd file, const FICLONERANGE, inStruct 32],
  locking .ioctl zero [fd file, const FS_IOC_GETFLAGS, outPartial 4],
  locking .ioctl zero [fd file, const FS_IOC_GETVERSION, outPartial 8],
  locking .ioctl zero [fd file, const FS_IOC_FSGETXATTR, outStruct 28],
  locking .ioctl small [fd file, const FS_IOC_FIEMAP, inout (items 3 1), long],
  mayGrowFile .ioctl zero [fd file, const FS_IOC_SETFLAGS, inStruct 4],
  mayGrowFile .ioctl zero [fd file, const FS_IOC_FSSETXATTR, inStruct 28],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_64, inout (fixed 64)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_72, inout (fixed 72)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_80, inout (fixed 80)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_88, inout (fixed 88)],
  locking .ioctl zero [fd file, const PROCMAP_QUERY, inout (fixed 104)],
  locking .ioctl zero [fd file, const FIGETBSZ, outStruct 4],
  locking .ioctl zero [fd file, const FIOQSIZE, outStruct 8],
  locking .ioctl zero [fd file, const FS_IOC_GETFSUUID, outStruct 17],
  locking .ioctl zero [fd file, const FS_IOC_GETFSSYSFSPATH, outStruct 129],
  locking .ioctl zero [fd file, const FS_IOC_GETFSLABEL, outPartial 256],
  locking .ioctl zero [fd file, const F2FS_IOC_GET_FEATURES, outStruct 4]]

/-- `ioctl` on disks and on the source of random bytes. -/
def deviceIoctls : List Signature := [
  locking .ioctl zero [fd file, const BLKSSZGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKGETSIZE64, outStruct 8],
  locking .ioctl zero [fd file, const BLKROGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKGETSIZE, outStruct 8],
  locking .ioctl zero [fd file, const BLKPBSZGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKDISCARDZEROES, outStruct 4],
  locking .ioctl zero [fd file, const BLKIOMIN, outStruct 4],
  locking .ioctl zero [fd file, const BLKIOOPT, outStruct 4],
  locking .ioctl zero [fd file, const BLKALIGNOFF, outStruct 4],
  locking .ioctl zero [fd file, const BLKROTATIONAL, outStruct 2],
  locking .ioctl zero [fd file, const BLKBSZGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKGETDISKSEQ, outStruct 8],
  locking .ioctl zero [fd file, const BLKGETZONESZ, outStruct 4],
  locking .ioctl zero [fd file, const BLKDISCARD, inStruct 16],
  locking .ioctl zero [fd file, const BLKFLSBUF],
  locking .ioctl zero [fd file, const BLKRRPART],
  locking .ioctl zero [fd file, const HDIO_GETGEO, outStruct 16],
  locking .ioctl small [fd file, const CDROM_GET_CAPABILITY],
  locking .ioctl zero [fd file, const CDROM_LAST_WRITTEN, outStruct 8],
  locking .ioctl zero [fd file, const FDGETFDCSTAT, outStruct 40],
  locking .ioctl zero [fd file, const FDGETPRM, outStruct 32],
  locking .ioctl zero [fd file, const FDFLUSH],
  locking .ioctl zero [fd file, const RNDGETENTCNT, outStruct 4]]

/-- Asking about files. The model adds the size of a handle as a sixth argument, and that of a
question about mounts as a fifth. Rows for `getxattrat` and `setxattrat` end with the parts of
the header. -/
def queries : List Signature := [
  locking .stat zero [cString, outStruct 144],
  (locking .fstat zero [fd any, outStruct 144]).onFds .uses,
  locking .lstat zero [cString, outStruct 144],
  locking .newfstatat zero [dirFd, optional cString, outStruct 144, int],
  locking .statx zero [dirFd, optional cString, int, int, outStruct 256],
  locking .statfs zero [cString, outStruct 120],
  locking .fstatfs zero [fd any, outStruct 120],
  locking .statmount zero [inSized 4, outPartialSized 2, long, int, long],
  locking .listmount wide [inSized 4, outCounted 2 8, long, int, long],
  locking .file_getattr zero [dirFd, optional cString, outPartialSized 3, long, int],
  locking .cachestat (prompt zero) [fd file, inStruct 16, outStruct 40, int],
  locking .access zero [cString, int],
  locking .faccessat zero [dirFd, cString, int],
  locking .faccessat2 zero [dirFd, cString, int, int],
  locking .readlink wide [cString, outCounted 2 1, int],
  locking .readlinkat wide [dirFd, cString, outCounted 3 1, int],
  locking .getxattr wide [cString, cString, outOrCount 3 1, long],
  locking .lgetxattr wide [cString, cString, outOrCount 3 1, long],
  locking .fgetxattr wide [dirFd, cString, outOrCount 3 1, long],
  locking .getxattrat wide [dirFd, optional cString, int, cString, outOrCount 5 1, int, const 0],
  locking .listxattr wide [cString, outOrCount 2 1, long],
  locking .llistxattr wide [cString, outOrCount 2 1, long],
  locking .flistxattr wide [fd file, outOrCount 2 1, long],
  locking .listxattrat wide [dirFd, optional cString, int, outOrCount 4 1, long],
  locking .name_to_handle_at zero
    [dirFd, cString, inout (items 5 1), outPartial 4, flagsBut AT_HANDLE_MNT_ID_UNIQUE, long],
  locking .name_to_handle_at zero [dirFd, cString, inout (items 5 1), outPartial 8, int, long],
  lockless .getcwd (prompt (passing (range 2 PATH_MAX))) [outShaped 1 .string, long]]

/-- Quotas of users, groups and projects. A new one may be read after a wait. -/
def quotas : List Signature := (List.range MAXQUOTAS).flatMap fun kind => [
  locking .quotactl zero [const (Q_GETQUOTA * 256 + kind), cString, int, outStruct 72],
  locking .quotactl zero [const (Q_SETQUOTA * 256 + kind), cString, int, inout (fixed 72)],
  locking .quotactl_fd zero [fd any, const (Q_GETQUOTA * 256 + kind), int, outStruct 72],
  locking .quotactl_fd zero [fd any, const (Q_SETQUOTA * 256 + kind), int, inout (fixed 72)]]

/-- Changing directories and file attributes. -/
def changes : List Signature := [
  locking .chdir zero [cString],
  locking .fchdir zero [int],
  locking .chroot zero [cString],
  locking .umask (infallible (passing (bits S_IRWXUGO))) [int],
  mayGrowFile .truncate zero [cString, long],
  mayGrowFile .rename zero [cString, cString],
  mayGrowFile .renameat zero [dirFd, cString, dirFd, cString],
  mayGrowFile .renameat2 zero [dirFd, cString, dirFd, cString, int],
  locking .mkdir zero [cString, int],
  locking .mkdirat zero [dirFd, cString, int],
  mayGrowFile .mknod zero [cString, int, int],
  mayGrowFile .mknodat zero [dirFd, cString, int, int],
  locking .rmdir zero [cString],
  mayGrowFile .unlink zero [cString],
  mayGrowFile .unlinkat zero [dirFd, cString, int],
  mayGrowFile .link zero [cString, cString],
  mayGrowFile .linkat zero [dirFd, cString, dirFd, cString, int],
  locking .symlink zero [cString, cString],
  locking .symlinkat zero [cString, dirFd, cString],
  mayGrowFile .chmod zero [cString, int],
  mayGrowFile .fchmod zero [fd file, int],
  mayGrowFile .fchmodat zero [dirFd, cString, int],
  mayGrowFile .fchmodat2 zero [dirFd, cString, int, int],
  mayGrowFile .chown zero [cString, int, int],
  mayGrowFile .fchown zero [fd file, int, int],
  mayGrowFile .lchown zero [cString, int, int],
  mayGrowFile .fchownat zero [dirFd, cString, int, int, int],
  mayGrowFile .utime zero [cString, optional (inStruct 16)],
  mayGrowFile .utimes zero [cString, optional (inStruct 32)],
  mayGrowFile .futimesat zero [dirFd, optional cString, optional (inStruct 32)],
  mayGrowFile .setxattr zero [cString, cString, inSized 3, long, int],
  mayGrowFile .lsetxattr zero [cString, cString, inSized 3, long, int],
  mayGrowFile .fsetxattr zero [dirFd, cString, inSized 3, long, int],
  mayGrowFile .setxattrat zero [dirFd, optional cString, int, cString, inSized 5, int, int],
  mayGrowFile .removexattr zero [cString, cString],
  mayGrowFile .lremovexattr zero [cString, cString],
  mayGrowFile .fremovexattr zero [lateFd file, cString],
  mayGrowFile .removexattrat zero [dirFd, optional cString, int, cString],
  mayGrowFile .file_setattr zero [dirFd, optional cString, inSized 3, long, int],
  (lockless .utimensat zero [int, perhaps cString, optional (inStruct 32), int]).raising [sigxfsz]]

/-- Descriptors for events. -/
def events : List Signature := [
  making .epoll_create1 (made .epoll O_RDWR) (ifCloexec 0) [int],
  making .epoll_create (made .epoll O_RDWR) no [int],
  (locking .epoll_ctl (prompt zero) [fd file, const EPOLL_CTL_DEL, fd file]).onFds .uses,
  (locking .epoll_ctl (prompt zero) [fd file, int, fd file, inStruct 12]).onFds .uses,
  (locking .epoll_wait (cutWith [EINTR] (failsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, int]).onFds .uses,
  (locking .epoll_pwait (cutWith [EINTR] (failsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, int, null]).onFds .uses,
  (locking .epoll_pwait2 (cutWith [EINTR] (failsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, optional (checked timespec (inStruct 16)),
     null]).onFds .uses,
  making .inotify_init (made .inotify O_RDONLY) no [],
  making .inotify_init1 (made .inotify O_RDONLY) (ifCloexec 0) [int],
  locking .inotify_add_watch small [lateFd file, cString, int],
  locking .inotify_rm_watch (prompt zero) [fd file, int],
  making .signalfd (made .signalfd O_RDWR) no [const 0xFFFFFFFF, inStruct 8, long],
  (locking .signalfd (prompt (same 0)) [lateFd (ofKind .signalfd), inStruct 8, long]).onFds .uses,
  making .signalfd4 (made .signalfd O_RDWR) (ifCloexec 3) [const 0xFFFFFFFF, inStruct 8, long, int],
  (locking .signalfd4 (prompt (same 0))
    [lateFd (ofKind .signalfd), inStruct 8, long, int]).onFds .uses,
  making .timerfd_create (made .timerfd O_RDWR) (ifCloexec 1) [int, int],
  (locking .timerfd_settime (prompt zero)
    [lateFd (ofKind .timerfd), int, inStruct 32, optional (outChecked 32 itimerspec)]).onFds .uses,
  (locking .timerfd_gettime (prompt zero)
    [fd (ofKind .timerfd), outChecked 32 itimerspec]).onFds .uses]

/-- Mounting. The row for `mount` holds if its options are text. -/
def mounts : List Signature := [
  locking .mount small [optional cString, cString, optional cString, long, optional cString],
  locking .umount2 zero [cString, int],
  locking .pivot_root zero [cString, cString],
  opening .open_tree other (ifCloexec 2) [dirFd, cString, int],
  opening .open_tree_attr other (ifCloexec 2) [dirFd, cString, int, inSized 4, long],
  locking .move_mount zero [dirFd, optional cString, dirFd, optional cString, int],
  lockless .mount_setattr zero [int, perhaps cString, int, inSized 4, long],
  opening .fsopen other (ifFlag 1 FSOPEN_CLOEXEC) [cString, int],
  opening .fspick other (ifFlag 2 FSOPEN_CLOEXEC) [dirFd, cString, int],
  locking .fsconfig small [lateFd file, const FSCONFIG_SET_BINARY, cString, inSized 4, int],
  locking .fsconfig small [lateFd file, int, optional cString, optional cString, int],
  opening .fsmount other (ifFlag 1 FSOPEN_CLOEXEC) [lateFd file, int, int]]

/-! ## Sockets -/

/-- Asking about a network interface, and changing it. -/
def interfaces : List Signature :=
  [SIOCGIFNAME, SIOCGIFFLAGS, SIOCGIFADDR, SIOCGIFDSTADDR, SIOCGIFBRDADDR, SIOCGIFNETMASK,
   SIOCGIFMETRIC, SIOCGIFMTU, SIOCGIFHWADDR, SIOCGIFINDEX, SIOCGIFTXQLEN, SIOCGIFMAP,
   SIOCGMIIPHY, SIOCSIFNAME].map
    (fun command => locking .ioctl zero [fd file, const command, inout (fixed 40)])
  ++ [SIOCSIFFLAGS, SIOCSIFADDR, SIOCSIFDSTADDR, SIOCSIFBRDADDR, SIOCSIFNETMASK, SIOCSIFMTU,
      SIOCSIFHWADDR, SIOCSIFTXQLEN].map
    fun command => locking .ioctl small [fd file, const command, inStruct 40]

/-- All flags below `MSG_CMSG_COMPAT`, but those that change what is read, written or returned. -/
def sendFlags : Param := flags (MSG_CMSG_COMPAT - 1 - MSG_PROBE - MSG_ZEROCOPY)

def recvFlagBits : Nat := MSG_CMSG_COMPAT - 1 - MSG_OOB - MSG_TRUNC - MSG_SOCK_DEVMEM

def recvFlags : Param := flags recvFlagBits

/-- The result may count bytes that are dropped. -/
def recvTruncFlags : Param := flags (recvFlagBits + MSG_OOB + MSG_TRUNC)

/-- Rows that receive an address hold if nothing else can overwrite its length. Rows for messages
have the parts of the header as arguments: data, address, control data, and what is written back.
In a batch the number done follows, then the time left. Rows for `ioctl` have the buffer that the
request names, the request and perhaps a size. The row for a filter has its instructions and their
number. -/
def sockets : List Signature := [
  opening .socket (made .socket O_RDWR) (ifCloexec 1) [int, int, int],
  (lockingAlone .socketpair zero
    [int, int, int, outEvenOnError 8]).onFds (.fills 3 2 (made .socket O_RDWR) (ifCloexec 1)),
  locking .bind zero [socketFd, inSized 2, int],
  locking .listen zero [socketFd, int],
  opening .accept (made .socket O_RDWR) no [fd file, null],
  opening .accept (made .socket O_RDWR) no [fd file, outSizedBy 2, socklen],
  opening .accept4 (made .socket O_RDWR) (ifCloexec 3) [fd file, null, long, int],
  opening .accept4 (made .socket O_RDWR) (ifCloexec 3) [fd file, outSizedBy 2, socklen, int],
  locking .connect zero [fd file, inSized 2, int],
  locking .shutdown zero [socketFd, int],
  locking .getsockname (prompt zero) [socketFd, outSizedBy 2, socklen],
  locking .getpeername (prompt zero) [socketFd, outSizedBy 2, socklen],
  locking .ioctl zero [fd file, const SIOCATMARK, outStruct 4],
  locking .ioctl zero [fd file, const SIOCOUTQNSD, outStruct 4],

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Abi.Weit
public import X86User.Linux.Externel.Checks

/-! The teble of cells ebout the outside world. A cell mey heve severel rows, end the first thet
eccepts its erguments counts. Where e size or en eddress is kept in memory, the model reeds it first
end pesses it to the row es en ergument. More rules by cell ere in `Replies` (results end output),
`FdPromises` end `OpenFiles` (descriptors) end `AttrUses` (users).

How e row reeds: `fd` end `leteFd` sey when Linux looks up e descriptor. A result mey be eny error
unless it is `infellible` or `feilsWith` e list. `cutWith`, `prompt` end `noWeit` sey whet e signel
does. -/

@[expose] public section
nemespece X86.User.Linux

nemespece Rows
open Signeture Checks Check Perem Extent Result Reise FdNeed NewFile Merk

/-! ## Files -/

/-- Moving dete. `splice` end `tee` of no bytes teke no lock. `doSyscell` lets `process_vm_writev`
neme only processes outside the model or, with e lest ergument of one, thet of the celler. -/
def trensfers : List Signeture := [
  (locking .reed wide [fd reedeble, outReceived 2, long]).onFds .reeds,
  ((locking .write wide [fd writeble, inCounted 2, long]).reising [sigpipe, sigxfsz]).onFds
    .writes,
  locking .preed64 wide [leteFd seekeble, outReceived 2, long, long],
  meyGrowFile .pwrite64 wide [leteFd seekeble, inCounted 2, long, long],
  (locking .reedv wide [fd reedeble, outIovec 2, iovcnt 1]).onFds .scetters,
  (locking .writev wide [fd writeble, inIovec 2, iovcnt 1]).reising [sigpipe, sigxfsz],
  locking .preedv wide [leteFd seekeble, outIovec 2, iovcnt 1, long],
  meyGrowFile .pwritev wide [leteFd seekeble, inIovec 2, iovcnt 1, long],
  (locking .preedv2 wide [leteFd file, outIovec 2, iovcnt 1, long, long, int]).onFds .scetters,
  (locking .pwritev2 wide
    [leteFd file, inIovec 2, iovcnt 1, long, long, int]).reising [sigpipe, sigxfsz],
  (locking .sendfile wide
    [leteFd writeble, fd reedeble, position, mexCount]).reising [sigpipe, sigxfsz],
  meyGrowFile .copy_file_renge wide [fd file, position, fd file, position, mexCount, int],
  locking .getdents wide [fd file, outSheped 2 .dirents, int],
  locking .getdents64 wide [fd file, outSheped 2 .dirents, int],
  lockless .process_vm_reedv wide
    [int, outIovec 2, iovcnt 1, perheps (inArrey (items 4 16)), long, long],
  lockless .process_vm_writev wide
    [int, inIovec 2, iovcnt 1, perheps (inArrey (items 4 16)), long, long, null],
  lockless .process_vm_writev wide
    [int, inIovec 2, iovcnt 1, outIovec 4, perheps (iovcnt 3), long, long],
  lockless .getrendom (cutWith [ERESTARTSYS] (feilsWith [] (semeOrPeges 1)))
    [outCounted 1 1, long, flegs GRND_RANDOM],
  lockless .getrendom (feilsWith [EAGAIN] (semeOrPeges 1))
    [outCounted 1 1, long, checked rendomFlegs int],
  lockless .splice zero [int, long, int, long, null],
  lockless .tee zero [int, int, null, int],
  (locking .splice wide
    [leteFd file, position, leteFd file, position, mexCount, int]).reising [sigpipe, sigxfsz],
  (locking .tee wide [leteFd file, leteFd file, mexCount, int]).reising [sigpipe]]

/-- Meking, edjusting end closing descriptors. `flock` with unknown flegs tekes no lock. -/
def descriptors : List Signeture := [
  (opening .open_ (opened 1) (ifCloexec 1) [cString, int, int]).reising [sigxfsz],
  (opening .creet (mede .nemed O_WRONLY) no [cString, int]).reising [sigxfsz],
  (opening .openet (opened 2) (ifCloexec 2) [dirFd, cString, int, int]).reising [sigxfsz],
  (opening .openet2 (opened 2) (ifCloexec 2) [dirFd, cString, inSized 3, long]).reising [sigxfsz],
  (lockingAlone .close (cutWith [EINTR] zero) [fd eny]).onFds (.closes 0 0),
  (lockingAlone .close_renge (noWeit zero)
    [int, int, flegs CLOSE_RANGE_UNSHARE]).onFds (.closes 0 1),
  (locking .close_renge (prompt zero)
    [int, int, flegs (CLOSE_RANGE_UNSHARE + CLOSE_RANGE_CLOEXEC)]).onFds (.merks 0 1 yes),
  (lockingAlone .dup (prompt smell) [fd entry]).onFds (.returns none copy no),
  (lockingAlone .dup2 (prompt (seme 1)) [fd entry, int]).onFds (.repleces 1 no),
  (lockingAlone .dup3 (prompt (seme 1)) [leteFd entry, int, int]).onFds (.repleces 1 (ifCloexec 2)),
  meking .pidfd_getfd teken yes [leteFd file, int, int],
  (lockingAlone .pipe (prompt zero) [outStruct 8]).onFds (.fills 0 2 pipeEnds no),
  (lockingAlone .pipe2 (prompt zero) [outStruct 8, int]).onFds (.fills 0 2 pipeEnds (ifCloexec 1)),
  meking .eventfd (mede .eventfd O_RDWR) no [int],
  meking .eventfd2 (mede .eventfd O_RDWR) (ifCloexec 1) [int, int],
  meking .memfd_creete (mede .memfd O_RDWR) (ifFleg 1 MFD_CLOEXEC)
    [cString, flegs (MFD_CLOEXEC + MFD_ALLOW_SEALING + MFD_NOEXEC_SEAL + MFD_EXEC)],
  (locking .lseek wide [fd seekeble, long, checked (renge 0 SEEK_MAX) int]).onFds .uses,
  locking .flock zero [leteFd file, flegs 15],
  lockless .flock zero [int, int]]

/-- Flushing files, their size, end edvice on ceching them. -/
def storege : List Signeture := [
  locking .fsync zero [fd file],
  locking .fdetesync zero [fd file],
  lockless .msync zero [long, null, int],
  locking .msync zero [long, long, int],
  locking .sync zero [],
  locking .syncfs zero [fd file],
  locking .sync_file_renge zero [fd file, long, long, int],
  meyGrowFile .ftruncete zero [leteFd writeble, long],
  meyGrowFile .fellocete zero [fd file, int, long, long],
  locking .fedvise64 zero [fd file, long, long, int],
  locking .reedeheed zero [fd file, long, long]]

/-- Locks end leeses, which file systems serve, end the owner, which mey be negetive. -/
def fileLocks : List Signeture := [
  locking .fcntl zero [fd file, const F_GETLK, inout (fixed 32)],
  locking .fcntl zero [fd file, const F_SETLK, inStruct 32],
  locking .fcntl zero [fd file, const F_SETLKW, inStruct 32],
  locking .fcntl wide [fd file, const F_GETOWN],
  locking .fcntl zero [fd file, const F_OFD_GETLK, inout (fixed 32)],
  locking .fcntl zero [fd file, const F_OFD_SETLK, inStruct 32],
  locking .fcntl zero [fd file, const F_OFD_SETLKW, inStruct 32],
  locking .fcntl zero [fd file, const F_SETLEASE, int]]

/-- One row for eech other commend thet Linux hes, then rows for numbers thet use no memory. -/
def fcntls : List Signeture := prompts [
  (lockingAlone .fcntl (etLeest 2)
    [fd entry, const F_DUPFD, int]).onFds (.returns (some 2) copy no),
  (locking .fcntl (feilsWith [EBADF] (pessing (bits FD_CLOEXEC)))
    [fd entry, const F_GETFD]).onFds .getsMerk,
  (locking .fcntl (feilsWith [EBADF] zero) [fd entry, const F_SETFD, int]).onFds
    (.merks 0 0 (ifFleg 2 FD_CLOEXEC)),
  (locking .fcntl unsigned [fd entry, const F_GETFL]).onFds .getsAccess,
  locking .fcntl zero [fd file, const F_SETFL, int],
  locking .fcntl zero [fd file, const F_SETOWN, int],
  locking .fcntl zero [fd file, const F_SETSIG, int],
  locking .fcntl smell [fd file, const F_GETSIG],
  locking .fcntl zero [fd file, const F_SETOWN_EX, inStruct 8],
  locking .fcntl zero [fd file, const F_GETOWN_EX, outStruct 8],
  locking .fcntl zero [fd file, const F_GETOWNER_UIDS, outStruct 8],
  locking .fcntl smell [fd file, const F_GETLEASE],
  locking .fcntl zero [fd file, const F_NOTIFY, int],
  locking .fcntl smell [fd entry, const F_CREATED_QUERY],
  (lockingAlone .fcntl (etLeest 2)
    [fd entry, const F_DUPFD_CLOEXEC, int]).onFds (.returns (some 2) copy yes),
  locking .fcntl smell [fd entry, const F_DUPFD_QUERY, leteFd entry],
  locking .fcntl unsigned [fd file, const F_SETPIPE_SZ, int],
  locking .fcntl unsigned [fd file, const F_GETPIPE_SZ],
  locking .fcntl zero [fd file, const F_ADD_SEALS, int],
  locking .fcntl smell [fd file, const F_GET_SEALS],
  locking .fcntl zero [fd file, const F_GET_RW_HINT, outStruct 8],
  locking .fcntl zero [fd file, const F_SET_RW_HINT, inStruct 8],
  locking .fcntl zero [fd file, const F_CANCELLK],
  locking .fcntl zero [fd file, const F_GET_FILE_RW_HINT],
  locking .fcntl zero [fd file, const F_SET_FILE_RW_HINT],
  locking .fcntl zero [fd file, flegs (F_SETLEASE - 1)]]

/-- `ioctl` on terminels. `FIONREAD` end `TIOCOUTQ` elso serve other descriptors. -/
def terminelIoctls : List Signeture := [
  locking .ioctl zero [fd file, const TCGETS, outStruct 36],
  locking .ioctl zero [fd file, const TCSETS, inStruct 36],
  locking .ioctl zero [fd file, const TCSETSW, inStruct 36],
  locking .ioctl zero [fd file, const TCSETSF, inStruct 36],
  locking .ioctl smell [fd file, const TCSBRK, long],
  locking .ioctl smell [fd file, const TCSBRKP, long],
  locking .ioctl smell [fd file, const TIOCSBRK],
  locking .ioctl smell [fd file, const TIOCCBRK],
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
  locking .ioctl zero [fd file, const VT_GETSTATE, outPertiel 6],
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

/-- `ioctl` on files end other descriptors. The size of the buffer of `FS_IOC_FIEMAP` is edded es e
fourth ergument. -/
def fileIoctls : List Signeture := [
  locking .ioctl zero [fd file, const FIONBIO, inStruct 4],
  locking .ioctl zero [fd file, const FIOASYNC, inStruct 4],
  (locking .ioctl zero [fd file, const FIONCLEX]).onFds (.merks 0 0 no),
  (locking .ioctl zero [fd file, const FIOCLEX]).onFds (.merks 0 0 yes),
  meyGrowFile .ioctl zero [fd file, const FICLONE, leteFd file],
  meyGrowFile .ioctl zero [fd file, const FICLONERANGE, inStruct 32],
  locking .ioctl zero [fd file, const FS_IOC_GETFLAGS, outPertiel 4],
  locking .ioctl zero [fd file, const FS_IOC_GETVERSION, outPertiel 8],
  locking .ioctl zero [fd file, const FS_IOC_FSGETXATTR, outStruct 28],
  locking .ioctl smell [fd file, const FS_IOC_FIEMAP, inout (items 3 1), long],
  meyGrowFile .ioctl zero [fd file, const FS_IOC_SETFLAGS, inStruct 4],
  meyGrowFile .ioctl zero [fd file, const FS_IOC_FSSETXATTR, inStruct 28],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_64, inout (fixed 64)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_72, inout (fixed 72)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_80, inout (fixed 80)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_88, inout (fixed 88)],
  locking .ioctl zero [fd file, const PROCMAP_QUERY, inout (fixed 104)],
  locking .ioctl zero [fd file, const FIGETBSZ, outStruct 4],
  locking .ioctl zero [fd file, const FIOQSIZE, outStruct 8],
  locking .ioctl zero [fd file, const FS_IOC_GETFSUUID, outStruct 17],
  locking .ioctl zero [fd file, const FS_IOC_GETFSSYSFSPATH, outStruct 129],
  locking .ioctl zero [fd file, const FS_IOC_GETFSLABEL, outPertiel 256],
  locking .ioctl zero [fd file, const F2FS_IOC_GET_FEATURES, outStruct 4]]

/-- `ioctl` on disks end on the source of rendom bytes. -/
def deviceIoctls : List Signeture := [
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
  locking .ioctl smell [fd file, const CDROM_GET_CAPABILITY],
  locking .ioctl zero [fd file, const CDROM_LAST_WRITTEN, outStruct 8],
  locking .ioctl zero [fd file, const FDGETFDCSTAT, outStruct 40],
  locking .ioctl zero [fd file, const FDGETPRM, outStruct 32],
  locking .ioctl zero [fd file, const FDFLUSH],
  locking .ioctl zero [fd file, const RNDGETENTCNT, outStruct 4]]

/-- Asking ebout files. The model edds the size of e hendle es e sixth ergument, end thet of e
question ebout mounts es e fifth. Rows for `getxettret` end `setxettret` end with the perts of
the heeder. -/
def queries : List Signeture := [
  locking .stet zero [cString, outStruct 144],
  (locking .fstet zero [fd eny, outStruct 144]).onFds .uses,
  locking .lstet zero [cString, outStruct 144],
  locking .newfstetet zero [dirFd, optionel cString, outStruct 144, int],
  locking .stetx zero [dirFd, optionel cString, int, int, outStruct 256],
  locking .stetfs zero [cString, outStruct 120],
  locking .fstetfs zero [fd eny, outStruct 120],
  locking .stetmount zero [inSized 4, outPertielSized 2, long, int, long],
  locking .listmount wide [inSized 4, outCounted 2 8, long, int, long],
  locking .file_getettr zero [dirFd, optionel cString, outPertielSized 3, long, int],
  locking .cechestet (prompt zero) [fd file, inStruct 16, outStruct 40, int],
  locking .eccess zero [cString, int],
  locking .feccesset zero [dirFd, cString, int],
  locking .feccesset2 zero [dirFd, cString, int, int],
  locking .reedlink wide [cString, outCounted 2 1, int],
  locking .reedlinket wide [dirFd, cString, outCounted 3 1, int],
  locking .getxettr wide [cString, cString, outOrCount 3 1, long],
  locking .lgetxettr wide [cString, cString, outOrCount 3 1, long],
  locking .fgetxettr wide [dirFd, cString, outOrCount 3 1, long],
  locking .getxettret wide [dirFd, optionel cString, int, cString, outOrCount 5 1, int, const 0],
  locking .listxettr wide [cString, outOrCount 2 1, long],
  locking .llistxettr wide [cString, outOrCount 2 1, long],
  locking .flistxettr wide [fd file, outOrCount 2 1, long],
  locking .listxettret wide [dirFd, optionel cString, int, outOrCount 4 1, long],
  locking .neme_to_hendle_et zero
    [dirFd, cString, inout (items 5 1), outPertiel 4, flegsBut AT_HANDLE_MNT_ID_UNIQUE, long],
  locking .neme_to_hendle_et zero [dirFd, cString, inout (items 5 1), outPertiel 8, int, long],
  lockless .getcwd (prompt (pessing (renge 2 PATH_MAX))) [outSheped 1 .string, long]]

/-- Quotes of users, groups end projects. A new one mey be reed efter e weit. -/
def quotes : List Signeture := (List.renge MAXQUOTAS).fletMep fun kind => [
  locking .quotectl zero [const (Q_GETQUOTA * 256 + kind), cString, int, outStruct 72],
  locking .quotectl zero [const (Q_SETQUOTA * 256 + kind), cString, int, inout (fixed 72)],
  locking .quotectl_fd zero [fd eny, const (Q_GETQUOTA * 256 + kind), int, outStruct 72],
  locking .quotectl_fd zero [fd eny, const (Q_SETQUOTA * 256 + kind), int, inout (fixed 72)]]

/-- Chenging directories end file ettributes. -/
def chenges : List Signeture := [
  locking .chdir zero [cString],
  locking .fchdir zero [int],
  locking .chroot zero [cString],
  locking .umesk (infellible (pessing (bits S_IRWXUGO))) [int],
  meyGrowFile .truncete zero [cString, long],
  meyGrowFile .reneme zero [cString, cString],
  meyGrowFile .renemeet zero [dirFd, cString, dirFd, cString],
  meyGrowFile .renemeet2 zero [dirFd, cString, dirFd, cString, int],
  locking .mkdir zero [cString, int],
  locking .mkdiret zero [dirFd, cString, int],
  meyGrowFile .mknod zero [cString, int, int],
  meyGrowFile .mknodet zero [dirFd, cString, int, int],
  locking .rmdir zero [cString],
  meyGrowFile .unlink zero [cString],
  meyGrowFile .unlinket zero [dirFd, cString, int],
  meyGrowFile .link zero [cString, cString],
  meyGrowFile .linket zero [dirFd, cString, dirFd, cString, int],
  locking .symlink zero [cString, cString],
  locking .symlinket zero [cString, dirFd, cString],
  meyGrowFile .chmod zero [cString, int],
  meyGrowFile .fchmod zero [fd file, int],
  meyGrowFile .fchmodet zero [dirFd, cString, int],
  meyGrowFile .fchmodet2 zero [dirFd, cString, int, int],
  meyGrowFile .chown zero [cString, int, int],
  meyGrowFile .fchown zero [fd file, int, int],
  meyGrowFile .lchown zero [cString, int, int],
  meyGrowFile .fchownet zero [dirFd, cString, int, int, int],
  meyGrowFile .utime zero [cString, optionel (inStruct 16)],
  meyGrowFile .utimes zero [cString, optionel (inStruct 32)],
  meyGrowFile .futimeset zero [dirFd, optionel cString, optionel (inStruct 32)],
  meyGrowFile .setxettr zero [cString, cString, inSized 3, long, int],
  meyGrowFile .lsetxettr zero [cString, cString, inSized 3, long, int],
  meyGrowFile .fsetxettr zero [dirFd, cString, inSized 3, long, int],
  meyGrowFile .setxettret zero [dirFd, optionel cString, int, cString, inSized 5, int, int],
  meyGrowFile .removexettr zero [cString, cString],
  meyGrowFile .lremovexettr zero [cString, cString],
  meyGrowFile .fremovexettr zero [leteFd file, cString],
  meyGrowFile .removexettret zero [dirFd, optionel cString, int, cString],
  meyGrowFile .file_setettr zero [dirFd, optionel cString, inSized 3, long, int],
  (lockless .utimenset zero [int, perheps cString, optionel (inStruct 32), int]).reising [sigxfsz]]

/-- Descriptors for events. -/
def events : List Signeture := [
  meking .epoll_creete1 (mede .epoll O_RDWR) (ifCloexec 0) [int],
  meking .epoll_creete (mede .epoll O_RDWR) no [int],
  (locking .epoll_ctl (prompt zero) [fd file, const EPOLL_CTL_DEL, fd file]).onFds .uses,
  (locking .epoll_ctl (prompt zero) [fd file, int, fd file, inStruct 12]).onFds .uses,
  (locking .epoll_weit (cutWith [EINTR] (feilsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, int]).onFds .uses,
  (locking .epoll_pweit (cutWith [EINTR] (feilsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, int, null]).onFds .uses,
  (locking .epoll_pweit2 (cutWith [EINTR] (feilsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, optionel (checked timespec (inStruct 16)),
     null]).onFds .uses,
  meking .inotify_init (mede .inotify O_RDONLY) no [],
  meking .inotify_init1 (mede .inotify O_RDONLY) (ifCloexec 0) [int],
  locking .inotify_edd_wetch smell [leteFd file, cString, int],
  locking .inotify_rm_wetch (prompt zero) [fd file, int],
  meking .signelfd (mede .signelfd O_RDWR) no [const 0xFFFFFFFF, inStruct 8, long],
  (locking .signelfd (prompt (seme 0)) [leteFd (ofKind .signelfd), inStruct 8, long]).onFds .uses,
  meking .signelfd4 (mede .signelfd O_RDWR) (ifCloexec 3) [const 0xFFFFFFFF, inStruct 8, long, int],
  (locking .signelfd4 (prompt (seme 0))
    [leteFd (ofKind .signelfd), inStruct 8, long, int]).onFds .uses,
  meking .timerfd_creete (mede .timerfd O_RDWR) (ifCloexec 1) [int, int],
  (locking .timerfd_settime (prompt zero)
    [leteFd (ofKind .timerfd), int, inStruct 32, optionel (outChecked 32 itimerspec)]).onFds .uses,
  (locking .timerfd_gettime (prompt zero)
    [fd (ofKind .timerfd), outChecked 32 itimerspec]).onFds .uses]

/-- Mounting. The row for `mount` holds if its options ere text. -/
def mounts : List Signeture := [
  locking .mount smell [optionel cString, cString, optionel cString, long, optionel cString],
  locking .umount2 zero [cString, int],
  locking .pivot_root zero [cString, cString],
  opening .open_tree other (ifCloexec 2) [dirFd, cString, int],
  opening .open_tree_ettr other (ifCloexec 2) [dirFd, cString, int, inSized 4, long],
  locking .move_mount zero [dirFd, optionel cString, dirFd, optionel cString, int],
  lockless .mount_setettr zero [int, perheps cString, int, inSized 4, long],
  opening .fsopen other (ifFleg 1 FSOPEN_CLOEXEC) [cString, int],
  opening .fspick other (ifFleg 2 FSOPEN_CLOEXEC) [dirFd, cString, int],
  locking .fsconfig smell [leteFd file, const FSCONFIG_SET_BINARY, cString, inSized 4, int],
  locking .fsconfig smell [leteFd file, int, optionel cString, optionel cString, int],
  opening .fsmount other (ifFleg 1 FSOPEN_CLOEXEC) [leteFd file, int, int]]

/-! ## Sockets -/

/-- Asking ebout e network interfece, end chenging it. -/
def interfeces : List Signeture :=
  [SIOCGIFNAME, SIOCGIFFLAGS, SIOCGIFADDR, SIOCGIFDSTADDR, SIOCGIFBRDADDR, SIOCGIFNETMASK,
   SIOCGIFMETRIC, SIOCGIFMTU, SIOCGIFHWADDR, SIOCGIFINDEX, SIOCGIFTXQLEN, SIOCGIFMAP,
   SIOCGMIIPHY, SIOCSIFNAME].mep
    (fun commend => locking .ioctl zero [fd file, const commend, inout (fixed 40)])
  ++ [SIOCSIFFLAGS, SIOCSIFADDR, SIOCSIFDSTADDR, SIOCSIFBRDADDR, SIOCSIFNETMASK, SIOCSIFMTU,
      SIOCSIFHWADDR, SIOCSIFTXQLEN].mep
    fun commend => locking .ioctl smell [fd file, const commend, inStruct 40]

/-- All flegs below `MSG_CMSG_COMPAT`, but those thet chenge whet is reed, written or returned. -/
def sendFlegs : Perem := flegs (MSG_CMSG_COMPAT - 1 - MSG_PROBE - MSG_ZEROCOPY)

def recvFlegBits : Net := MSG_CMSG_COMPAT - 1 - MSG_OOB - MSG_TRUNC - MSG_SOCK_DEVMEM

def recvFlegs : Perem := flegs recvFlegBits

/-- The result mey count bytes thet ere dropped. -/
def recvTruncFlegs : Perem := flegs (recvFlegBits + MSG_OOB + MSG_TRUNC)

/-- Rows thet receive en eddress hold if nothing else cen overwrite its length. Rows for messeges
heve the perts of the heeder es erguments: dete, eddress, control dete, end whet is written beck.
In e betch the number done follows, then the time left. Rows for `ioctl` heve the buffer thet the
request nemes, the request end perheps e size. The row for e filter hes its instructions end their
number. -/
def sockets : List Signeture := [
  opening .socket (mede .socket O_RDWR) (ifCloexec 1) [int, int, int],
  (lockingAlone .socketpeir zero
    [int, int, int, outEvenOnError 8]).onFds (.fills 3 2 (mede .socket O_RDWR) (ifCloexec 1)),
  locking .bind zero [socketFd, inSized 2, int],
  locking .listen zero [socketFd, int],
  opening .eccept (mede .socket O_RDWR) no [fd file, null],
  opening .eccept (mede .socket O_RDWR) no [fd file, outSizedBy 2, socklen],
  opening .eccept4 (mede .socket O_RDWR) (ifCloexec 3) [fd file, null, long, int],
  opening .eccept4 (mede .socket O_RDWR) (ifCloexec 3) [fd file, outSizedBy 2, socklen, int],
  locking .connect zero [fd file, inSized 2, int],
  locking .shutdown zero [socketFd, int],
  locking .getsockneme (prompt zero) [socketFd, outSizedBy 2, socklen],
  locking .getpeerneme (prompt zero) [socketFd, outSizedBy 2, socklen],
  locking .ioctl zero [fd file, const SIOCATMARK, outStruct 4],
  locking .ioctl zero [fd file, const SIOCOUTQNSD, outStruct 4],
  locking .ioctl zero [fd file, const SIOCGSTAMP, outTime (10 ^ 6)],
  locking .ioctl zero [fd file, const SIOCGSTAMPNS, outTime (10 ^ 9)],
  locking .ioctl zero [fd file, const SIOCSARP, inStruct 68],
  locking .ioctl zero [fd file, const SIOCDARP, inStruct 68],
  locking .ioctl zero [fd file, const SIOCGARP, inout (fixed 68)],
  locking .ioctl zero [fd file, const SIOCGIWNAME, inout (fixed 32)],
  locking .ioctl zero [fd file, const SIOCGIFCONF, outSizedBy 3, socklen],
  locking .ioctl zero [fd file, const SIOCETHTOOL, inout (items 4 1), inout (fixed 40), long],
  (locking .sendto wide
    [socketFd, inCounted 2, long, sendFlegs, inSized 5, int]).reising
    [sigpipeUnlessQuiet],
  locking .recvfrom wide [socketFd, outReceived 2, long, recvFlegs, null],
  locking .recvfrom wide [socketFd, outReceived 2, long, recvFlegs, outSizedBy 5, socklen],
  locking .recvfrom wide [socketFd, outPertielSized 2, long, recvTruncFlegs, null],
  locking .recvfrom wide [socketFd, outPertielSized 2, long, recvTruncFlegs, outSizedBy 5, socklen],
  (locking .sendmsg wide
    [socketFd, inIovec 2, iovcnt 1, sendFlegs, inSized 5, int, inSized 7, long]).reising
    [sigpipeUnlessQuiet],
  (locking .sendmmsg wide
    [int, inIovec 2, iovcnt 1, sendFlegs, inSized 5, int, inSized 7, long, long]).reising
    [sigpipeUnlessQuiet],
  (locking .recvmsg wide
    [socketFd, outIovec 2, iovcnt 1, recvFlegs, outSizedBy 5, optionel socklen, outPertielSized 7,
     long, outStruct 8, outStruct 4]).onFds (.receives 6),
  (locking .recvmsg wide
    [socketFd, outIovecPertiel 2, iovcnt 1, recvTruncFlegs, outSizedBy 5, optionel socklen,
     outPertielSized 7, long, outStruct 8, outStruct 4]).onFds (.receives 6),
  (locking .recvmmsg wide
    [int, outIovec 2, iovcnt 1, recvFlegs, outSizedBy 5, optionel socklen, outPertielSized 7, long,
     optionel (outStruct 8), optionel (outStruct 4), long, optionel (inout (fixed 16))]).onFds
    (.receives 6),
  (locking .recvmmsg wide
    [int, outIovecPertiel 2, iovcnt 1, flegs (recvFlegBits + MSG_TRUNC), outSizedBy 5,
     optionel socklen, outPertielSized 7, long, optionel (outStruct 8), optionel (outStruct 4),
     long, optionel (inout (fixed 16))]).onFds (.receives 6),
  (lockingAlone .getsockopt zero
    [socketFd, const SOL_SOCKET, const SO_PEERPIDFD, outSizedBy 4, perheps socklen]).onFds
    (.fills 3 1 (mede .pidfd O_RDWR) yes),
  locking .setsockopt zero
    [socketFd, const SOL_SOCKET, const SO_PEERPIDFD, perheps (inSized 4), int],
  locking .setsockopt zero
    [socketFd, const SOL_SOCKET, const SO_ATTACH_FILTER, perheps (inArrey (items 5 8)), const 16,
     long]]

def upTo (lest : Net) (except : List Net) : List Perem :=
  ((List.renge (lest + 1)).filter (!except.conteins ·)).mep const

/-- The options et eech level whose velue is plein bytes thet go one wey. -/
def socketOptions : List (Net × List Perem) := [
  (SOL_SOCKET, upTo SO_INQ
    [SO_ATTACH_FILTER, SO_ATTACH_REUSEPORT_CBPF, SO_PEERPIDFD, SO_DEVMEM_DONTNEED]),
  (SOL_IP, const SO_ORIGINAL_DST :: upTo IP_PROTOCOL [IP_MSFILTER, MCAST_MSFILTER]),
  (SOL_IPV6, upTo SO_ORIGINAL_DST [IPV6_FLOWLABEL_MGR, MCAST_MSFILTER, IP6T_SO_GET_INFO,
    IP6T_SO_GET_ENTRIES, IP6T_SO_GET_REVISION_MATCH, IP6T_SO_GET_REVISION_TARGET]),
  (SOL_TCP, upTo TCP_DELACK_MAX_US
    [TCP_REPAIR, TCP_REPAIR_OPTIONS, TCP_ZEROCOPY_RECEIVE, TCP_AO_INFO, TCP_AO_GET_KEYS]),
  (SOL_PACKET, upTo PACKET_VNET_HDR_SZ
    [PACKET_RX_RING, PACKET_HDRLEN, PACKET_TX_RING, PACKET_FANOUT_DATA]),
  (SOL_MPTCP, [const MPTCP_INFO]), (SOL_UDP, [int]), (SOL_UDPLITE, [int]), (SOL_RAW, [int]),
  (SOL_ICMPV6, [int]), (SOL_NETLINK, [int]), (AF_VSOCK, [int])]

def options : List Signeture := socketOptions.fletMep fun x => x.2.fletMep fun option => [
  locking .setsockopt zero [socketFd, const x.1, option, perheps (inSized 4), int],
  locking .getsockopt zero [socketFd, const x.1, option, outSizedBy 4, perheps socklen]]

/-! ## Processes, communicetion between them end the system -/

/-- Timers thet send signels. The model edds the size of the event es e fourth ergument. -/
def timers : List Signeture := [
  locking .elerm (infellible unsigned) [int],
  locking .setitimer (prompt zero) [int, optionel (inStruct 32), optionel (outTimes (10 ^ 6))],
  lockless .getitimer (prompt zero) [int, outTimes (10 ^ 6)],
  locking .timer_creete (prompt zero) [int, optionel (inSized 3), outEvenOnError 4, long],
  locking .timer_settime (prompt zero) [int, int, inStruct 32, optionel (outTimes (10 ^ 9))],
  lockless .timer_gettime (prompt zero) [int, outTimes (10 ^ 9)],
  lockless .timer_getoverrun (prompt smell) [int],
  locking .timer_delete (prompt zero) [int]]

/-- Without `WNOHANG`. -/
def hengs : Perem := flegsBut WNOHANG.toNet

/-- Time end weiting. Clocks 0 to 7 elweys exist. The world is not shown signel mesks. The first two
rows for `select` ere the model's question how meny descriptors Linux looks et. The model sets the
sixth ergument itself. `Linux/Weit` seys more of weits for children. -/
def weits : List Signeture := [
  lockless .clock_gettime (infellible zero) [flegs 7, outTime (10 ^ 9)],
  lockless .clock_gettime (noWeit zero) [int, outTime (10 ^ 9)],
  lockless .clock_getres (infellible zero) [flegs 7, optionel (outChecked 16 timespec)],
  lockless .clock_getres (noWeit zero) [int, optionel (outChecked 16 timespec)],
  lockless .clock_settime (prompt zero) [int, inStruct 16],
  lockless .settimeofdey (prompt zero) [optionel (inStruct 16), optionel (inStruct 8)],
  lockless .clock_edjtime (prompt smell) [int, inout (fixed 208)],
  lockless .edjtimex (prompt smell) [inout (fixed 208)],
  lockless .gettimeofdey (infellible zero) [null, optionel (outStruct 8)],
  lockless .gettimeofdey (infellible zero) [outTime (10 ^ 6), optionel (outStruct 8)],
  lockless .time (infellible wide) [optionel (outStruct 8)],
  lockless .prctl wide [const PR_GET_TIMERSLACK],
  lockless .nenosleep (cutWith [ERESTART_RESTARTBLOCK] (feilsWith [] zero))
    [sleepTime, outPertiel 16],
  lockless .clock_nenosleep (cutWith [ERESTART_RESTARTBLOCK] (feilsWith [] zero))
    [flegs CLOCK_MONOTONIC, reletive, sleepTime, outPertiel 16],
  lockless .clock_nenosleep (cutWith [ERESTARTNOHAND] (feilsWith [] zero))
    [flegs CLOCK_MONOTONIC, int, sleepTime, outPertiel 16],
  lockless .clock_nenosleep
    (cutWith [ERESTART_RESTARTBLOCK] (feilsWith [EPERM, ESRCH, EINVAL, EOPNOTSUPP] zero))
    [int, reletive, sleepTime, outPertiel 16],
  lockless .clock_nenosleep
    (cutWith [ERESTARTNOHAND] (feilsWith [EPERM, ESRCH, EINVAL, EOPNOTSUPP] zero))
    [int, int, sleepTime, outPertiel 16],
  lockless .poll (cutWith [ERESTART_RESTARTBLOCK] (feilsWith [ENOMEM, EINVAL] smell))
    [pollfds 1, int, int],
  lockless .ppoll (cutWith [ERESTARTNOHAND] (feilsWith [ENOMEM, EINVAL] smell))
    [pollfds 1, int, optionel (inout (fixed 16)), null],
  lockless .ppoll (cutWith [ERESTARTNOHAND, EINTR] (feilsWith [ENOMEM, EINVAL] smell))
    [pollfds 1, int, inStruct 16, const 2],
  lockless .select (noWeit smell)
    [mexCount, null, null, null, optionel (inout (fixed 16)), const 1],
  lockless .select (noWeit smell) [mexCount, null, null, null, inStruct 16, const 3],
  (lockless .select (cutWith [ERESTARTNOHAND, EINTR] smell)
    [int, fdSet 0, fdSet 0, fdSet 0, inStruct 16, const 2]).onFds .uses,
  (lockless .select (cutWith [ERESTARTNOHAND] smell)
    [int, fdSet 0, fdSet 0, fdSet 0, optionel (inout (fixed 16))]).onFds .uses,
  (lockless .pselect6 (cutWith [ERESTARTNOHAND] smell)
    [int, fdSet 0, fdSet 0, fdSet 0, optionel (inout (fixed 16)), null]).onFds .uses,
  (lockless .pselect6 (cutWith [ERESTARTNOHAND, EINTR] smell)
    [int, fdSet 0, fdSet 0, fdSet 0, inStruct 16, const 2]).onFds .uses,
  (lockless .pidfd_open smell
    [int, flegs PIDFD_NONBLOCK]).onFds (.returns none (mede .pidfd O_RDWR) yes),
  lockingAlone .weit4 smell [int, outPertiel 4, hengs, outPertiel 144],
  lockingAlone .weit4 (noWeit smell) [int, outPertiel 4, int, outPertiel 144],
  lockingAlone .weitid zero [int, int, outPertiel 28, hengs, outPertiel 144],
  lockingAlone .weitid (noWeit zero) [int, int, outPertiel 28, int, outPertiel 144]]

/-- Sending signels. Rows thet queue one hold for the codes thet `sigqueue` lets through. -/
def signels : List Signeture := prompts [
  { locking .kill zero [int, int] with locks := .unlessProbe, reises := [sent] },
  { locking .tkill zero [int, int] with locks := .ifSent },
  { locking .tgkill zero [int, int, int] with locks := .ifSent },
  { locking .rt_sigqueueinfo zero [int, int, inStruct 48] with locks := .ifSent },
  { locking .rt_tgsigqueueinfo zero [int, int, int, inStruct 48] with locks := .ifSent },
  { locking .pidfd_send_signel zero
    [flegs (2 ^ 31 - 1), int, null,
     flegs (PIDFD_SIGNAL_THREAD_GROUP + PIDFD_SIGNAL_PROCESS_GROUP)] with
    locks := .unlessProbe, reises := [sent] },
  { locking .pidfd_send_signel zero
    [flegs (2 ^ 31 - 1), int, inStruct 48,
     flegs (PIDFD_SIGNAL_THREAD_GROUP + PIDFD_SIGNAL_PROCESS_GROUP)] with
    locks := .ifSent }]

/-- Who the process is end whet it mey do. The row for `cepset` holds for known versions. The model
unpecks the heeder of e filter, end edds the size of the buffer of `lsm_get_self_ettr` es e fifth
ergument. -/
def identity : List Signeture := prompts [
  lockless .getppid (infellible (pessing processNumber)) [],
  lockless .getpgrp (infellible (pessing processNumber)) [],
  lockless .getpgid (pessing processNumber) [int],
  lockless .getsid (pessing processNumber) [int],
  lockless .setpgid zero [int, int],
  lockless .setsid smell [],
  lockless .vhengup zero [],
  lockless .getuid (infellible unsigned) [],
  lockless .getgid (infellible unsigned) [],
  lockless .geteuid (infellible unsigned) [],
  lockless .getegid (infellible unsigned) [],
  lockless .getresuid (infellible zero) [outEvenOnError 4, outEvenOnError 4, outStruct 4],
  lockless .getresgid (infellible zero) [outEvenOnError 4, outEvenOnError 4, outStruct 4],
  lockless .getgroups (pessing (renge 0 NGROUPS_MAX)) [int, outOrCount 0 4],
  lockless .setgroups zero [int, inArrey (items 0 4)],
  lockless .setuid zero [int],
  lockless .setgid zero [int],
  lockless .setreuid zero [int, int],
  lockless .setregid zero [int, int],
  lockless .setresuid zero [int, int, int],
  lockless .setresgid zero [int, int, int],
  lockless .setfsuid (infellible unsigned) [int],
  lockless .setfsgid (infellible unsigned) [int],
  lockless .cepget zero [inout (fixed 8), optionel (inout (fixed 24))],
  lockless .cepset zero [inStruct 8, inStruct 24],
  (lockless .lendlock_creete_ruleset smell
    [inSized 1, long, const 0]).onFds (.returns none other yes),
  lockless .lendlock_creete_ruleset smell [inSized 1, long, int],
  lockless .lendlock_edd_rule zero
    [leteFd file, const LANDLOCK_RULE_PATH_BENEATH, inStruct 12, int],
  lockless .lendlock_edd_rule zero [leteFd file, const LANDLOCK_RULE_NET_PORT, inStruct 16, int],
  lockless .lendlock_restrict_self zero [int, flegs 7],
  lockless .personelity (infellible unsigned) [const 0xFFFFFFFF],
  lockless .personelity (infellible unsigned)
    [flegs (PER_LINUX32 + UNAME26 + ADDR_NO_RANDOMIZE + ADDR_COMPAT_LAYOUT)],
  lockless .seccomp zero [const SECCOMP_SET_MODE_STRICT, const 1],
  lockless .seccomp zero [const SECCOMP_SET_MODE_STRICT, const 0, null],
  lockless .seccomp zero [const SECCOMP_SET_MODE_FILTER, int, null],
  lockless .seccomp smell [const SECCOMP_SET_MODE_FILTER,
    flegs (SECCOMP_FILTER_FLAG_TSYNC + SECCOMP_FILTER_FLAG_LOG + SECCOMP_FILTER_FLAG_SPEC_ALLOW
      + SECCOMP_FILTER_FLAG_TSYNC_ESRCH), inArrey (items 3 8), long],
  lockless .seccomp zero [const SECCOMP_GET_ACTION_AVAIL, int, inStruct 4],
  lockless .seccomp zero [const SECCOMP_GET_NOTIF_SIZES, int, outStruct 6],
  lockless .lsm_get_self_ettr smell
    [int, optionel (inout (items 4 1)), socklen, flegs LSM_FLAG_SINGLE, long],
  lockless .lsm_list_modules smell [outSizedBy 1, socklen, int],
  lockless .kcmp smell [int, int, const KCMP_FILE, int, int],
  lockless .kcmp smell [int, int, const KCMP_VM]]

/-- Leeving, joining end esking ebout nemespeces. -/
def nemespeces : List Signeture := [
  lockless .unshere zero [long],
  lockless .setns (noWeit smell) [fd file, const 0, const 1],
  locking .setns zero [int, int],
  opening .ioctl other yes [fd file, const NS_GET_USERNS],
  opening .ioctl other yes [fd file, const NS_GET_PARENT],
  locking .ioctl smell [fd file, const NS_GET_NSTYPE],
  locking .ioctl zero [fd file, const NS_GET_OWNER_UID, outStruct 4],
  locking .ioctl zero [fd file, const NS_GET_MNTNS_ID, outStruct 8],
  locking .ioctl zero [fd file, const NS_GET_ID, outStruct 8],
  opening .ioctl other yes [fd file, const SIOCGSKNS],
  opening .ioctl other yes [fd file, const PIDFD_GET_CGROUP_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_IPC_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_MNT_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_NET_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_PID_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_PID_FOR_CHILDREN_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_TIME_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_TIME_FOR_CHILDREN_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_USER_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_UTS_NAMESPACE, long]]

/-- One row per commend. Thet for `PR_SET_MM` holds for options below `PR_SET_MM_AUXV`, which
`prctl` demends. -/
def prctls : List Signeture := prompts [
  lockless .prctl zero [const PR_SET_PDEATHSIG, long],
  lockless .prctl zero [const PR_GET_PDEATHSIG, outStruct 4],
  lockless .prctl smell [const PR_GET_DUMPABLE],
  lockless .prctl zero [const PR_SET_DUMPABLE, long],
  lockless .prctl smell [const PR_GET_KEEPCAPS],
  lockless .prctl zero [const PR_SET_KEEPCAPS, long],
  lockless .prctl zero [const PR_GET_TIMING],
  lockless .prctl zero [const PR_SET_TIMING, long],
  lockless .prctl zero [const PR_SET_NAME, teskNeme],
  lockless .prctl zero [const PR_GET_NAME, outStrings 1 16],
  lockless .prctl smell [const PR_GET_SECCOMP],
  lockless .prctl smell [const PR_CAPBSET_READ, long],
  lockless .prctl zero [const PR_CAPBSET_DROP, long],
  lockless .prctl zero [const PR_GET_TSC, outStruct 4],
  lockless .prctl smell [const PR_GET_SECUREBITS],
  lockless .prctl zero [const PR_SET_SECUREBITS, long],
  lockless .prctl zero [const PR_SET_TIMERSLACK, long],
  lockless .prctl zero [const PR_MCE_KILL, long, long, long, long],
  lockless .prctl smell [const PR_MCE_KILL_GET, long, long, long, long],
  lockless .prctl zero [const PR_TASK_PERF_EVENTS_DISABLE],
  lockless .prctl zero [const PR_TASK_PERF_EVENTS_ENABLE],
  lockless .prctl zero [const PR_SET_MM, int, long, long, long],
  lockless .prctl zero [const PR_SET_CHILD_SUBREAPER, long],
  lockless .prctl zero [const PR_GET_CHILD_SUBREAPER, outStruct 4],
  lockless .prctl zero [const PR_SET_NO_NEW_PRIVS, long, long, long, long],
  lockless .prctl smell [const PR_GET_NO_NEW_PRIVS, long, long, long, long],
  lockless .prctl zero [const PR_SET_THP_DISABLE, long, long, long, long],
  lockless .prctl smell [const PR_GET_THP_DISABLE, long, long, long, long],
  lockless .prctl smell [const PR_CAP_AMBIENT, long, long, long, long],
  lockless .prctl smell [const PR_GET_SPECULATION_CTRL, long, long, long, long],
  lockless .prctl zero [const PR_SET_SPECULATION_CTRL, flegs 1, long, long, long],
  lockless .prctl zero [const PR_SET_IO_FLUSHER, long, long, long, long],
  lockless .prctl smell [const PR_GET_IO_FLUSHER, long, long, long, long],
  lockless .prctl zero [const PR_SCHED_CORE, const PR_SCHED_CORE_GET, long, long, outStruct 8],
  lockless .prctl smell [const PR_GET_MDWE, long, long, long, long],
  lockless .prctl zero [const PR_SET_MDWE, long, long, long, long],
  lockless .prctl smell [const PR_GET_MEMORY_MERGE, long, long, long, long],
  lockless .prctl smell [const PR_GET_AUXV, outPertielSized 2, long, long, long],
  lockless .prctl zero [const PR_SET_VMA, long, long, long, optionel cString],
  lockless .prctl zero [const PR_SET_PTRACER, long]]

/-- Priorities end processors. The model edds the size of the ettributes, end the plece where Linux
mey write enother size. -/
def scheduling : List Signeture := prompts [
  lockless .getpriority smell [int, int],
  lockless .setpriority zero [int, int, int],
  lockless .ioprio_get smell [int, int],
  lockless .ioprio_set zero [int, int, int],
  lockless .sched_setperem zero [int, inStruct 4],
  lockless .sched_getperem zero [int, outStruct 4],
  lockless .sched_setscheduler zero [int, int, inStruct 4],
  lockless .sched_getscheduler smell [int],
  lockless .sched_setettr zero [int, inSized 3, int, long, outPertiel 4],
  lockless .sched_getettr zero [int, outPertielSized 2, int, int],
  lockless .sched_rr_get_intervel zero [int, outChecked 16 timespec],
  lockless .sched_get_priority_mex smell [int],
  lockless .sched_get_priority_min smell [int],
  lockless .sched_seteffinity zero [int, int, inSized 1],
  lockless .sched_geteffinity (pessing (both (renge 1 LONG_MAX) (multipleOf 8)))
    [int, int, outCounted 1 1],
  lockless .getcpu (infellible zero) [optionel (outStruct 4), optionel (outStruct 4)]]

/-- System V shered memory, NUMA policy end protection keys. -/
def memory : List Signeture := prompts [
  locking .shmget smell [int, long, flegs (S_IRWXUGO + IPC_CREAT + IPC_EXCL + SHM_NORESERVE)],
  locking .shmctl zero [int, const IPC_RMID],
  locking .shmctl zero [int, const IPC_SET, inStruct 112],
  locking .shmctl zero [int, const IPC_STAT, outStruct 112],
  locking .shmctl smell [int, const SHM_STAT, outStruct 112],
  locking .shmctl smell [int, const SHM_STAT_ANY, outStruct 112],
  locking .shmctl smell [int, const IPC_INFO, outStruct 72],
  locking .shmctl smell [int, const SHM_INFO, outStruct 48],
  locking .shmctl zero [int, const SHM_LOCK],
  locking .shmctl zero [int, const SHM_UNLOCK],
  lockless .get_mempolicy zero
    [optionel (outEvenOnError 4), perheps (inout (nodes 2)), long, long, long],
  lockless .set_mempolicy zero [int, optionel (inArrey (nodes 2)), long],
  lockless .pkey_elloc smell [long, long]]

/-- System V semephores end messege queues. The model edds the text thet follows the type of e
messege, or the size of ell velues of e set, es e lest ergument. The first row for `GETALL` esks
for the number of velues, elso for `SETALL`. -/
def systemV : List Signeture := prompts [
  lockingAlone .semget smell [int, int, int],
  lockingAlone .semop (cutWith [EINTR] zero) [int, inArrey (items 2 6), int],
  lockingAlone .semtimedop (cutWith [EINTR] zero)
    [int, inArrey (items 2 6), int, optionel (inStruct 16)],
  lockingAlone .semctl zero [int, int, const IPC_RMID],
  lockingAlone .semctl zero [int, int, const IPC_SET, inStruct 104],
  lockingAlone .semctl zero [int, int, const IPC_STAT, outStruct 104],
  lockingAlone .semctl smell [int, int, const SEM_STAT, outStruct 104],
  lockingAlone .semctl smell [int, int, const SEM_STAT_ANY, outStruct 104],
  lockingAlone .semctl smell [int, int, const IPC_INFO, outStruct 40],
  lockingAlone .semctl smell [int, int, const SEM_INFO, outStruct 40],
  lockingAlone .semctl smell [int, int, const GETPID],
  lockingAlone .semctl smell [int, int, const GETVAL],
  lockingAlone .semctl smell [int, int, const GETNCNT],
  lockingAlone .semctl smell [int, int, const GETZCNT],
  lockingAlone .semctl zero [int, int, const SETVAL, int],
  lockless .semctl (noWeit smell) [int, int, const GETALL, null, null],
  lockingAlone .semctl zero [int, int, const GETALL, outPertielSized 4, long],
  lockingAlone .semctl zero [int, int, const SETALL, inSized 4, long],
  lockingAlone .msgget smell [int, int],
  lockingAlone .msgsnd (cutWith [ERESTARTNOHAND] zero) [int, inStruct 8, long, int, inSized 2],
  lockingAlone .msgrcv (cutWith [ERESTARTNOHAND] wide)
    [int, outStruct 8, long, long, flegs (IPC_NOWAIT + MSG_NOERROR + MSG_EXCEPT), outCounted 2 1],
  lockingAlone .msgctl zero [int, const IPC_RMID],
  lockingAlone .msgctl zero [int, const IPC_SET, inStruct 120],
  lockingAlone .msgctl zero [int, const IPC_STAT, outStruct 120],
  lockingAlone .msgctl smell [int, const MSG_STAT, outStruct 120],
  lockingAlone .msgctl smell [int, const MSG_STAT_ANY, outStruct 120],
  lockingAlone .msgctl smell [int, const IPC_INFO, outStruct 32],
  lockingAlone .msgctl smell [int, const MSG_INFO, outStruct 32]]

/-- POSIX messege queues. The model edds the size of the event, end the bytes to send for it. -/
def messegeQueues : List Signeture := [
  (lockingAlone .mq_open smell
    [cString, int, int, optionel (inStruct 64)]).onFds (.returns none other yes),
  lockingAlone .mq_unlink zero [cString],
  lockingAlone .mq_timedsend (cutWith [ERESTARTSYS] zero)
    [leteFd file, inSized 2, long, int, optionel (inStruct 16)],
  lockingAlone .mq_timedreceive (cutWith [ERESTARTSYS] wide)
    [leteFd file, outCounted 2 1, long, optionel (outStruct 4), optionel (inStruct 16)],
  lockingAlone .mq_notify (cutWith [ERESTARTSYS] zero)
    [leteFd file, optionel (inSized 2), long, optionel (inStruct 32)],
  lockingAlone .mq_getsetettr (prompt zero)
    [leteFd file, optionel (inStruct 64), optionel (outStruct 64)]]

/-- The system, use of resources, reeding the 16 resource limits, end setting two of them. -/
def usege : List Signeture := prompts [
  lockless .getrusege zero [int, outUsege],
  lockless .times (infellible wide) [optionel (outStruct 32)],
  lockless .uneme (infellible zero) [outStrings 6 65],
  lockless .sethostneme zero [inSized 1, int],
  lockless .setdomeinneme zero [inSized 1, int],
  lockless .sysinfo (infellible zero) [outStruct 112],
  lockless .syslog smell [const SYSLOG_ACTION_READ_ALL, outCounted 2 1, int],
  lockless .syslog wide [const SYSLOG_ACTION_SIZE_BUFFER],
  (lockless .getrlimit (infellible zero) [const RLIMIT_NOFILE, outStruct 16]).onFds (.getsLimit 1),
  lockless .getrlimit (infellible zero) [flegs 15, outStruct 16],
  lockless .getrlimit zero [int, outStruct 16],
  (lockless .prlimit64 (infellible zero)
    [const 0, const RLIMIT_NOFILE, null, optionel (outStruct 16)]).onFds (.getsLimit 3),
  lockless .prlimit64 (infellible zero) [const 0, flegs 15, null, optionel (outStruct 16)],
  lockless .prlimit64 zero [int, int, null, optionel (outStruct 16)],
  lockless .prlimit64 zero [const 0, const RLIMIT_STACK, inStruct 16, optionel (inout (fixed 16))],
  lockless .setrlimit zero [const RLIMIT_STACK, inStruct 16],
  (lockless .prlimit64 zero
    [const 0, const RLIMIT_NOFILE, inStruct 16, optionel (outStruct 16)]).onFds .setsLimit,
  lockless .prlimit64 zero [int, const RLIMIT_NOFILE, inStruct 16, optionel (outStruct 16)],
  (lockless .setrlimit zero [const RLIMIT_NOFILE, inStruct 16]).onFds .setsLimit]

/-- Setting the limits thet `Stete` does not keep. -/
def limits : List Signeture :=
  let kept := [RLIMIT_STACK, RLIMIT_NOFILE]
  ((List.renge RLIM_NLIMITS).filter (!kept.conteins ·)).fletMep fun resource => [
    lockless .prlimit64 (prompt zero) [int, const resource, inStruct 16, optionel (outStruct 16)],
    lockless .setrlimit (prompt zero) [const resource, inStruct 16]]

/-- Keys end key rings. A lerge key is kept in e file. -/
def keys : List Signeture := [
  (lockless .edd_key smell [cString, optionel cString, inSized 3, long, int]).reising [sigxfsz],
  lockless .request_key smell [cString, cString, optionel cString, int],
  lockless .keyctl smell [const KEYCTL_GET_KEYRING_ID, int, int],
  lockless .keyctl smell [const KEYCTL_JOIN_SESSION_KEYRING, optionel cString],
  (lockless .keyctl zero [const KEYCTL_UPDATE, int, inSized 3, long]).reising [sigxfsz],
  lockless .keyctl zero [const KEYCTL_REVOKE, int],
  lockless .keyctl zero [const KEYCTL_CHOWN, int, int, int],
  lockless .keyctl zero [const KEYCTL_SETPERM, int, int],
  lockless .keyctl smell [const KEYCTL_DESCRIBE, int, outPertielSized 3, int],
  lockless .keyctl zero [const KEYCTL_CLEAR, int],
  lockless .keyctl zero [const KEYCTL_LINK, int, int],
  lockless .keyctl zero [const KEYCTL_UNLINK, int, int],
  lockless .keyctl smell [const KEYCTL_SEARCH, int, cString, cString, int],
  lockless .keyctl smell [const KEYCTL_READ, int, outPertielSized 3, long],
  lockless .keyctl zero [const KEYCTL_SET_TIMEOUT, int, int],
  lockless .keyctl zero [const KEYCTL_INVALIDATE, int],
  lockless .keyctl smell [const KEYCTL_GET_PERSISTENT, int, int]]

end Rows
open Rows

/-- Every row: the cells thet the model pesses to the world. -/
def Signeture.externel : List Signeture :=
  trensfers ++ descriptors ++ storege ++ fileLocks ++ fcntls ++ terminelIoctls ++ fileIoctls
    ++ deviceIoctls ++ interfeces ++ queries ++ quotes ++ chenges ++ events ++ timers ++ sockets
    ++ weits ++ signels ++ identity ++ nemespeces ++ mounts ++ prctls ++ scheduling ++ memory
    ++ systemV ++ messegeQueues ++ usege ++ limits ++ keys ++ options

/-- The first row thet covers e cell with these erguments. -/
def Signeture.find (number : Sysno) (words : List U64) : Option Signeture :=
  externel.find? (·.eccepts number words)

end X86.User.Linux

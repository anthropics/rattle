-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! The system calls of Linux on x86-64 that the model or the runner knows. -/

@[expose] public section
namespace X86.User

inductive Sysno
  | read | write | open_ | close | stat | fstat | lstat | poll | lseek | mmap | mprotect | munmap
  | brk | rt_sigaction | rt_sigprocmask | rt_sigreturn | ioctl | pread64 | pwrite64 | readv | writev
  | access | pipe | select | sched_yield | mremap | msync | mincore | madvise | shmget | shmat
  | shmctl | dup | dup2 | pause | nanosleep | getitimer | alarm | setitimer | getpid | sendfile
  | socket | connect | accept | sendto | recvfrom | sendmsg | recvmsg | shutdown | bind | listen
  | getsockname | getpeername | socketpair | setsockopt | getsockopt | clone | fork | vfork | execve
  | exit | wait4 | kill | uname | semget | semop | semctl | shmdt | msgget | msgsnd | msgrcv
  | msgctl | fcntl | flock | fsync | fdatasync | truncate | ftruncate | getdents | getcwd | chdir
  | fchdir | rename | mkdir | rmdir | creat | link | unlink | symlink | readlink | chmod | fchmod
  | chown | fchown | lchown | umask | gettimeofday | getrlimit | getrusage | sysinfo | times
  | getuid | syslog | getgid | setuid | setgid | geteuid | getegid | setpgid | getppid | getpgrp
  | setsid | setreuid | setregid | getgroups | setgroups | setresuid | getresuid | setresgid
  | getresgid | getpgid | setfsuid | setfsgid | getsid | capget | capset | rt_sigpending
  | rt_sigtimedwait | rt_sigqueueinfo | rt_sigsuspend | sigaltstack | utime | mknod | personality
  | statfs | fstatfs | getpriority | setpriority | sched_setparam | sched_getparam
  | sched_setscheduler | sched_getscheduler | sched_get_priority_max | sched_get_priority_min
  | sched_rr_get_interval | mlock | munlock | mlockall | munlockall | vhangup | pivot_root | prctl
  | arch_prctl | adjtimex | setrlimit | chroot | sync | settimeofday | mount | umount2 | sethostname
  | setdomainname | quotactl | gettid | readahead | setxattr | lsetxattr | fsetxattr | getxattr
  | lgetxattr | fgetxattr | listxattr | llistxattr | flistxattr | removexattr | lremovexattr
  | fremovexattr | tkill | time | futex | sched_setaffinity | sched_getaffinity | epoll_create
  | getdents64 | set_tid_address | restart_syscall | semtimedop | fadvise64 | timer_create
  | timer_settime | timer_gettime | timer_getoverrun | timer_delete | clock_settime | clock_gettime
  | clock_getres | clock_nanosleep | exit_group | epoll_wait | epoll_ctl | tgkill | utimes | mbind
  | set_mempolicy | get_mempolicy | mq_open | mq_unlink | mq_timedsend | mq_timedreceive | mq_notify
  | mq_getsetattr | waitid | add_key | request_key | keyctl | ioprio_set | ioprio_get | inotify_init
  | inotify_add_watch | inotify_rm_watch | openat | mkdirat | mknodat | fchownat | futimesat
  | newfstatat | unlinkat | renameat | linkat | symlinkat | readlinkat | fchmodat | faccessat
  | pselect6 | ppoll | unshare | set_robust_list | get_robust_list | splice | tee | sync_file_range
  | utimensat | epoll_pwait | signalfd | timerfd_create | eventfd | fallocate | timerfd_settime
  | timerfd_gettime | accept4 | signalfd4 | eventfd2 | epoll_create1 | dup3 | pipe2 | inotify_init1
  | preadv | pwritev | rt_tgsigqueueinfo | recvmmsg | prlimit64 | name_to_handle_at | clock_adjtime
  | syncfs | sendmmsg | setns | getcpu | process_vm_readv | process_vm_writev | kcmp | sched_setattr
  | sched_getattr | renameat2 | seccomp | getrandom | memfd_create | execveat | membarrier | mlock2
  | copy_file_range | preadv2 | pwritev2 | pkey_alloc | statx | rseq | pidfd_send_signal | open_tree
  | move_mount | fsopen | fsconfig | fsmount | fspick | pidfd_open | clone3 | close_range | openat2
  | pidfd_getfd | faccessat2 | epoll_pwait2 | mount_setattr | quotactl_fd | landlock_create_ruleset
  | landlock_add_rule | landlock_restrict_self | futex_waitv | set_mempolicy_home_node
  | cachestat | fchmodat2
  | statmount | listmount | lsm_get_self_attr | lsm_list_modules | mseal | setxattrat | getxattrat
  | listxattrat | removexattrat | open_tree_attr | file_getattr | file_setattr
  deriving DecidableEq

def Sysno.numbers : List (Nat × Sysno) := [
  (0, .read), (1, .write), (2, .open_), (3, .close), (4, .stat), (5, .fstat), (6, .lstat),
  (7, .poll), (8, .lseek), (9, .mmap), (10, .mprotect), (11, .munmap), (12, .brk),
  (13, .rt_sigaction), (14, .rt_sigprocmask), (15, .rt_sigreturn), (16, .ioctl), (17, .pread64),
  (18, .pwrite64), (19, .readv), (20, .writev), (21, .access), (22, .pipe), (23, .select),
  (24, .sched_yield), (25, .mremap), (26, .msync), (27, .mincore), (28, .madvise), (29, .shmget),
  (30, .shmat), (31, .shmctl), (32, .dup), (33, .dup2), (34, .pause), (35, .nanosleep),
  (36, .getitimer), (37, .alarm), (38, .setitimer), (39, .getpid), (40, .sendfile), (41, .socket),
  (42, .connect), (43, .accept), (44, .sendto), (45, .recvfrom), (46, .sendmsg), (47, .recvmsg),
  (48, .shutdown), (49, .bind), (50, .listen), (51, .getsockname), (52, .getpeername),
  (53, .socketpair), (54, .setsockopt), (55, .getsockopt), (56, .clone), (57, .fork), (58, .vfork),
  (59, .execve), (60, .exit), (61, .wait4), (62, .kill), (63, .uname), (64, .semget), (65, .semop),
  (66, .semctl), (67, .shmdt), (68, .msgget), (69, .msgsnd), (70, .msgrcv), (71, .msgctl),
  (72, .fcntl), (73, .flock), (74, .fsync), (75, .fdatasync), (76, .truncate), (77, .ftruncate),
  (78, .getdents), (79, .getcwd), (80, .chdir), (81, .fchdir), (82, .rename), (83, .mkdir),
  (84, .rmdir), (85, .creat), (86, .link), (87, .unlink), (88, .symlink), (89, .readlink),
  (90, .chmod), (91, .fchmod), (92, .chown), (93, .fchown), (94, .lchown), (95, .umask),

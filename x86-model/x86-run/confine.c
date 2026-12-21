
































































                                    SO_DETACH_REUSEPORT_BPF, 0};
                             .sa_flags = flags & (SA_NOCLDSTOP | SA_NOCLDWAIT)};
                   KDSETMODE, KDSKBMODE,  VT_ACTIVATE, VT_DISALLOCATE};
                   TIOCEXCL,  TIOCNXCL,   TIOCMBIS,    TIOCMBIC,      TIOCMSET, TIOCPKT,
            LANDLOCK_ACCESS_FS_READ_FILE | (i < 2 && version >= DEVICES ? IOCTL_DEV : 0));
       "the box may not hold /dev/pts or lie in /proc or /sys");
      ((int *)a[0])[count++] = decimal(entry->d_name);
      allow(rules, path, LANDLOCK_ACCESS_FS_READ_FILE);
      allow(rules, sources[i],
      return -EAFNOSUPPORT;
      return -EPERM;
      return -EPERM;
      return -EPERM;
      return among(*(unsigned *)a[2], link_queries) ? ask_network(a, 2) : -EPERM;
      return perform(number, (long[6]){a[0], a[1], a[2], (long)(long[]){a[5], a[3]}, 16});
    // A later host may have more commands, and has none for -1.
    // FS_IOC_FIEMAP could write past the copy of its buffer.
    // Other guests could no longer tell that this is one.
    // PROCMAP_QUERY would show the mappings of the runner.
    // Rebuild the filter's header from the count in a[5] and the address in a[3].
    // The copy of a buffer has a limited size.
    // The policy follows the size. The copy has a[3] bytes, only 4 if Linux refuses the size.
    // These act on an interface, or on all sockets that share a port.
    allow(rules, path, LANDLOCK_ACCESS_FS_WRITE_FILE | TRUNCATE);
    char name[PATH_MAX], path[PATH_MAX];
    else kill(process, number);
    ETHTOOL_GCHANNELS, ETHTOOL_GET_TS_INFO, ETHTOOL_GLINKSETTINGS, 0};
    ETHTOOL_GGSO,      ETHTOOL_GFLAGS,      ETHTOOL_GGRO,          ETHTOOL_GRXRINGS,
    ETHTOOL_GSET,      ETHTOOL_GDRVINFO,    ETHTOOL_GWOL,          ETHTOOL_GLINK,
    ETHTOOL_GTSO,      ETHTOOL_GRINGPARAM,  ETHTOOL_GPERMADDR,     ETHTOOL_GUFO,
    found = found == 0 && set[size / 64];
    free(set);
    if ((a[1] == SIOCGARP || a[1] == WIRELESS_NAME) && !online) return -EACCES;
    if ((int)a[1] == SIGSTOP || a[2]) return -EPERM;
    if ((target != -1 && getpgid(process) != group) || !guest(process)) continue;
    if (a[0] != AF_UNIX && a[0] != AF_INET && a[0] != AF_INET6 && a[0] != AF_NETLINK)
    if (a[0] == AF_NETLINK && a[2] != NETLINK_ROUTE) return -EPROTONOSUPPORT;
    if (a[0] == PR_SET_DUMPABLE && a[1] == 0 && version < SCOPES) return 0;
    if (a[0] == PR_SET_MM || a[0] == PR_SCHED_CORE || (a[0] == PR_SET_PDEATHSIG && a[1] == SIGSTOP))
    if (a[0] == SECCOMP_SET_MODE_STRICT) return a[1] || a[2] || prctl(PR_GET_SECCOMP) ? -EINVAL : 0;
    if (a[0] == SET_MDWE) return -EINVAL;
    if (a[1] != (unsigned)a[1]) return -EINVAL;
    if (a[1] != 0) return change(SYS_utimensat, a[0], a[1], a[3], a[2], 0);
    if (a[1] == _IOWR('f', 11, char[32])) return -EOPNOTSUPP;
    if (a[1] == _IOWR('f', 17, char[104])) return -ENOTTY;
    if (a[1] == barred[i]) return is_terminal(a[0]);
    if (a[1] == F_SETOWN && stranger(a[2])) return -EPERM;
    if (a[1] == F_SETSIG || a[1] == F_SETOWN_EX || a[1] == F_SETLEASE || a[1] == F_NOTIFY)
    if (a[1] == FS_IOC_SETFLAGS || a[1] == FS_IOC_FSSETXATTR || a[1] == TIOCSLCKTRMIOS)
    if (a[1] == SIOCETHTOOL)
    if (a[1] == SIOCGIFCONF) *(int *)a[3] = MIN(*(int *)a[3], 1 << 20);
    if (a[1] == SIOCGIFCONF) return ask_network(a, 1);
    if (a[1] == SIOCGSKNS || among(a[1], network_changes)) return -EPERM;
    if (a[1] == SOL_PACKET || (a[1] == SOL_SOCKET && among(a[2], port_filters))) return -EPERM;
    if (a[1] == SOL_SOCKET && a[2] == SO_ATTACH_FILTER)
    if (a[1] > F_SET_RW_HINT) return perform(number, (long[6]){a[0], -1});
    if (access(sources[i], F_OK) == 0)
    if (entry->d_name[0] != '.' && fcntl(decimal(entry->d_name), F_GETFD) == 0)
    if (found) return size;
    if (next < kept[i]) syscall(SYS_close_range, next, kept[i] - 1, 0);
    if (number == SYS_sched_setattr && a[3] > 4 && real_time(((int *)a[1])[1])) return -EPERM;
    if (number == SYS_sched_setscheduler && real_time(a[1])) return -EPERM;
    if (process == 0 || process == getpid()) continue;
    if (process == getppid()) parent = process;  // last, since its end may end the caller
    if (realpath(name, path) != NULL && !within("/dev", path) && !within(path, "/dev"))
    if (set == NULL) return -ENOMEM;
    if (tcgetpgrp(i) >= 0) syscall(SYS_ioctl, i, TCGETS, &terminal);
    if (wanted->c_cc[keys[i]] != 0 && wanted->c_cc[keys[i]] != old->c_cc[keys[i]]) return 0;
    int process = decimal(entry->d_name);
    long *set = calloc(size / 64 + 1, 8);
    long found = perform(SYS_select, (long[6]){size + 1, 0, 0, (long)set, (long)(long[2]){0}});
    result = 0;
    return (int)a[1] == SIGSTOP ? -EPERM : stranger(a[0]) ?: perform(number, a);
    return a[0] == SECCOMP_SET_MODE_FILTER && a[2] ? 0 : perform(number, a);
    return a[0] == SET_VMA || a[0] == PR_SET_PTRACER ? 0 : perform(number, a);
    return a[3] != 0 ? -EINVAL : change_open(SYS_utimensat, a[0], a[2], 0);
    return disturbs_terminal(a) ? -EPERM : perform(number, a);
    return isatty(a[0]) && (foreign(tcgetpgrp(a[0])) || foreign(*(int *)a[2]));
    return online && (a[1] & 15) != SOCK_PACKET ? perform(number, a) : -EAFNOSUPPORT;
    return online || a[1] == SOL_SOCKET ? perform(number, a) : -EACCES;
    return perform(number, (long[6]){(int)a[0] < 0 && a[0] & 4 ? a[0] | ~7 : a[0], a[1]});
    return perform(number, (long[6]){(int)a[0] < 0 ? a[0] : 0, a[1], a[2], a[3]});
    return perform(number, (long[6]){a[0], a[1], a[2], a[3] ? (long)a : 0, a[4]});
    return perform(SYS_prlimit64, (long[6]){who, resource, (long)new, (long)old});
    return perform(SYS_readlinkat, (long[6]){directory, (long)path, (long)text, size});
    return signals_group(a) || a[1] == F_SET_RW_HINT ? -EPERM : perform(number, a);
    return version >= SCOPES ? perform(number, a) : apart(signal_by_descriptor, a);
    set[size / 64] = 1;
    SIOCSIFFLAGS,   SIOCSIFADDR,   SIOCSIFDSTADDR, SIOCSIFBRDADDR, SIOCSIFNAME, SIOCSIFHWADDR,
    SIOCSIFNETMASK, SIOCSIFTXQLEN, SIOCSIFMTU,     SIOCSARP,       SIOCDARP,    0};
    snprintf(name, sizeof name, "/%s", entry->d_name);
    snprintf(s->link, sizeof s->link, "/proc/self/task/%ld/fd/%d", syscall(SYS_gettid), file);
  // An odd sixth argument asks how many descriptors Linux looks at. The model keeps the masks.
  // Landlock covers at most bind and connect on TCP, and abstract names.
  // Linux hangs up a process group that is orphaned while a member is stopped.
  // Sleeping here would look like a blocked call.
  // The host does not have the guest's addresses, so it is asked about one of its own.
  // The host does not know the numbers of the guest's threads.
  // The model runs filters.
  _Atomic int step;
  _exit(FAILED);
  allow(rules, "/", LANDLOCK_ACCESS_FS_READ_DIR);
  allow(rules, "/dev/full", sink);
  allow(rules, "/dev/null", sink);
  allow(rules, "/dev/zero", sink);
  allow_output(rules, 1, "/dev/stdout");
  allow_output(rules, 2, "/dev/stderr");
  allow_reading(rules);
  case BECOME: return become((int *)a[0], a[1]);
  case CHOOSE: return choose((char *)a[0]);
  case FCHMODAT2: return change(SYS_fchmodat, a[0], a[1], a[3], a[2], 0);
  case FETCH: return apart(fetch, a);
  case FILE_SETATTR:
  case GETXATTRAT: return perform(number, (long[6]){a[0], a[1], a[2], a[3], (long)(a + 4), 16});
  case LIST: return apart(list, a);
  case LISTMOUNT:
  case OPEN_TREE_ATTR:
  case REAP: return reap(a[0], a[1]);
  case REMOVEXATTRAT:
  case SETXATTRAT:
  case SHOW: return show((char *)a[0], a[1], a[2]);
  case STATMOUNT:
  case SYS_accept4:
  case SYS_accept:
  case SYS_add_key:
  case SYS_bind:
  case SYS_chmod: return change(SYS_fchmodat, AT_FDCWD, a[0], 0, a[1], 0);
  case SYS_chown: return change(SYS_fchownat, AT_FDCWD, a[0], 0, a[1], a[2]);
  case SYS_clock_getres:
  case SYS_clock_gettime:
  case SYS_close_range: return perform(number, (long[6]){a[0], a[1], a[2] & ~CLOSE_RANGE_UNSHARE});
  case SYS_connect: return online ? perform(number, a) : -EACCES;
  case SYS_creat:
  case SYS_fchmod: return change_open(SYS_fchmodat, a[0], a[1], 0);
  case SYS_fchmodat: return change(SYS_fchmodat, a[0], a[1], 0, a[2], 0);
  case SYS_fchown: return change_open(SYS_fchownat, a[0], a[1], a[2]);
  case SYS_fchownat: return change(SYS_fchownat, a[0], a[1], a[4], a[2], a[3]);
  case SYS_fcntl:
  case SYS_fremovexattr:
  case SYS_fsetxattr:
  case SYS_futimesat: return -ENOSYS;
  case SYS_get_mempolicy:
  case SYS_getcpu: return first_processor((int *)a[0], (int *)a[1]);
  case SYS_getpriority:
  case SYS_getrlimit: return limits(0, a[0], NULL, (void *)a[1]) ?: a[1] ? 0 : -EFAULT;
  case SYS_inotify_add_watch: return watch(a);
  case SYS_ioctl:
  case SYS_ioprio_get:
  case SYS_ioprio_set: return prioritize(number, a, IOPRIO_WHO_PROCESS);
  case SYS_keyctl:
  case SYS_kill: return (int)a[1] == SIGSTOP ? -EPERM : signal_guests(a[0], a[1]);
  case SYS_landlock_create_ruleset: return -ENOTSUP;
  case SYS_lchown: return change(SYS_fchownat, AT_FDCWD, a[0], AT_SYMLINK_NOFOLLOW, a[1], a[2]);
  case SYS_listen:
  case SYS_lremovexattr:
  case SYS_lsetxattr:
  case SYS_mknod: return a[1];
  case SYS_mknodat: return a[2];
  case SYS_mount:
  case SYS_mount_setattr:
  case SYS_move_mount ... SYS_fspick:
  case SYS_mq_open ... SYS_mq_getsetattr:
  case SYS_msgctl:
  case SYS_msgget:
  case SYS_msgrcv:
  case SYS_msgsnd:
  case SYS_msync: return 0;
  case SYS_open: return a[1] & CREATES ? a[2] : 0;
  case SYS_open_tree: return a[2] & CLONE_TREE ? -EPERM : perform(number, a);
  case SYS_openat2: return a[2] != 0 && a[3] >= 16 ? ((const long *)a[2])[1] : 0;
  case SYS_openat: return a[2] & CREATES ? a[3] : 0;
  case SYS_personality: return impersonate(a[0]);
  case SYS_pidfd_getfd:
  case SYS_pidfd_send_signal:
  case SYS_pivot_root:
  case SYS_ppoll: return perform(number, (long[6]){a[0], a[1], a[2]});
  case SYS_prctl:
  case SYS_prlimit64: return limits(a[0], a[1], (void *)a[2], (void *)a[3]);
  case SYS_process_vm_readv:
  case SYS_process_vm_writev:
  case SYS_pselect6: return perform(number, (long[6]){a[0], a[1], a[2], a[3], a[4]});
  case SYS_readlink: return read_link(AT_FDCWD, (char *)a[0], (char *)a[1], a[2]);
  case SYS_readlinkat: return read_link(a[0], (char *)a[1], (char *)a[2], a[3]);
  case SYS_removexattr:
  case SYS_request_key:
  case SYS_rt_sigqueueinfo:
  case SYS_rt_tgsigqueueinfo: return aim(a[0], a[1], a[2], (void *)a[3]);
  case SYS_sched_getaffinity: return affinity(a);
  case SYS_sched_getattr:
  case SYS_sched_getparam:
  case SYS_sched_getscheduler:
  case SYS_sched_rr_get_interval:
  case SYS_sched_setaffinity: return a[2] || !(unsigned)a[1] ? 0 : -EFAULT;
  case SYS_sched_setattr:
  case SYS_sched_setparam:
  case SYS_sched_setscheduler:
  case SYS_seccomp:
  case SYS_select: return a[5] & 1 ? within_table(a[0]) : perform(number, a);
  case SYS_semctl:
  case SYS_semget:
  case SYS_semop:
  case SYS_semtimedop:
  case SYS_sendmsg: return online || stays((struct msghdr *)a[1]) ? perform(number, a) : -EACCES;
  case SYS_sendto: return online || a[4] == 0 ? perform(number, a) : -EACCES;
  case SYS_setdomainname: return -EPERM;
  case SYS_sethostname:
  case SYS_setns:
  case SYS_setpgid: return set_group(a);
  case SYS_setpriority: return prioritize(number, a, PRIO_PROCESS);
  case SYS_setrlimit: return a[1] ? limits(0, a[0], (void *)a[1], NULL) : -EFAULT;
  case SYS_setsockopt:
  case SYS_setxattr:
  case SYS_shmctl:
  case SYS_shmget:
  case SYS_signalfd4: return -EMFILE;
  case SYS_signalfd:
  case SYS_socket:
  case SYS_socketpair: return a[0] == AF_UNIX ? perform(number, a) : -EOPNOTSUPP;
  case SYS_sync:
  case SYS_syslog:
  case SYS_tgkill: return aim(a[0], a[1], a[2], NULL);
  case SYS_tkill: return aim(a[0], a[0], a[1], NULL);
  case SYS_umount2:
  case SYS_unshare:
  case SYS_utime:
  case SYS_utimensat:
  case SYS_utimes:
  char *line = strstr(text, "\nPid:\t");
  char *set = memset((char *)a[2], 0, size);
  char full[PATH_MAX];
  char link[64];
  char link[64];
  char name[PATH_MAX] = "";
  char own[64];
  char path[64], text[256] = "";
  close(rule.parent_fd);
  close(rules);
  closedir(all);
  closedir(descriptors);
  closedir(root);
  const char *path = (const char *)c->path;
  const char *path = names_program((char *)a[0]) ? program : (char *)a[0];
  const char *sources[] = {"/dev/random", "/dev/urandom", "/dev/shm"};
  const char *text;
  const long *args;
  const struct change *c = (const void *)argument;
  default: return 0;
  default: return perform(number, a);
  DIR *all = opendir("/proc");
  DIR *descriptors = opendir("/proc/self/fd");
  DIR *root = opendir("/");
  enum { CREATES = O_CREAT | (O_TMPFILE & ~O_DIRECTORY) };
  enum { FCHMODAT2 = 452, STATMOUNT = 457, LISTMOUNT, WIRELESS_NAME = 0x8B01 };
  enum { GROUP = 4 };
  enum { SET_MDWE = 65, SET_VMA = 0x53564D41, CLONE_TREE = 1 };
  enum { SETXATTRAT = 463, GETXATTRAT, REMOVEXATTRAT = 466, OPEN_TREE_ATTR, FILE_SETATTR = 469 };
  errno = ENOTSUP;
  errno = EPERM;
  first_group = getpgrp();
  for (int i = 0; i < 3; i++)
  for (int i = 0; i < 3; i++)
  for (int i = 0; i < 3; i++)
  for (int i = 0; i < 6; i++) setting |= a[1] == sets[i] && a[2] != 0;
  for (int i = 0; i < processors; i++) setbit(set, i);
  for (long i = 0; i < count; next = kept[i++] + 1)
  for (long size = 64; size < count; size *= 2) {
  for (s->step = 1; s->step == 1;) sched_yield();
  for (s.step = 2; pthread_tryjoin_np(thread, NULL) != 0;) sched_yield();
  for (size_t i = 0; i < sizeof barred / sizeof *barred; i++)
  for (struct dirent *entry; (entry = readdir(all)) != NULL;) {
  for (struct dirent *entry; (entry = readdir(root)) != NULL;) {
  for (struct dirent *entry; count < a[1] && (entry = readdir(descriptors)) != NULL;)
  fprintf(stderr, "x86-run: host: %s: %s\n", what, strerror(errno));
  getrlimit(RLIMIT_DATA, &noted[0]), getrlimit(RLIMIT_AS, &noted[1]);
  getrlimit(RLIMIT_STACK, &limit);
  header[word] = a[2];
  header[word] = old;
  if (!a[1]) return -EFAULT;
  if (!names_program(path) || text == NULL || size <= 0)
  if (!own && !child(who)) return -EPERM;
  if (!own || !memory)
  if (!realpath((char *)a[1], full)) return -errno;
  if (!S_ISREG(target.st_mode)) return -EACCES;
  if (!setting && a[1] != TCFLSH) return 0;
  if ((a[1] == TCXONC && a[2] != TCOON) || (a[1] == TCSBRK && a[2] == 0)) return isatty(a[0]);
  if ((fcntl(descriptor, F_GETFL) & O_ACCMODE) == O_RDONLY) return;
  if ((unsigned)a[1] < size) return -EINVAL;
  if (a[0] == 0 && a[1] == 0 && getppid() == getpgrp() && getpgrp() == first_group) return 0;
  if (a[0] == thread) return perform(number, (long[6]){thread, (int)a[1] < 0 ? a[1] : 0, a[2]});
  if (a[1] == F_SETOWN) return (int)a[2] < 0;
  if (a[1] == TIOCSPGRP && a[2] != 0)
  if (access(path, X_OK) != 0 || stat(path, &target) != 0) return -errno;
  if (all == NULL) return -EPERM;
  if (box[0] != 0) allow(rules, box, ALL_FILES & ~devices);
  if (c->number != SYS_fchmodat || !(c->first & SET_ID)) return 0;
  if (checked || result == -ESRCH) return result;
  if (descriptors == NULL) return -errno;
  if (fcntl(descriptor, F_GETFL) & O_PATH) return -EBADF;  // or closed
  if (file >= 0 && pwrite(file, s->text, s->size, 0) >= 0)
  if (flags & ~(AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW)) return -EINVAL;
  if (folder[0] != 0) choose_box(folder);
  if (fstat(descriptor, &target) == 0 && S_ISREG(target.st_mode) && target.st_nlink != 0)
  if (given) memcpy(&info, given, 48);
  if (itself && (int)c->directory != AT_FDCWD) return perform(SYS_dup, (long[6]){c->directory});
  if (names_program(path)) path = program;
  if (new && (memory ? !own : resource == RLIMIT_NOFILE && new->rlim_cur < 2)) return -EPERM;
  if (new && new->rlim_cur > new->rlim_max) return -EINVAL;
  if (new && new->rlim_max > now->rlim_max) return -EPERM;
  if (new) *now = *new;
  if (new_mode(number, a) & SET_ID) return -EPERM;
  if (node != NULL) *node = 0;
  if (ok) return;
  if (old) *old = *now;
  if (parent && parent == getppid()) kill(parent, number);
  if (process <= 0 || thread <= 0) return -EINVAL;
  if (processor != NULL) *processor = 0;
  if (pthread_create(&thread, NULL, hold, &s) != 0) return -ENOMEM;
  if (pthread_create(&thread, NULL, run_job, &job) != 0) return job.result;
  if (readlink(link, name, sizeof name - 1) < 0) return 0;
  if (realpath(path, chosen) == NULL) snprintf(chosen, sizeof chosen, "%s", path);
  if (size < 0) return size;
  if (strncmp(path, folder, length) != 0) return 0;
  if (syscall(SYS_close_range, ~0u, ~0u, CLOSE_RANGE_UNSHARE) != 0) return NULL;
  if (syscall(SYS_ioctl, a[0], TIOCGPGRP, &front) != 0) return isatty(a[0]);
  if (syscall(SYS_pidfd_send_signal, a[0], 0, NULL, a[3]) != 0) return -errno;
  if (target < 0) return target;
  if (version < DEVICES) handled.files &= ~IOCTL_DEV;
  if (version < SCOPES) handled.scopes = 0;
  if (wanted != ~0u) persona = wanted;
  if (within(full, "/dev") && !within(full, "/dev/shm")) return -EACCES;
  info.si_errno = thread;
  int checked = version >= SCOPES || number > 64 || (target > 0 && guest(target));
  int file = open(path, O_CLOEXEC);
  int file = own ? syscall(SYS_memfd_create, "", 0) : -1;
  int itself = c->flags & AT_EMPTY_PATH && path != NULL && path[0] == 0;
  int keys[] = {VINTR, VQUIT, VSUSP};
  int own = syscall(SYS_close_range, 0, ~0u, CLOSE_RANGE_UNSHARE) == 0;
  int own = who == 0 || who == getpid(), memory = resource == RLIMIT_AS || resource == RLIMIT_DATA;
  int process = line ? decimal(line + 6) : 0;
  int rules = syscall(SYS_landlock_create_ruleset, &handled, sizeof handled, 0);
  int setting = 0, front = 0;
  int target = a[0], number = a[1], group = target ? -target : getpgrp(), parent = 0;
  int value = 0;
  job->result = job->work(job->args);
  limit.rlim_cur = MIN((rlim_t)stack, limit.rlim_max);
  long (*work)(const long *);
  long *header = (long *)a[3], old = header[word];
  long args[6] = {AT_FDCWD, (long)link, c->first, c->second};
  long barred[] = {TIOCSCTTY, TIOCSWINSZ, FIOASYNC,    TCSBRKP,       TIOCSBRK, TIOCCBRK,
  long count = 0;
  long file = perform(SYS_open, (long[6]){(long)path, O_NONBLOCK});
  long file = perform(SYS_open, (long[6]){(long)s.link, flags & (O_ACCMODE | O_PATH | O_CLOEXEC)});
  long how = c->flags & AT_SYMLINK_NOFOLLOW ? O_PATH | O_NOFOLLOW : O_PATH;
  long list[2];
  long next = 0;
  long number, directory, path, flags, first, second;
  long old = persona;
  long result = online ? perform(SYS_ioctl, (long[6]){a[0], a[1], a[3]}) : -EACCES;
  long result = perform(SYS_kill, (long[6]){target, checked ? number : 0});
  long result = syscall(number, a[0], a[1], a[2], a[3], a[4], a[5]);
  long result = target == -1 ? 0 : -EPERM;
  long result;
  long sets[] = {TCSETS, TCSETSW, TCSETSF, TCSETS2, TCSETSW2, TCSETSF2};
  long size = perform(SYS_sched_getaffinity, (long[6]){(int)a[0] < 0 ? a[0] : 0, a[1], a[2]});
  long size;
  long target = open_target(c);
  memcpy(text, program, length);
  must(!within(box, "/proc") && !within(box, "/sys") && !within("/dev/pts", box),
  must(prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0, "prctl");
  must(realpath(file, program) != NULL, file);
  must(realpath(folder, box) != NULL, folder);
  must(root != NULL, "/");
  must(rules >= 0, "landlock");
  must(setrlimit(RLIMIT_STACK, &limit) == 0, "stack limit");
  must(syscall(SYS_capset, &self, none) == 0, "capset");
  must(syscall(SYS_landlock_add_rule, rules, LANDLOCK_RULE_PATH_BENEATH, &rule, 0) == 0, path);
  must(syscall(SYS_landlock_restrict_self, rules, 0) == 0, "landlock");
  must(version >= PORTS, "Linux 6.7 or later is needed, with Landlock turned on");
  online = net;
  persona = syscall(SYS_personality, ~0u);
  policy &= ~SCHED_RESET_ON_FORK;
  prctl(PR_SET_DUMPABLE, 1);
  processors = cpus;
  pthread_t thread;
  pthread_t thread;
  reap((long)old.sa_handler, 0);
  return !(wanted->c_iflag & ~old->c_iflag & ISTRIP || wanted->c_lflag & ~old->c_lflag & TOSTOP);
  return (int)a[1] > 0 && foreign(a[1]) ? -EPERM : perform(SYS_setpgid, a);
  return *list != 0;
  return 0;
  return 0;
  return 0;
  return a[1] == F_SETFL && a[2] & O_ASYNC && is_terminal(a[0]);
  return answer(SYS_rt_sigqueueinfo, (long[6]){process, number, (long)&info});
  return apart(change_in_box, (const void *)&c);
  return change(number, descriptor, (long)"", AT_EMPTY_PATH, first, second);
  return count < 0 ? -EINVAL : count;
  return count < a[1] ? count : -EMFILE;
  return file < 0 ? file : perform(SYS_pread64, (long[6]){file, a[1], a[2], a[3]});
  return file;
  return front != getpgrp() || (setting && !alike((const struct termios *)a[2], &terminal));
  return group != first_group && (group <= 1 || signal_guests(-group, 0) == -EPERM);
  return in_box(link) && !sets_id(c, link) ? perform(c->number, args) : -EPERM;
  return job.result;
  return length == 1 || path[length] == '/' || path[length] == 0;
  return length;
  return m->msg_name == NULL && c == NULL;
  return NULL;
  return NULL;
  return number == SYS_getpriority || number == SYS_ioprio_get ? perform(number, a) : -EPERM;
  return old;
  return path != NULL && (strcmp(path, "/proc/self/exe") == 0 || strcmp(path, own) == 0);
  return perform(SYS_close_range, (long[6]){next, ~0u});
  return perform(SYS_inotify_add_watch, a);
  return perform(SYS_openat, (long[6]){c->directory, (long)(itself ? "." : path), how});
  return policy == SCHED_FIFO || policy == SCHED_RR;
  return process > 1 ? signal_guests(a[3] & GROUP ? -process : process, a[1]) : -EPERM;
  return result == -1 ? -errno : result;
  return result;
  return sigaction(SIGCHLD, &action, NULL);
  return size;
  return stat(link, &target) != 0 || !S_ISDIR(target.st_mode);
  return strncmp(name, "/memfd:", 7) == 0 || (box[0] != 0 && within(name, box));
  return syscall(SYS_get_robust_list, process, list, list + 1) == 0 || child(process);
  return target != -1 && group == getpgrp() ? kill(getpid(), number) : result;
  return target > 0 ? -EPERM : apart(signal_each, (long[]){target, number});
  return value;
  return version < SCOPES && process > 0 ? signal_guests(process, 0) : 0;
  return waitid(P_PID, process, &(siginfo_t){0}, WEXITED | WNOHANG | WNOWAIT) == 0;
  sigaction(SIGCHLD, NULL, &old);
  siginfo_t info = {.si_code = AIMED, .si_pid = getpid(), .si_uid = getuid()};
  sink &= handled.files;
  size = MAX(size, (processors + 63) / 64 * 8);
  size_t length = strlen(folder);
  size_t length = strnlen(program, size);
  snprintf(link, sizeof link, "/proc/thread-self/fd/%ld", target);
  snprintf(own, sizeof own, "/proc/%d/exe", getpid());
  snprintf(path, sizeof path, "/proc/thread-self/fdinfo/%d", (int)a[0]);
  strcpy(program, chosen);
  struct __user_cap_data_struct none[2] = {0};
  struct __user_cap_header_struct self = {_LINUX_CAPABILITY_VERSION_3, 0};
  struct change c = {number, directory, path, flags, first, second};
  struct cmsghdr *c = m->msg_control ? CMSG_FIRSTHDR(m) : NULL;
  struct job *job = argument;
  struct job job = {work, args, -ENOMEM};
  struct landlock_path_beneath_attr rule = {access, open(path, O_PATH)};
  struct rlimit *now = &noted[resource == RLIMIT_AS];
  struct rlimit limit;
  struct ruleset handled = {ALL_FILES, net ? 0 : ALL_NETWORK, ALL_SCOPES};
  struct shown *s = argument;
  struct shown s = {text, size, "", 0};
  struct sigaction action = {.sa_handler = handler == (long)SIG_IGN ? SIG_IGN : never_runs,
  struct sigaction old;
  struct stat target;
  struct stat target;
  struct stat target;
  switch (number) {
  switch (number) {
  syscall(SYS_close_range, 0, ~0u, 0);
  syscall(SYS_read, file, text, sizeof text - 1), close(file);
  uint64_t devices = IOCTL_DEV | LANDLOCK_ACCESS_FS_MAKE_CHAR | LANDLOCK_ACCESS_FS_MAKE_BLOCK;
  uint64_t files, network, scopes;
  uint64_t sink = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE | IOCTL_DEV;
  version = syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
  while (*digit >= '0' && *digit <= '9') value = 10 * value + *digit++ - '0';
  while (*list && *list != value) list++;
  while (c != NULL && c->cmsg_level == SOL_SOCKET) c = CMSG_NXTHDR(m, c);
  while (pthread_tryjoin_np(thread, NULL) != 0) sched_yield();
  while (s.step == 0) sched_yield();
  }
  }
  }
  }
  }
#define _GNU_SOURCE
#include "confine.h"
#include <asm/ioctls.h>
#include <asm/termbits.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/capability.h>
#include <linux/close_range.h>
#include <linux/ethtool.h>
#include <linux/fs.h>
#include <linux/ioprio.h>
#include <linux/kd.h>
#include <linux/landlock.h>
#include <linux/netlink.h>
#include <linux/seccomp.h>
#include <linux/sockios.h>
#include <linux/vt.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/param.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
// A file that takes the output may be opened again.
// A stand-in needs two descriptors. It knows only its own limits and those of its children.
// A terminal answers queries as if typed, so its settings can signal other programs. Signal keys
// A thread that is named is taken to be the caller. Groups and users may only be asked about.
// among guests. None may be adopted, resized, stopped, locked, sent a break, made to signal its
// An error unless the process is a guest. A free number may be given out at any time.
// As kill, for guests only. Landlock sees to that if it has scopes.
// Copyright 2026 Anthropic PBC
// During the call, this word of the request at a[3] points to a[2], the copy of the buffer.
// Everything outside /dev, which holds the user's terminals, and three places in it.
// group, switched, or have its modem lines, packet mode or console modes set.
// Holds the text in a table of its own until the guest has opened it.
// Landlock also closes the memory and descriptors of other processes under /proc.
// Landlock as of Linux 6.12, which older headers do not describe.
// Landlock does not cover modes, owners and times. Such a change is made as fchmodat, fchownat or
// Landlock lets a guest inspect only guests, and the children of a guest are guests.
// Landlock may let a descriptor signal a whole group.
// Landlock may refuse the question.
// Limits the stand-in process with Landlock, and checks or rewrites its calls.
// Linux ignores a bit past its table of descriptors, whose size is a power of two.
// may only go off and back on, and nothing new may strip input or stop writers.
// Only the controlling terminal may be set or flushed, from its foreground, which passes only
// Runs apart, so the file checked is the file changed.
// SPDX-License-Identifier: Apache-2.0
// The first guest counts as the leader of a group that the runner leads.
// The folder shows the guest's descriptors in order.
// The message names no peer and sets no protocol option.
// The owner of a user namespace needs no capabilities for these.
// The set is as large as the host's, or as the processors need.
// The signal stays blocked. Setting the default action would discard it.
// The version of Landlock, and the first for each subject (Linux 6.7, 6.10 and 6.12).
// utimensat on a link to the opened target, and refused unless that is in the box or a memfd.
enum { ALL_FILES = 0xFFFF, ALL_NETWORK = 3, ALL_SCOPES = 3 };
enum { PORTS = 4, DEVICES, SCOPES };
enum { SET_ID = S_ISUID | S_ISGID };
enum { TRUNCATE = 1 << 14, IOCTL_DEV = 1 << 15 };
int in_box(const char *link) {
long answer(long number, const long *a) {
long apart(long (*work)(const long *), const long *args) {
long perform(long number, const long *a) {
static __thread char chosen[PATH_MAX];
static char box[PATH_MAX], program[PATH_MAX];
static const long link_queries[] = {
static const long network_changes[] = {
static const long port_filters[] = {SO_ATTACH_REUSEPORT_CBPF, SO_ATTACH_REUSEPORT_EBPF,
static int alike(const struct termios *wanted, const struct termios *old) {
static int among(long value, const long *list) {
static int child(int process) {
static int decimal(const char *digit) {
static int disturbs_terminal(const long *a) {
static int foreign(int group) {
static int guest(int process) {
static int is_terminal(int descriptor) { return isatty(descriptor) || errno == EACCES; }
static int names_program(const char *path) {
static int online, processors, first_group;
static int real_time(int policy) {
static int sets_id(const struct change *c, const char *link) {
static int signals_group(const long *a) {
static int stays(struct msghdr *m) {
static int within(const char *path, const char *folder) {
static long affinity(const long *a) {
static long aim(int process, int thread, int number, const void *given) {
static long ask_network(const long *a, int word) {
static long become(const int *kept, long count) {
static long change(long number, long directory, long path, long flags, long first, long second) {
static long change_in_box(const long *argument) {
static long change_open(long number, int descriptor, long first, long second) {
static long choose(const char *path) {
static long fetch(const long *a) {
static long first_processor(int *processor, int *node) {
static long impersonate(unsigned wanted) {
static long limits(int who, long resource, const struct rlimit *new, struct rlimit *old) {
static long list(const long *a) {
static long new_mode(long number, const long *a) {
static long open_target(const struct change *c) {
static long persona;
static long prioritize(long number, const long *a, long thread) {
static long read_link(long directory, const char *path, char *text, int size) {
static long reap(long handler, long flags) {
static long set_group(const long *a) {
static long show(const char *text, long size, long flags) {
static long signal_by_descriptor(const long *a) {
static long signal_each(const long *a) {
static long signal_guests(int target, unsigned number) {
static long stranger(int process) {
static long version;
static long watch(const long *a) {
static long within_table(int count) {
static struct rlimit noted[2];    // on data and address space, which would stop the stand-in
static struct termios terminal;  // as the controlling terminal was at the start
static void *hold(void *argument) {
static void *run_job(void *argument) {
static void allow(int rules, const char *path, uint64_t access) {
static void allow_output(int rules, int descriptor, const char *path) {
static void allow_reading(int rules) {
static void choose_box(const char *folder) {
static void never_runs(int signal) { (void)signal; }
struct change {
struct job {
struct ruleset {
struct shown {
void confine(const char *folder, const char *file, long stack, int net, int cpus) {
void must(int ok, const char *what) {
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
};
};
};
};

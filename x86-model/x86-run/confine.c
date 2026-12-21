// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Limits the stand-in process with Landlock, and checks or rewrites its calls.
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

void must(int ok, const char *what) {
  if (ok) return;
  fprintf(stderr, "x86-run: host: %s: %s\n", what, strerror(errno));
  _exit(FAILED);
}

static char box[PATH_MAX], program[PATH_MAX];
static int online, processors, first_group;
static struct termios terminal;  // as the controlling terminal was at the start
static struct rlimit noted[2];    // on data and address space, which would stop the stand-in
static long persona;
enum { SET_ID = S_ISUID | S_ISGID };

// Landlock as of Linux 6.12, which older headers do not describe.
struct ruleset {
  uint64_t files, network, scopes;
};
enum { TRUNCATE = 1 << 14, IOCTL_DEV = 1 << 15 };
enum { ALL_FILES = 0xFFFF, ALL_NETWORK = 3, ALL_SCOPES = 3 };

// The version of Landlock, and the first for each subject (Linux 6.7, 6.10 and 6.12).
static long version;
enum { PORTS = 4, DEVICES, SCOPES };

static void allow(int rules, const char *path, uint64_t access) {
  struct landlock_path_beneath_attr rule = {access, open(path, O_PATH)};
  must(syscall(SYS_landlock_add_rule, rules, LANDLOCK_RULE_PATH_BENEATH, &rule, 0) == 0, path);
  close(rule.parent_fd);
}

static int within(const char *path, const char *folder) {
  size_t length = strlen(folder);
  if (strncmp(path, folder, length) != 0) return 0;
  return length == 1 || path[length] == '/' || path[length] == 0;
}

static void choose_box(const char *folder) {
  must(realpath(folder, box) != NULL, folder);
  errno = EPERM;
  must(!within(box, "/proc") && !within(box, "/sys") && !within("/dev/pts", box),
       "the box may not hold /dev/pts or lie in /proc or /sys");
}

// Everything outside /dev, which holds the user's terminals, and three places in it.
static void allow_reading(int rules) {
  allow(rules, "/", LANDLOCK_ACCESS_FS_READ_DIR);
  DIR *root = opendir("/");
  must(root != NULL, "/");
  for (struct dirent *entry; (entry = readdir(root)) != NULL;) {
    char name[PATH_MAX], path[PATH_MAX];
    snprintf(name, sizeof name, "/%s", entry->d_name);
    if (realpath(name, path) != NULL && !within("/dev", path) && !within(path, "/dev"))
      allow(rules, path, LANDLOCK_ACCESS_FS_READ_FILE);
  }
  closedir(root);
  const char *sources[] = {"/dev/random", "/dev/urandom", "/dev/shm"};
  for (int i = 0; i < 3; i++)
    if (access(sources[i], F_OK) == 0)
      allow(rules, sources[i],
            LANDLOCK_ACCESS_FS_READ_FILE | (i < 2 && version >= DEVICES ? IOCTL_DEV : 0));
}

// A file that takes the output may be opened again.
static void allow_output(int rules, int descriptor, const char *path) {
  struct stat target;
  if ((fcntl(descriptor, F_GETFL) & O_ACCMODE) == O_RDONLY) return;
  if (fstat(descriptor, &target) == 0 && S_ISREG(target.st_mode) && target.st_nlink != 0)
    allow(rules, path, LANDLOCK_ACCESS_FS_WRITE_FILE | TRUNCATE);
}

// Landlock also closes the memory and descriptors of other processes under /proc.
void confine(const char *folder, const char *file, long stack, int net, int cpus) {
  online = net;
  processors = cpus;
  first_group = getpgrp();
  if (folder[0] != 0) choose_box(folder);
  for (int i = 0; i < 3; i++)
    if (tcgetpgrp(i) >= 0) syscall(SYS_ioctl, i, TCGETS, &terminal);
  must(realpath(file, program) != NULL, file);
  struct rlimit limit;
  getrlimit(RLIMIT_STACK, &limit);
  limit.rlim_cur = MIN((rlim_t)stack, limit.rlim_max);
  must(setrlimit(RLIMIT_STACK, &limit) == 0, "stack limit");
  getrlimit(RLIMIT_DATA, &noted[0]), getrlimit(RLIMIT_AS, &noted[1]);
  persona = syscall(SYS_personality, ~0u);

  uint64_t devices = IOCTL_DEV | LANDLOCK_ACCESS_FS_MAKE_CHAR | LANDLOCK_ACCESS_FS_MAKE_BLOCK;
  errno = ENOTSUP;
  version = syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
  must(version >= PORTS, "Linux 6.7 or later is needed, with Landlock turned on");
  struct ruleset handled = {ALL_FILES, net ? 0 : ALL_NETWORK, ALL_SCOPES};
  if (version < DEVICES) handled.files &= ~IOCTL_DEV;
  if (version < SCOPES) handled.scopes = 0;
  int rules = syscall(SYS_landlock_create_ruleset, &handled, sizeof handled, 0);
  must(rules >= 0, "landlock");
  uint64_t sink = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_WRITE_FILE | IOCTL_DEV;
  sink &= handled.files;
  allow_reading(rules);
  allow(rules, "/dev/null", sink);
  allow(rules, "/dev/full", sink);
  allow(rules, "/dev/zero", sink);
  allow_output(rules, 1, "/dev/stdout");
  allow_output(rules, 2, "/dev/stderr");
  if (box[0] != 0) allow(rules, box, ALL_FILES & ~devices);
  must(prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0, "prctl");
  must(syscall(SYS_landlock_restrict_self, rules, 0) == 0, "landlock");
  close(rules);

  struct __user_cap_header_struct self = {_LINUX_CAPABILITY_VERSION_3, 0};
  struct __user_cap_data_struct none[2] = {0};
  must(syscall(SYS_capset, &self, none) == 0, "capset");
}

long perform(long number, const long *a) {
  long result = syscall(number, a[0], a[1], a[2], a[3], a[4], a[5]);
  return result == -1 ? -errno : result;
}

struct job {
  long (*work)(const long *);
  const long *args;
  long result;
};

static void *run_job(void *argument) {
  struct job *job = argument;
  if (syscall(SYS_close_range, ~0u, ~0u, CLOSE_RANGE_UNSHARE) != 0) return NULL;
  job->result = job->work(job->args);
  syscall(SYS_close_range, 0, ~0u, 0);
  return NULL;
}

long apart(long (*work)(const long *), const long *args) {
  struct job job = {work, args, -ENOMEM};
  pthread_t thread;
  if (pthread_create(&thread, NULL, run_job, &job) != 0) return job.result;
  // Sleeping here would look like a blocked call.
  while (pthread_tryjoin_np(thread, NULL) != 0) sched_yield();
  return job.result;
}

// Landlock does not cover modes, owners and times. Such a change is made as fchmodat, fchownat or
// utimensat on a link to the opened target, and refused unless that is in the box or a memfd.
struct change {
  long number, directory, path, flags, first, second;
};

int in_box(const char *link) {
  char name[PATH_MAX] = "";
  if (readlink(link, name, sizeof name - 1) < 0) return 0;
  return strncmp(name, "/memfd:", 7) == 0 || (box[0] != 0 && within(name, box));
}

static long open_target(const struct change *c) {
  const char *path = (const char *)c->path;
  int itself = c->flags & AT_EMPTY_PATH && path != NULL && path[0] == 0;
  if (itself && (int)c->directory != AT_FDCWD) return perform(SYS_dup, (long[6]){c->directory});
  long how = c->flags & AT_SYMLINK_NOFOLLOW ? O_PATH | O_NOFOLLOW : O_PATH;
  return perform(SYS_openat, (long[6]){c->directory, (long)(itself ? "." : path), how});
}

static int sets_id(const struct change *c, const char *link) {
  struct stat target;
  if (c->number != SYS_fchmodat || !(c->first & SET_ID)) return 0;
  return stat(link, &target) != 0 || !S_ISDIR(target.st_mode);
}

// Runs apart, so the file checked is the file changed.
static long change_in_box(const long *argument) {
  const struct change *c = (const void *)argument;
  char link[64];
  long target = open_target(c);
  if (target < 0) return target;
  snprintf(link, sizeof link, "/proc/thread-self/fd/%ld", target);
  long args[6] = {AT_FDCWD, (long)link, c->first, c->second};
  return in_box(link) && !sets_id(c, link) ? perform(c->number, args) : -EPERM;
}

static long change(long number, long directory, long path, long flags, long first, long second) {
  struct change c = {number, directory, path, flags, first, second};
  if (flags & ~(AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW)) return -EINVAL;
  return apart(change_in_box, (const void *)&c);
}

static long change_open(long number, int descriptor, long first, long second) {
  if (fcntl(descriptor, F_GETFL) & O_PATH) return -EBADF;  // or closed
  return change(number, descriptor, (long)"", AT_EMPTY_PATH, first, second);
}

static int names_program(const char *path) {
  char own[64];
  snprintf(own, sizeof own, "/proc/%d/exe", getpid());
  return path != NULL && (strcmp(path, "/proc/self/exe") == 0 || strcmp(path, own) == 0);
}

static long read_link(long directory, const char *path, char *text, int size) {
  if (!names_program(path) || text == NULL || size <= 0)
    return perform(SYS_readlinkat, (long[6]){directory, (long)path, (long)text, size});
  size_t length = strnlen(program, size);
  memcpy(text, program, length);
  return length;
}

static long fetch(const long *a) {
  struct stat target;
  const char *path = names_program((char *)a[0]) ? program : (char *)a[0];
  if (access(path, X_OK) != 0 || stat(path, &target) != 0) return -errno;
  if (!S_ISREG(target.st_mode)) return -EACCES;
  long file = perform(SYS_open, (long[6]){(long)path, O_NONBLOCK});
  return file < 0 ? file : perform(SYS_pread64, (long[6]){file, a[1], a[2], a[3]});
}

static __thread char chosen[PATH_MAX];

static long choose(const char *path) {
  if (names_program(path)) path = program;
  if (realpath(path, chosen) == NULL) snprintf(chosen, sizeof chosen, "%s", path);
  return 0;
}

struct shown {
  const char *text;
  long size;
  char link[64];
  _Atomic int step;
};

// Holds the text in a table of its own until the guest has opened it.
static void *hold(void *argument) {
  struct shown *s = argument;
  int own = syscall(SYS_close_range, 0, ~0u, CLOSE_RANGE_UNSHARE) == 0;
  int file = own ? syscall(SYS_memfd_create, "", 0) : -1;
  if (file >= 0 && pwrite(file, s->text, s->size, 0) >= 0)
    snprintf(s->link, sizeof s->link, "/proc/self/task/%ld/fd/%d", syscall(SYS_gettid), file);
  for (s->step = 1; s->step == 1;) sched_yield();
  return NULL;
}

static long show(const char *text, long size, long flags) {
  struct shown s = {text, size, "", 0};
  pthread_t thread;
  if (pthread_create(&thread, NULL, hold, &s) != 0) return -ENOMEM;
  while (s.step == 0) sched_yield();
  long file = perform(SYS_open, (long[6]){(long)s.link, flags & (O_ACCMODE | O_PATH | O_CLOEXEC)});
  for (s.step = 2; pthread_tryjoin_np(thread, NULL) != 0;) sched_yield();
  return file;
}

static void never_runs(int signal) { (void)signal; }

// The signal stays blocked. Setting the default action would discard it.
static long reap(long handler, long flags) {
  struct sigaction action = {.sa_handler = handler == (long)SIG_IGN ? SIG_IGN : never_runs,
                             .sa_flags = flags & (SA_NOCLDSTOP | SA_NOCLDWAIT)};
  return sigaction(SIGCHLD, &action, NULL);
}

static int decimal(const char *digit) {
  int value = 0;
  while (*digit >= '0' && *digit <= '9') value = 10 * value + *digit++ - '0';
  return value;
}

// The folder shows the guest's descriptors in order.
static long list(const long *a) {
  DIR *descriptors = opendir("/proc/self/fd");
  if (descriptors == NULL) return -errno;
  long count = 0;
  for (struct dirent *entry; count < a[1] && (entry = readdir(descriptors)) != NULL;)
    if (entry->d_name[0] != '.' && fcntl(decimal(entry->d_name), F_GETFD) == 0)
      ((int *)a[0])[count++] = decimal(entry->d_name);
  closedir(descriptors);
  return count < a[1] ? count : -EMFILE;
}

static long become(const int *kept, long count) {
  struct sigaction old;
  sigaction(SIGCHLD, NULL, &old);
  reap((long)old.sa_handler, 0);
  prctl(PR_SET_DUMPABLE, 1);
  strcpy(program, chosen);
  long next = 0;
  for (long i = 0; i < count; next = kept[i++] + 1)
    if (next < kept[i]) syscall(SYS_close_range, next, kept[i] - 1, 0);
  return perform(SYS_close_range, (long[6]){next, ~0u});
}

// A terminal answers queries as if typed, so its settings can signal other programs. Signal keys
// may only go off and back on, and nothing new may strip input or stop writers.
static int alike(const struct termios *wanted, const struct termios *old) {
  int keys[] = {VINTR, VQUIT, VSUSP};
  for (int i = 0; i < 3; i++)
    if (wanted->c_cc[keys[i]] != 0 && wanted->c_cc[keys[i]] != old->c_cc[keys[i]]) return 0;
  return !(wanted->c_iflag & ~old->c_iflag & ISTRIP || wanted->c_lflag & ~old->c_lflag & TOSTOP);
}

static int child(int process) {
  return waitid(P_PID, process, &(siginfo_t){0}, WEXITED | WNOHANG | WNOWAIT) == 0;
}

// Landlock lets a guest inspect only guests, and the children of a guest are guests.
static int guest(int process) {
  long list[2];
  return syscall(SYS_get_robust_list, process, list, list + 1) == 0 || child(process);
}

static long signal_each(const long *a) {
  DIR *all = opendir("/proc");
  if (all == NULL) return -EPERM;
  int target = a[0], number = a[1], group = target ? -target : getpgrp(), parent = 0;
  long result = target == -1 ? 0 : -EPERM;
  for (struct dirent *entry; (entry = readdir(all)) != NULL;) {
    int process = decimal(entry->d_name);
    if (process == 0 || process == getpid()) continue;
    if ((target != -1 && getpgid(process) != group) || !guest(process)) continue;
    if (process == getppid()) parent = process;  // last, since its end may end the caller
    else kill(process, number);
    result = 0;
  }
  closedir(all);
  if (parent && parent == getppid()) kill(parent, number);
  return target != -1 && group == getpgrp() ? kill(getpid(), number) : result;
}

// As kill, for guests only. Landlock sees to that if it has scopes.
static long signal_guests(int target, unsigned number) {
  int checked = version >= SCOPES || number > 64 || (target > 0 && guest(target));

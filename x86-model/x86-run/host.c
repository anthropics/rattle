// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Routes the guest's system calls to a stand-in process, which owns the guest's files, directory
// and process number. It shares with the runner only struct shared and descriptor 2.
#define _GNU_SOURCE
#include "confine.h"
#include "maps.h"
#include "timers.h"
#include <cpuid.h>
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <linux/close_range.h>
#include <malloc.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <semaphore.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/shm.h>
#include <sys/signalfd.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

enum { ROOM = 1 << 23, ROOMS = 10, HEARD = 64 };

// From host_start on, one for each thread allowed and a last for the requests of maps.h.
static uint64_t lines = 1;
#define SPARE (lines - 1)

// Linux never raises this signal itself. It cuts short a call of the stand-in.
enum { INTERRUPT = SIGSTKFLT };

// One thread of the stand-in and the call it is making, with room for a buffer per argument.
struct line {
  sem_t asked, answered;
  long thread, number, args[6], result, raised;
  atomic_int begun, cut;  // a wait for `listening` is outside what has begun
  char rooms[ROOMS][ROOM];
} __attribute__((aligned(4096)));

// The memory shared by one runner and its stand-in, at the same address in both.
static struct shared {
  int status, signal;  // how both end
  sem_t over;
  atomic_int runner;
  sem_t listening;  // held to take signals, and to look at or shorten mapped files
  atomic_uint heard, passed, changed;
  siginfo_t signals[HEARD];
  struct line lines[];
} *shared;

static size_t shared_size(void) { return sizeof *shared + lines * sizeof *shared->lines; }

static atomic_int stand_in;

// The signals that this process holds for the guest.
static sigset_t held;

static void await(sem_t *event) {
  while (sem_wait(event) != 0) continue;
}

static void move_in(struct shared *fresh) {
  must(mremap(fresh, shared_size(), shared_size(), MREMAP_MAYMOVE | MREMAP_FIXED, shared) == shared,
       "mremap");
}

// Raw system calls, because glibc refuses signals 32 and 33.
static _Noreturn void end(void) {
  int number = shared->signal;
  if (number == 0) _exit(shared->status);
  uint64_t default_action[4] = {0}, mask = 1ull << (number - 1);
  if (mask & 0x418004FC) prctl(PR_SET_DUMPABLE, 0);  // the signals that dump core
  syscall(SYS_rt_sigaction, number, default_action, NULL, sizeof mask);
  syscall(SYS_rt_sigprocmask, SIG_UNBLOCK, &mask, NULL, sizeof mask);
  syscall(SYS_tgkill, getpid(), syscall(SYS_gettid), number);
  _exit(128 + number);
}

static int take(siginfo_t *found) {
  return syscall(SYS_rt_sigtimedwait, &held, found, &(struct timespec){0, 0}, 8) > 0;
}

// Moves signals from the stand-in to the shared list. With mine, one from itself is only returned.
static int listen_once(int mine) {
  int raised = 0;
  for (siginfo_t found; shared->heard - shared->passed < HEARD && take(&found);) {
    if (found.si_code < 0) ((long *)&found)[15] = found.si_errno, found.si_errno = 0;
    if (found.si_code == AIMED) found.si_code = SI_TKILL;
    if (mine && found.si_code == SI_USER && found.si_pid == getpid()) raised = found.si_signo;
    else shared->signals[shared->heard % HEARD] = found, shared->heard++;
  }
  return raised;
}

// Ends this process after the other one, using descriptors that the guest does not share.
// The stand-in also listens for signals, and may get another runner.
static void *watch(void *signals) {
  must(syscall(SYS_close_range, 0, ~0u, CLOSE_RANGE_UNSHARE) == 0, "close_range");
  struct pollfd events[] = {{-1, POLLIN, 0}, {signals ? signalfd(-1, signals, 0) : -1, POLLIN, 0}};
  atomic_int *other = signals ? &shared->runner : &stand_in;
  for (int watched = 0;; poll(events, 2, 1000)) {
    if (watched != *other)
      close(events[0].fd), events[0].fd = syscall(SYS_pidfd_open, watched = *other, 0);
    else if (events[0].fd < 0 || events[0].revents != 0) end();
    if (signals == NULL) continue;
    await(&shared->listening);
    listen_once(0);
    sem_post(&shared->listening);
    usleep(100);
  }
}

static void start_thread(void *(*work)(void *), void *argument) {
  pthread_t thread;
  errno = pthread_create(&thread, NULL, work, argument);
  must(errno == 0,
       "cannot start a thread: lower --threads, or raise ulimit -u, -v or the cgroup limit");
}

// The stand-in.

static void serve_all(void);

static long probe(const long *unused) { return (void)unused, open("/", O_PATH); }

// The arguments are flags, room for a descriptor, and the memory of the child.
static long fork_stand_in(struct line *line) {
  if (line->args[1] && apart(probe, NULL) < 0) return -EMFILE;
  struct shared *fresh = shmat(line->args[2], NULL, 0);
  if (fresh == (void *)-1) return -ENOMEM;
  await(&shared->listening);
  fresh->changed = shared->changed;
  pid_t child = fork();
  if (child == 0) move_in(fresh), serve_all();
  sem_post(&shared->listening);
  shmdt(fresh);
  if (line->args[1] && child > 0) *(int *)line->args[1] = syscall(SYS_pidfd_open, child, 0);
  return child < 0 ? -EAGAIN : child;
}

static __thread struct line *serving;

// Linux is about to make the call again. It ends instead, with the result inside the kernel.
// A close at that point has yet to be made.
static void interrupt(int signal, siginfo_t *info, void *context) {
  greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  (void)signal, (void)info;
  if (serving && serving->cut && r[REG_RIP] + 2 == r[REG_RCX] && r[REG_RAX] == serving->number
      && serving->number != SYS_close
      && (serving->number != SYS_futex || r[REG_RDI] == serving->args[0]))
    r[REG_RIP] += 2, r[REG_RAX] = -512;
}

// Signals that a call causes are heard before it is answered. Linux sends SIGPIPE and SIGXFSZ to
// the calling thread, so no other line can take them.
static void call(struct line *line) {
  int kills = line->number == SYS_kill || line->number == SYS_pidfd_send_signal;
  await(&shared->listening);
  if (line->number == SYS_futex) locate(&line->args[0]), locate(&line->args[4]);
  int alone = kills || may_shorten(line->number, line->args);
  if (!keep_maps(line->number, line->args, &line->result)) {
    if (!alone) sem_post(&shared->listening);
    line->begun = 1;
    line->result = answer(line->number, line->args);
    line->begun = 0;
    if (line->result == -EINTR && line->cut && line->number == SYS_futex) line->result = -516;
    if (!alone) await(&shared->listening);
  }
  shared->changed = note_change(line->number, line->args, line->result);
  line->raised = listen_once(line != &shared->lines[SPARE]);
  sem_post(&shared->listening);
}

static void *serve(void *argument) {
  struct line *line = serving = argument;
  line->thread = syscall(SYS_gettid);
  for (;;) {
    sem_post(&line->answered);
    await(&line->asked);
    if (line->number == SYS_clone) line->result = fork_stand_in(line);
    else call(line);
  }
  return NULL;
}

static void *end_when_told(void *unused) {
  (void)unused;
  await(&shared->over);
  end();
}

static void serve_all(void) {
  start_thread(watch, &held);
  prctl(PR_SET_PDEATHSIG, 0);
  start_thread(end_when_told, NULL);
  for (size_t i = 1; i < lines; i++) start_thread(serve, &shared->lines[i]);
  serve(&shared->lines[0]);
}

// The first request gives the arguments of host_start, and memory that holds all lines.
static void stand_in_main(void) {
  struct sigaction action = {.sa_sigaction = interrupt, .sa_flags = SA_SIGINFO | SA_RESTART};
  sigaction(INTERRUPT, &action, NULL);
  sigdelset(&held, INTERRUPT);
  sigprocmask(SIG_SETMASK, &held, NULL);

  mallopt(M_ARENA_MAX, 1);  // glibc opens files to manage more
  struct line *first = &shared->lines[0];
  prctl(PR_SET_PDEATHSIG, SIGKILL);
  if (getppid() != shared->runner) end();
  await(&first->asked);
  long *given = first->args;
  struct shared *all = shmat(given[0], (void *)given[1], 0);
  must(all != (void *)-1, "shmat");
  confine(first->rooms[0], first->rooms[1], given[2], given[3], given[4]);
  lines = given[5];
  shmdt(shared);
  shared = all;
  serve_all();
}

// The runner's side.

static int *asking, *overdue, copied, turns;

// The stand-ins of children that have no runner of their own yet, by line.
#define NEW_CHILD lines
static struct child {
  struct shared *memory;
  int number, end;
} *children;

// The memory goes away with the last process that has it.
static struct shared *new_memory(long *name) {
  *name = shmget(IPC_PRIVATE, shared_size(), SHM_NORESERVE | 0600);
  if (*name < 0) return NULL;
  struct shared *fresh = shmat(*name, NULL, 0);
  shmctl(*name, IPC_RMID, NULL);
  if (fresh == (void *)-1) return NULL;
  fresh->status = FAILED;
  fresh->runner = getpid();
  sem_init(&fresh->listening, 1, 1);
  sem_init(&fresh->over, 1, 0);
  for (size_t i = 0; i < lines; i++) {
    sem_init(&fresh->lines[i].asked, 1, 0);
    sem_init(&fresh->lines[i].answered, 1, 0);
  }
  return fresh;
}

static void check_space(void) {
  struct rlimit space;
  getrlimit(RLIMIT_AS, &space);
  errno = ENOMEM;
  must(space.rlim_cur >= (4ul << 30) + (lines - 1) * ROOMS * ROOM,
       "needs 4 GiB of address space and 80 MiB a thread: lower --threads or raise ulimit -v");
}

static struct shared *needed_memory(long *name) {
  struct shared *fresh = new_memory(name);
  must(fresh != NULL, "needs 80 MiB of shared memory a thread: lower --threads or raise the limits "
                      "(sysctl shmmax, shmall, overcommit_memory)");
  return fresh;
}

static uint64_t blocked, ignored;

// Faults, children and job control are the runner's own.
static void hold_signals(void) {
  for (long number = 1, action[4]; number <= 64; number++)
    if (syscall(SYS_rt_sigaction, number, NULL, action, 8) == 0 && action[0] == (long)SIG_IGN)
      ignored |= 1ul << (number - 1);
  int own[] = {SIGILL, SIGABRT, SIGBUS, SIGFPE, SIGSEGV, SIGCHLD, SIGTSTP, SIGTTIN, SIGTTOU};
  for (size_t i = 0; i < sizeof own / sizeof *own; i++) sigdelset(&held, own[i]);
  syscall(SYS_rt_sigprocmask, SIG_SETMASK, &held, &blocked, 8);
}

// Lean's run time exits by itself when it runs out of memory.
static void give_up(void) {
  shared->signal = 0;
  _exit(FAILED);
}

static char inherited[1024];

// Notes the guest's descriptors, and keeps the files of the Lean runtime off 0 to 2.
static void note_descriptors(void) {
  syscall(SYS_close_range, sizeof inherited, ~0u, 0);
  for (size_t i = 0; i < sizeof inherited; i++) inherited[i] = fcntl(i, F_GETFD) >= 0;
  for (int i = 0; i < 3; i++)
    if (!inherited[i]) open("/dev/null", O_RDWR);
}

// Forks before the Lean runtime has threads or files.
__attribute__((constructor)) static void first_stand_in(int count, char **args) {
  struct rlimit files;
  getrlimit(RLIMIT_NOFILE, &files);
  errno = EMFILE;
  must(files.rlim_cur >= 16, "needs a limit of at least 16 open files: raise ulimit -n");
  if (count > 1 && strcmp(args[1], "--boot") == 0) return note_descriptors();
  check_space();
  atexit(give_up);
  if (count < 2) {
    shared = mmap(NULL, offsetof(struct shared, lines), PROT_READ | PROT_WRITE,
                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    must(shared != MAP_FAILED, "mmap");
    return note_descriptors();
  }
  int self = syscall(SYS_pidfd_open, getpid(), 0);
  must(self >= 0, "the system call pidfd_open is needed");
  close(self);
  shared = needed_memory(&(long){0});
  sigfillset(&held);
  pid_t child = fork();
  must(child >= 0, "fork");
  if (child == 0) stand_in_main();
  stand_in = child;
  note_descriptors();
  turns = syscall(SYS_memfd_create, "", 0);
  hold_signals();
  signal(SIGCHLD, SIG_IGN);
}

static int answered(struct line *line, long microseconds) {
  if (microseconds == 0) return sem_trywait(&line->answered) == 0;
  struct timespec limit;
  clock_gettime(CLOCK_REALTIME, &limit);
  long nanoseconds = limit.tv_nsec + microseconds * 1000;
  limit.tv_sec += nanoseconds / 1000000000;
  limit.tv_nsec = nanoseconds % 1000000000;
  return sem_timedwait(&line->answered, &limit) == 0;
}

static int ended(int end) { return poll(&(struct pollfd){end, POLLIN, 0}, 1, 0) > 0; }

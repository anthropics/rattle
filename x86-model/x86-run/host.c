














































































                        uint64_t threads, uint64_t processors) {
                      "(sysctl shmmax, shmall, overcommit_memory)");
                      uint64_t d, uint64_t e, uint64_t f) {
                      | CLONE_NEWPID | CLONE_NEWNET };
                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
       "cannot start a thread: lower --threads, or raise ulimit -u, -v or the cgroup limit");
       "mremap");
       "needs 4 GiB of address space and 80 MiB a thread: lower --threads or raise ulimit -v");
      && (serving->number != SYS_futex || r[REG_RDI] == serving->args[0]))
      && serving->number != SYS_close
      close(events[0].fd), events[0].fd = syscall(SYS_pidfd_open, watched = *other, 0);
      ignored |= 1ul << (number - 1);
      overdue[i] = time(NULL) > limit;
      return -1;
      sent |= (found[count++] = shared->signals[shared->passed % HEARD]).si_code == SI_USER;
      sent |= own[mine].si_code == SI_USER, mine += passes(&own[mine]);
    asking[index] = 0;
    await(&line->asked);
    await(&shared->listening);
    before = now;
    blocked++;
    child->memory->runner = copy;
    child->memory->signal = 0;
    else call(line);
    else if (events[0].fd < 0 || events[0].revents != 0) end();
    else shared->signals[shared->heard % HEARD] = found, shared->heard++;
    for (; shared->passed != shared->heard && count < HEARD; shared->passed++)
    for (k = 0; k < mine && memcmp(&own[k], &found[i], sizeof *own) != 0;) k++;
    forget(child);
    if (!alone) await(&shared->listening);
    if (!alone) sem_post(&shared->listening);
    if (!asking[i] || has_answer(line, 0)) continue;
    if (!inherited[i]) open("/dev/null", O_RDWR);
    if (!sent) break;
    if (!waits) {
    if (asking[i]) host_result(i);
    if (children[i].memory && ended(children[i].end)) return 1;
    if (children[index].memory && ended(children[index].end)) return -EINTR;
    if (found.si_code < 0) ((long *)&found)[15] = found.si_errno, found.si_errno = 0;
    if (found.si_code == AIMED) found.si_code = SI_TKILL;
    if (has_answer(line, waits ? 0 : 50)) continue;
    if (inherited[i] && i != 2) dup2(null, i);
    if (k < mine) own[k].si_signo = -1;
    if (line->number == SYS_clone) line->result = fork_stand_in(line);
    if (line->result == -EINTR && line->cut && line->number == SYS_futex) line->result = -516;
    if (mine && found.si_code == SI_USER && found.si_pid == getpid()) raised = found.si_signo;
    if (own[k].si_signo > 0) found[count++] = own[k];
    if (signals == NULL) continue;
    if (syscall(SYS_rt_sigaction, number, NULL, action, 8) == 0 && action[0] == (long)SIG_IGN)
    if (watched != *other)
    int waits = overdue[i] || (line->begun && asleep(i) && line->begun);
    line->begun = 0;
    line->begun = 1;
    line->result = -ENOMEM, sem_post(&line->answered);
    line->result = answer(line->number, line->args);
    listen_once(0);
    must(shared != MAP_FAILED, "mmap");
    now = blocked_calls(limit);
    perror("x86-run: host: fork failed, so the new process ends with status 125");
    r[REG_RIP] += 2, r[REG_RAX] = -512;
    return 0;
    return note_descriptors();
    sem_init(&fresh->lines[i].answered, 1, 0);
    sem_init(&fresh->lines[i].asked, 1, 0);
    sem_post(&line->answered);
    sem_post(&shared->listening);
    shared = mmap(NULL, offsetof(struct shared, lines), PROT_READ | PROT_WRITE,
    struct line *line = line_at(i);
    usleep(100);
    while (!answered(&fresh->lines[i], 1000) && !ended(end)) continue;
    while (asking[i] && !has_answer(line_at(i), 1000)) host_interrupt(i);
    while (mine < HEARD && take(&own[mine]))
    }
  ((long *)found)[15] = child->number;
  (void)signal, (void)info;
  (void)unused;
  *name = shmget(IPC_PRIVATE, shared_size(), SHM_NORESERVE | 0600);
  *slot = (struct seen){frame, page};
  __cpuid_count(leaf, subleaf, r[0], r[1], r[2], r[3]);
  _exit(128 + number);
  _exit(FAILED);
  asking = calloc(lines + 1, sizeof *asking);
  asking[index] = 0;
  asking[index] = 1;
  atexit(give_up);
  atomic_int *other = signals ? &shared->runner : &stand_in;
  atomic_int begun, cut;  // a wait for `listening` is outside what has begun
  atomic_int runner;
  atomic_uint heard, passed, changed;
  await(&first->asked);
  await(&shared->listening);
  await(&shared->listening);
  await(&shared->over);
  await_lines(fresh, children[NEW_CHILD].end);
  await_lines(shared, -1);
  char path[64], text[256];
  char rooms[ROOMS][ROOM];
  check_space();
  check_space();
  child->memory = NULL;
  children = calloc(lines + 1, sizeof *children);
  children[index] = children[NEW_CHILD];
  children[NEW_CHILD] = (struct child){fresh, number, syscall(SYS_pidfd_open, number, 0)};
  children[NEW_CHILD].memory = NULL;
  clock_gettime(CLOCK_REALTIME, &limit);
  close(self);
  confine(first->rooms[0], first->rooms[1], given[2], given[3], given[4]);
  const Elf64_Ehdr *image = (const Elf64_Ehdr *)getauxval(AT_SYSINFO_EHDR);
  else if (!vforked && keep_time(number, args, &line->result)) sem_post(&line->answered);
  else if (ended(child->end)) *found = (siginfo_t){.si_signo = SIGKILL};
  else if (number == SYS_clone) fork_child(line);
  else return 0;
  else sem_post(&line->asked);
  end();
  end();
  enum { NAMESPACES = CLONE_NEWNS | CLONE_NEWCGROUP | CLONE_NEWUTS | CLONE_NEWIPC | CLONE_NEWUSER
  enum { SHARING = CLONE_FS | CLONE_FILES | CLONE_PARENT };
  errno = -result;
  errno = EMFILE;
  errno = ENOMEM;
  errno = ERANGE;
  errno = pthread_create(&thread, NULL, work, argument);
  fclose(status);
  FILE *status = fopen(path, "r");
  first->args[1] = (long)(shared = needed_memory(&first->args[0]));
  first->args[2] = stack;
  first->args[3] = net;
  first->args[4] = processors;
  first->args[5] = lines = threads + 1;
  for (;;) {
  for (int i = 0; i < 3; i++)
  for (int sent = 0;; sent = 0, catch_up()) {
  for (int watched = 0;; poll(events, 2, 1000)) {
  for (long number = 1, action[4]; number <= 64; number++)
  for (siginfo_t found; shared->heard - shared->passed < HEARD && take(&found);) {
  for (size_t i = 0, k; i < count; i++) {
  for (size_t i = 0; i < lines; i++)
  for (size_t i = 0; i < lines; i++) count += hear_child(&children[i], &found[count]);
  for (size_t i = 0; i < lines; i++) {
  for (size_t i = 0; i < lines; i++) {
  for (size_t i = 0; i < lines; i++) {
  for (size_t i = 0; i < sizeof inherited; i++)
  for (size_t i = 0; i < sizeof inherited; i++) inherited[i] = fcntl(i, F_GETFD) >= 0;
  for (size_t i = 0; i < sizeof own / sizeof *own; i++) sigdelset(&held, own[i]);
  for (size_t i = 0; i <= NEW_CHILD; i++)
  for (size_t i = 0; i <= NEW_CHILD; i++) forget(&children[i]);
  for (size_t i = 1; i < lines; i++) start_thread(serve, &shared->lines[i]);
  for (size_t k = 0; k < mine; k++)
  fresh->changed = shared->changed;
  fresh->runner = getpid();
  fresh->signal = SIGKILL;
  fresh->status = FAILED;
  getrlimit(RLIMIT_AS, &space);
  getrlimit(RLIMIT_NOFILE, &files);
  greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  hold_signals();
  host_ask(index, BECOME, host_room_address(index, 0), lean_sarray_size(kept) / 4, 0, 0, 0, 0);
  host_ask(SPARE, LET_GO, 0, 0, 0, 0, 0, 0);
  host_ask(SPARE, number, a, b, host_room_address(SPARE, 1), host_room_address(SPARE, 0), 0, 0);
  host_put(index, 0, kept);
  host_put(SPARE, 1, page);
  host_result(SPARE);
  if (!copied && getpgid(stand_in) != getpgrp()) return 1;
  if (!gone && !has_answer(line, 0)) syscall(SYS_tgkill, serves(index), line->thread, INTERRUPT);
  if (!keep_maps(line->number, line->args, &line->result)) {
  if (*name < 0) return NULL;
  if (child == 0) move_in(fresh), serve_all();
  if (child == 0) stand_in_main();
  if (child->memory == NULL) return 0;
  if (child->memory) shmdt(child->memory), close(child->end);
  if (copy != 0) {
  if (copy < 0) {
  if (count < 2) {
  if (count > 1 && strcmp(args[1], "--boot") == 0) return note_descriptors();
  if (found->si_code != SI_KERNEL) return !copied && found->si_pid != getpid();
  if (found->si_code == SI_TIMER) return describe_timer(found);
  if (fresh == (void *)-1) return -ENOMEM;
  if (fresh == (void *)-1) return NULL;
  if (fresh) sem_post(&line->asked), await(&line->answered);
  if (from == NULL) return 0;
  if (from->passed != from->heard) *found = from->signals[from->passed % HEARD], from->passed++;
  if (getppid() != shared->runner) end();
  if (image) memcpy(lean_sarray_cptr(bytes), image, size);
  if (line->args[1] && apart(probe, NULL) < 0) return -EMFILE;
  if (line->args[1] && child > 0) *(int *)line->args[1] = syscall(SYS_pidfd_open, child, 0);
  if (line->number == SYS_futex) locate(&line->args[0]), locate(&line->args[4]);
  if (mask & 0x418004FC) prctl(PR_SET_DUMPABLE, 0);  // the signals that dump core
  if (microseconds == 0) return sem_trywait(&line->answered) == 0;
  if (number < 0) return (void)shmdt(fresh);
  if (number == 0) _exit(shared->status);
  if (number == REPORT && !shared->changed) return lean_alloc_sarray(1, 0, 0);
  if (old.page) lean_dec(old.page);
  if (serving && serving->cut && r[REG_RIP] + 2 == r[REG_RCX] && r[REG_RAX] == serving->number
  if (started) sleep(5);  // watch cuts this short
  if (starts) catch_up();
  if (status == NULL) return 0;
  if (vforked && (number == SYS_clone || number == NAME))
  int alone = kills || may_shorten(line->number, line->args);
  int before = -1, now = blocked_calls(limit);
  int blocked = 0;
  int gone = children[index].memory && ended(children[index].end);  // its number may be reused
  int kills = line->number == SYS_kill || line->number == SYS_pidfd_send_signal;
  int null = open("/dev/null", O_RDWR);
  int number = found->si_signo;
  int number = line->result;
  int number = shared->signal;
  int number, end;
  int own[] = {SIGILL, SIGABRT, SIGBUS, SIGFPE, SIGSEGV, SIGCHLD, SIGTSTP, SIGTTIN, SIGTTOU};
  int raised = 0;
  int self = syscall(SYS_pidfd_open, getpid(), 0);
  int started = shared->signal != 0;
  int status, signal;  // how both end
  int usual = (line->args[0] & (CSIGNAL | SHARING | NAMESPACES)) == SIGCHLD;
  int vforked = children[number == NAME ? ~a : index].memory != NULL;
  int waits = line->number == SYS_wait4 || line->number == SYS_waitid;
  lean_object *bytes = lean_alloc_sarray(1, count * sizeof *found, count * sizeof *found);
  lean_object *bytes = lean_alloc_sarray(1, size, size);
  lean_object *bytes = lean_alloc_sarray(1, size, size);
  limit.tv_nsec = nanoseconds % 1000000000;
  limit.tv_sec += nanoseconds / 1000000000;
  line->begun = line->cut = line->raised = overdue[index] = 0;
  line->cut = 1;
  line->number = number;
  line->raised = listen_once(line != &shared->lines[SPARE]);
  line->result = line->args[0] & NAMESPACES ? -EPERM : -EAGAIN;
  line->thread = syscall(SYS_gettid);
  lines = given[5];
  long *given = first->args;
  long args[6] = {a, b, c, d, e, f};
  long nanoseconds = limit.tv_nsec + microseconds * 1000;
  long result = host_result(SPARE);
  long thread, number, args[6], result, raised;
  mallopt(M_ARENA_MAX, 1);  // glibc opens files to manage more
  memcpy(lean_sarray_cptr(bytes), found, count * sizeof *found);
  memcpy(lean_sarray_cptr(bytes), room(index, arg, size), size);
  memcpy(line->args, args, sizeof args);
  memcpy(room(index, arg, size), lean_sarray_cptr(bytes), size);
  memset(asking, 0, lines * sizeof *asking);
  move_in(child->memory);
  must((errno = -host_result(index)) == 0, "execve");
  must(all != (void *)-1, "shmat");
  must(arg < ROOMS && size <= ROOM, "room");
  must(asking && overdue && children && news, "calloc");
  must(child >= 0, "fork");
  must(errno == 0,
  must(files.rlim_cur >= 16, "needs a limit of at least 16 open files: raise ulimit -n");
  must(fresh != NULL, "needs 80 MiB of shared memory a thread: lower --threads or raise the limits "
  must(index < lines, "line");
  must(mremap(fresh, shared_size(), shared_size(), MREMAP_MAYMOVE | MREMAP_FIXED, shared) == shared,
  must(result >= 0, "storing to a mapped file");
  must(self >= 0, "the system call pidfd_open is needed");
  must(space.rlim_cur >= (4ul << 30) + (lines - 1) * ROOMS * ROOM,
  must(status != NULL || errno == ENOENT, path);
  must(syscall(SYS_close_range, 0, ~0u, CLOSE_RANGE_UNSHARE) == 0, "close_range");
  news = calloc(2 * HEARD + lines, sizeof *news);
  note_descriptors();
  note_overrun(timer, count);
  overdue = calloc(lines, sizeof *overdue);
  pid_t child = fork();
  pid_t child = fork();
  pid_t copy = fork();
  prctl(PR_SET_PDEATHSIG, 0);
  prctl(PR_SET_PDEATHSIG, SIGKILL);
  pthread_t thread;
  return (uint64_t)shared->lines[line_at(index) == &shared->lines[index] ? index : 0].rooms[arg];
  return 0;
  return 1;
  return answered(line, microseconds) && sem_post(&line->answered) == 0;
  return blocked;
  return bytes;
  return bytes;
  return bytes;
  return child < 0 ? -EAGAIN : child;
  return children[index].memory ? children[index].memory->lines : &shared->lines[index];
  return children[index].memory ? children[index].number : stand_in;
  return copied = 1;
  return fresh;
  return fresh;
  return has_answer(line, microseconds) && !(waits && struck());
  return host_get(SPARE, 0, result);
  return lean_box(0);
  return lean_box(0);
  return lean_box(0);
  return lean_box(0);
  return lean_box(0);
  return lean_box(0);
  return lean_box(0);
  return lean_box(0);
  return lean_box(0);
  return line->rooms[arg];
  return line_at(index)->result;
  return NULL;
  return number == SIGALRM || number == SIGVTALRM || number == SIGPROF || number == SIGXCPU;
  return old.page != page || old.frame != frame;
  return r[part % 4];
  return raised;
  return sem_timedwait(&line->answered, &limit) == 0;
  return strstr(text, "\nState:\tS") != NULL;
  return syscall(SYS_rt_sigtimedwait, &held, found, &(struct timespec){0, 0}, 8) > 0;
  sem_init(&fresh->listening, 1, 1);
  sem_init(&fresh->over, 1, 0);
  sem_post(&first->asked);
  sem_post(&line->answered);
  sem_post(&shared->listening);
  sem_post(&shared->listening);
  sem_post(&shared->over);
  sem_t asked, answered;
  sem_t listening;  // held to take signals, and to look at or shorten mapped files
  sem_t over;
  serve(&shared->lines[0]);
  serve_all();
  setpgid(-1, 1);  // fails, after waiting for the kernel's lock on tasks, which the sender holds
  settle();
  settle();
  shared = all;
  shared = needed_memory(&(long){0});
  shared->changed = note_change(line->number, line->args, line->result);
  shared->signal = 0;
  shared->signal = 0;
  shared->signal = SIGKILL;
  shared->signal = signal;
  shared->status = status;
  shmctl(*name, IPC_RMID, NULL);
  shmdt(fresh);
  shmdt(old);
  shmdt(shared);
  sigaction(INTERRUPT, &action, NULL);
  sigdelset(&held, INTERRUPT);
  sigfillset(&held);
  siginfo_t *found = news, own[HEARD];
  siginfo_t signals[HEARD];
  signal(SIGCHLD, SIG_IGN);
  sigprocmask(SIG_SETMASK, &held, NULL);
  size_t count = withdrawn_timer(found), mine = 0;
  size_t size = image ? image->e_shoff + image->e_shnum * image->e_shentsize : 0;
  size_t size = lean_sarray_size(bytes);
  snprintf(first->rooms[0], ROOM, "%s", lean_string_cstr(folder));
  snprintf(first->rooms[1], ROOM, "%s", lean_string_cstr(file));
  snprintf(path, sizeof path, "/proc/%d/task/%ld/status", serves(index), line_at(index)->thread);
  stand_in = child->number;
  stand_in = child;
  start_thread(end_when_told, NULL);
  start_thread(watch, &held);
  start_thread(watch, NULL);
  start_thread(watch, NULL);
  static struct seen { uint64_t frame; lean_object *page; } seen[1 << 22];
  struct child *child = &children[index];
  struct line *first = &shared->lines[0];
  struct line *first = old->lines;
  struct line *line = line_at(index);
  struct line *line = line_at(index);
  struct line *line = line_at(index);
  struct line *line = line_at(index);
  struct line *line = serving = argument;
  struct line lines[];
  struct pollfd events[] = {{-1, POLLIN, 0}, {signals ? signalfd(-1, signals, 0) : -1, POLLIN, 0}};
  struct rlimit files;
  struct rlimit space;
  struct seen *slot = &seen[frame % (1 << 22)], old = *slot;
  struct shared *all = shmat(given[0], (void *)given[1], 0);
  struct shared *fresh = new_memory(name);
  struct shared *fresh = shmat(*name, NULL, 0);
  struct shared *fresh = shmat(line->args[2], NULL, 0);
  struct shared *fresh = usual ? new_memory(&line->args[2]) : NULL;
  struct shared *from = child->memory;
  struct shared *memory;
  struct shared *old = shared;
  struct sigaction action = {.sa_sigaction = interrupt, .sa_flags = SA_SIGINFO | SA_RESTART};
  struct timespec limit;
  syscall(SYS_close_range, sizeof inherited, ~0u, 0);
  syscall(SYS_rt_sigaction, number, default_action, NULL, sizeof mask);
  syscall(SYS_rt_sigprocmask, SIG_SETMASK, &held, &blocked, 8);
  syscall(SYS_rt_sigprocmask, SIG_UNBLOCK, &mask, NULL, sizeof mask);
  syscall(SYS_tgkill, getpid(), syscall(SYS_gettid), number);
  text[fread(text, 1, sizeof text - 1, status)] = 0;
  time_t limit = time(NULL) + 2;
  turns = syscall(SYS_memfd_create, "", 0);
  uint32_t r[4];
  uint64_t default_action[4] = {0}, mask = 1ull << (number - 1);
  while (!answered(line_at(index), 1000))
  while (index == SPARE && !has_answer(line, 1000)) continue;
  while (lockf(turns, starts ? F_LOCK : F_ULOCK, 0) != 0) must(errno == EINTR, "lockf");
  while (now != 0 && (now < 0 || now != before)) {
  while (sem_wait(event) != 0) continue;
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
#define _GNU_SOURCE
#define NEW_CHILD lines
#define SPARE (lines - 1)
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
// A child has its own folder and descriptors and no new namespace, and sends SIGCHLD to its maker
// A close at that point has yet to be made.
// a row must agree.
// A signal that both processes got counts once, unless more than HEARD are queued.
// A vfork child cannot fork or map files, and its timers stay in its stand-in.
// and process number. It shares with the runner only struct shared and descriptor 2.
// Copyright 2026 Anthropic PBC
// Ends this process after the other one, using descriptors that the guest does not share.
// Every stand-in has its own memory at the address of `shared`.
// Faults, children and job control are the runner's own.
// Forks before the Lean runtime has threads or files.
// From host_start on, one for each thread allowed and a last for the requests of maps.h.
// Holding on to the page makes the next write to the frame copy it.
// Lean's run time exits by itself when it runs out of memory.
// Leaves the answer to be collected.
// Lets a signal to a process group reach every member, and the stand-in list what it got.
// Linux is about to make the call again. It ends instead, with the result inside the kernel.
// Linux never raises this signal itself. It cuts short a call of the stand-in.
// Moves signals from the stand-in to the shared list. With mine, one from itself is only returned.
// Notes the guest's descriptors, and keeps the files of the Lean runtime off 0 to 2.
// Once the lines are open, a process whose partner vanishes counts as killed.
// One signal for a vfork child. Only SIGKILL ends its stand-in.
// One thread of the stand-in and the call it is making, with room for a buffer per argument.
// own writes concern no guest. Stand-ins are kept from signalling a runner. Others address only
// Raw system calls, because glibc refuses signals 32 and 33.
// Routes the guest's system calls to a stand-in process, which owns the guest's files, directory
// SIGKILL ended a stand-in early. The parent learns of it once the child has gone its own way.
// Signals that a call causes are heard before it is answered. Linux sends SIGPIPE and SIGXFSZ to
// SPDX-License-Identifier: Apache-2.0
// The arguments are flags, room for a descriptor, and the memory of the child.
// the calling thread, so no other line can take them.
// The calls of the old program end first.
// the first one.
// The first request gives the arguments of host_start, and memory that holds all lines.
// the limit counts as blocked from then on, since it may wait for a lock held by a blocked call.
// The line's thread waits for an event. A call that causes it directly changes this state at once.
// The memory goes away with the last process that has it.
// The memory shared by one runner and its stand-in, at the same address in both.
// The number of blocked calls, or -1 if a call is making progress. A call that does so beyond
// The runner's side.
// The section headers come last in the image.
// The signals that this process holds for the guest.
// The stand-in also listens for signals, and may get another runner.
// The stand-in ends first, so that its files are closed when the runner has ended.
// The stand-in has mapped nothing since the fork, so a place that is free here is free there.
// The stand-in of a vfork child may be killed before it answers.
// The stand-in.
// The stand-ins of children that have no runner of their own yet, by line.
// Waits until every call has ended or is blocked. One call may unblock another, so two counts in
// What a terminal sends reaches the stand-in too, unless it has left the group, and the runner's
// when it ends.
__attribute__((constructor)) static void first_stand_in(int count, char **args) {
enum { INTERRUPT = SIGSTKFLT };
enum { ROOM = 1 << 23, ROOMS = 10, HEARD = 64 };
lean_obj_res host_ask(uint64_t index, uint64_t number, uint64_t a, uint64_t b, uint64_t c,
lean_obj_res host_attach_vfork_child(uint64_t index) {
lean_obj_res host_end(uint8_t status, uint8_t signal) {
lean_obj_res host_exec(uint64_t index, b_lean_obj_arg kept) {
lean_obj_res host_get(uint64_t index, uint64_t arg, uint64_t size) {
lean_obj_res host_hear(void) {
lean_obj_res host_interrupt(uint64_t index) {
lean_obj_res host_maps(uint64_t number, uint64_t a, uint64_t b, b_lean_obj_arg page) {
lean_obj_res host_put(uint64_t index, uint64_t arg, b_lean_obj_arg bytes) {
lean_obj_res host_start(b_lean_obj_arg folder, b_lean_obj_arg file, uint64_t stack, uint8_t net,
lean_obj_res host_taken(uint32_t timer, uint32_t count) {
lean_obj_res host_turn(uint8_t starts) {
lean_obj_res host_vdso(void) {
lean_obj_res host_yield(void) {
static __thread struct line *serving;
static _Noreturn void end(void) {
static atomic_int stand_in;
static char *room(uint64_t index, uint64_t arg, uint64_t size) {
static char inherited[1024];
static int *asking, *overdue, copied, turns;
static int answered(struct line *line, long microseconds) {
static int asleep(int index) {
static int blocked_calls(time_t limit) {
static int ended(int end) { return poll(&(struct pollfd){end, POLLIN, 0}, 1, 0) > 0; }
static int has_answer(struct line *line, long microseconds) {
static int hear_child(struct child *child, siginfo_t *found) {
static int listen_once(int mine) {
static int passes(siginfo_t *found) {
static int serves(uint64_t index) {
static int struck(void) {
static int take(siginfo_t *found) {
static long fork_stand_in(struct line *line) {
static long probe(const long *unused) { return (void)unused, open("/", O_PATH); }
static siginfo_t *news;  // room for host_hear
static sigset_t held;
static size_t shared_size(void) { return sizeof *shared + lines * sizeof *shared->lines; }
static struct child {
static struct line *line_at(uint64_t index) {
static struct shared *needed_memory(long *name) {
static struct shared *new_memory(long *name) {
static struct shared {
static uint64_t blocked, ignored;
static uint64_t lines = 1;
static void *end_when_told(void *unused) {
static void *serve(void *argument) {
static void *watch(void *signals) {
static void await(sem_t *event) {
static void await_lines(struct shared *fresh, int end) {
static void call(struct line *line) {
static void catch_up(void) {
static void check_space(void) {
static void forget(struct child *child) {
static void fork_child(struct line *line) {
static void give_up(void) {
static void hold_signals(void) {
static void interrupt(int signal, siginfo_t *info, void *context) {
static void move_in(struct shared *fresh) {
static void note_descriptors(void) {
static void serve_all(void) {
static void serve_all(void);
static void settle(void) {
static void stand_in_main(void) {
static void start_thread(void *(*work)(void *), void *argument) {
struct line {
uint32_t host_cpuid(uint32_t leaf, uint32_t subleaf, uint8_t part) {
uint64_t host_inherited(uint8_t ignoring) { return ignoring ? ignored : blocked; }
uint64_t host_lines(void) { return lines; }
uint64_t host_raised(uint64_t index) { return line_at(index)->raised; }
uint64_t host_result(uint64_t index) {
uint64_t host_room_address(uint64_t index, uint64_t arg) {
uint8_t host_answered(uint64_t index, uint32_t microseconds) {
uint8_t host_fork_runner(uint64_t index) {
uint8_t host_renewed(uint64_t frame, lean_obj_arg page) {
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
}
}
}
}
}
} *children;
} *shared;
} __attribute__((aligned(4096)));

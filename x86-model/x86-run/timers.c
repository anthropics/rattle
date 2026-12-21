





    *result = create(a[0], (struct sigevent *)a[1], (int *)a[2]);
    *result = perform(number, a) < 0 ? -EINVAL : timers[a[0]].overrun;
    *result = perform(number, a);
    asked.signal = event.sigev_signo;
    event.sigev_signo = SIGSTKFLT;
    for (unsigned id = 0; id < count; id++) syscall(SYS_timer_delete, id), timers[id].signal = 0;
    if ((*result = perform(number, a)) == 0) timers[withdrawn = a[0]].overrun = 0;
    if (asked.thread > 0) event.sigev_notify = SIGEV_SIGNAL;
    if (event.sigev_notify == SIGEV_THREAD_ID) asked.thread = event._sigev_un._tid;
    return 0;
    return 1;
    return 1;
    return 1;
    return 1;
  ((long *)found)[15] = timers[found->si_timerid].thread;
  *found = (siginfo_t){.si_code = SI_TIMER};
  case BECOME:
  case SYS_alarm:
  case SYS_getitimer:
  case SYS_setitimer:
  case SYS_timer_create:
  case SYS_timer_delete:
  case SYS_timer_getoverrun:
  case SYS_timer_gettime:
  case SYS_timer_settime:
  default: return 0;
  found->si_signo = timers[found->si_timerid].signal;
  found->si_timerid = withdrawn;
  if ((unsigned)found->si_timerid >= count) return 0;
  if (answer == NULL) return -EFAULT;
  if (clock < 0) clock |= ~7;  // it names a process or thread, taken to be the caller
  if (clock == CLOCK_REALTIME_ALARM || clock == CLOCK_BOOTTIME_ALARM) return -EPERM;
  if (count <= id) timers = realloc(timers, (count = id + 1) * sizeof *timers);
  if (event.sigev_signo > 0 && event.sigev_signo <= 64) {
  if (syscall(SYS_timer_create, clock, given ? &event : NULL, &id) != 0) return -errno;
  if (timer < count) timers[timer].overrun = overrun;
  if (withdrawn < 0) return 0;
  int signal, thread, overrun;
  must(timers != NULL, "realloc");
  return 0;
  return 1;
  return found->si_signo != 0;  // not for the next program
  struct sigevent event = given ? *given : (struct sigevent){0};
  struct timer asked = {SIGALRM, 0, 0};
  switch (number) {
  timers[*answer = id] = asked;
  unsigned id;
  withdrawn = -1;
  }
  }
#define _GNU_SOURCE
#include "confine.h"
#include "timers.h"
#include <errno.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
// Copyright 2026 Anthropic PBC
// Every timer sends the runner a signal that is harmless to it.
// Keeps the guest's timers as timers of the runner.
// Linux numbers the timers of a process in order.
// SPDX-License-Identifier: Apache-2.0
int describe_timer(siginfo_t *found) {
int keep_time(long number, const long *a, long *result) {
int withdrawn_timer(siginfo_t *found) {
static int withdrawn = -1;
static long create(int clock, const struct sigevent *given, int *answer) {
static struct timer {
static unsigned count;
void note_overrun(unsigned timer, int overrun) {
}
}
}
}
}
} *timers;

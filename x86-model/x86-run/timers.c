// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Keeps the guest's timers as timers of the runner.
#define _GNU_SOURCE
#include "timers.h"
#include "confine.h"
#include <errno.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

// Linux numbers the timers of a process in order.
static struct timer {
  int signal, thread, overrun;
} *timers;
static unsigned count;
static int withdrawn = -1;

// Every timer sends the runner a signal that is harmless to it.
static long create(int clock, const struct sigevent *given, int *answer) {
  struct timer asked = {SIGALRM, 0, 0};
  struct sigevent event = given ? *given : (struct sigevent){0};
  unsigned id;
  if (answer == NULL) return -EFAULT;
  if (clock == CLOCK_REALTIME_ALARM || clock == CLOCK_BOOTTIME_ALARM) return -EPERM;
  if (event.sigev_signo > 0 && event.sigev_signo <= 64) {
    asked.signal = event.sigev_signo;
    if (event.sigev_notify == SIGEV_THREAD_ID) asked.thread = event._sigev_un._tid;
    if (asked.thread > 0) event.sigev_notify = SIGEV_SIGNAL;
    event.sigev_signo = SIGSTKFLT;
  }
  if (clock < 0) clock |= ~7;  // it names a process or thread, taken to be the caller
  if (syscall(SYS_timer_create, clock, given ? &event : NULL, &id) != 0) return -errno;
  if (count <= id) timers = realloc(timers, (count = id + 1) * sizeof *timers);
  must(timers != NULL, "realloc");
  timers[*answer = id] = asked;
  return 0;
}

int keep_time(long number, const long *a, long *result) {
  switch (number) {

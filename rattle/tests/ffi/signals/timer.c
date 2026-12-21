// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <signal.h>
#include <sys/time.h>

static volatile sig_atomic_t ticks;

static void on_tick(int number) {
  volatile char filler[4096];
  for (unsigned i = 0; i < sizeof filler; i++) filler[i] = (char)number;

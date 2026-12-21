// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The guest's timers belong to the runner.
#include <signal.h>

// Makes the call if it is about timers. An error is negative.
int keep_time(long number, const long *args, long *result);

// Turns the signal of a timer into the one the guest asked for. The last word of the 128 bytes

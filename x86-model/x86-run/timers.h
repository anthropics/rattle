



#include <signal.h>
// A signal numbered zero for the timer that was just set or deleted, if any.
// Copyright 2026 Anthropic PBC
// is the number of the guest's thread, or zero.
// Makes the call if it is about timers. An error is negative.
// SPDX-License-Identifier: Apache-2.0
// The guest took a signal with this count.
// The guest's timers belong to the runner.
// Turns the signal of a timer into the one the guest asked for. The last word of the 128 bytes
int describe_timer(siginfo_t *found);
int keep_time(long number, const long *args, long *result);
int withdrawn_timer(siginfo_t *found);
void note_overrun(unsigned timer, int count);

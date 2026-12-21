// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Reports on the state in which a hosted program leaves libc and the machine.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static _Thread_local uint32_t count = 10;

uint32_t count_on_this_thread(void) { return ++count; }

uintptr_t stack_misalignment(void) { return (uintptr_t)__builtin_frame_address(0) % 16; }

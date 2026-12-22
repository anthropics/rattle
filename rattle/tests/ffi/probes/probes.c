







    atexit(say_goodbye);
    page[0] = 1;
    puts("hello");
    return pages == 0 ? 0 : use_stack(pages - 1) + page[0];
    volatile uint8_t page[4096];
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
// Copyright 2026 Anthropic PBC
// Reports on the state in which a hosted program leaves libc and the machine.
// SPDX-License-Identifier: Apache-2.0
static _Thread_local uint32_t count = 10;
static void say_goodbye(void) { puts("goodbye"); }
uint32_t count_on_this_thread(void) { return ++count; }
uint32_t use_stack(uint32_t pages) {
uintptr_t stack_misalignment(void) { return (uintptr_t)__builtin_frame_address(0) % 16; }
void greet(void) {
}
}

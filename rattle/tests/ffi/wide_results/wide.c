









                                                                                                \
                                                                                                \
                                                                                                \
    Bytes##size it;                                                                             \
    Bytes##size wanted = make_##size(3, 0, 0, 0, 0, 1, 5);                                      \
    for (int index = 0; index < size; index++) it.bytes[index] = first + index * step + e;      \
    place.it = make(3, 0, 0, 0, 0, 1, 5);                                                       \
    return it;                                                                                  \
    return memcmp(&place.it, &wanted, size) == 0 && place.after == 99;                          \
    struct { Bytes##size it; volatile uint8_t after; } place = {.after = 99};                   \
  _Bool call_##size(Make##size *make) {                                                         \
  _Bool call_on_new_thread_##size(Make##size *make) { return on_new_thread(run_##size, make); }
  Bytes##size make_##size(uint8_t first, int a, int b, int c, int d, int e, uint64_t step) {    \
  if (pthread_create(&thread, 0, run, argument) || pthread_join(thread, &result)) abort();
  Mixed it = make(1.5);
  pthread_t thread;
  return it.a + it.b + it.c + it.d + it.e;
  return result != 0;
  static void *run_##size(void *make) { return (void *)(uintptr_t)call_##size(make); }          \
  typedef Bytes##size Make##size(uint8_t, int, int, int, int, int, uint64_t);                   \
  typedef struct { uint8_t bytes[size]; } Bytes##size;                                          \
  void *result;
  }                                                                                             \
  }                                                                                             \
#define CASE(size)                                                                              \
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
// `call` has the result written just below a byte that has to stay.
// A call on a thread that C started borrows a stack, and gives it back on the way out.
// Copyright 2026 Anthropic PBC
// Results of 17 to 57 bytes, which Rattle gives back in registers up to 56.
// SPDX-License-Identifier: Apache-2.0
CASE(17)
CASE(21)
CASE(24)
CASE(33)
CASE(40)
CASE(49)
CASE(56)
CASE(57)
double sum_exported(void) { return sum_mixed(exported); }
double sum_mixed(Mixed make(double)) {
Mixed exported(double by);
Mixed mixed(double by) { return (Mixed){by, 2 * by, 3 * by, -4, 5 * by}; }
static _Bool on_new_thread(void *run(void *), void *argument) {
typedef struct { double a; float b, c; int64_t d; double e; } Mixed;
}
}

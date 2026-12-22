




  GROW = SYS_brk,        // a number, that of a mapping of the file, and an offset with a size
  KEEP = SYS_pause,      // how many, one unused, and the numbers: let go of the others
  LET_GO = SYS_munmap,   // numbers, and how many
  NAME = SYS_mmap,       // a number, then the arguments of mmap after the address
  PLACE = SYS_mprotect,  // the old and the new number; gives 1 if it can never be writable
  PUNCH = SYS_mlock,     // a number, an offset and a size: make a hole
  READ = SYS_mremap,     // a number, room and its size
  REPORT = SYS_mincore,  // two unused, the end and the start of room for changes to files
  STORE = SYS_madvise,   // a name, an offset, the guest's page, and room for what it changed
#include <sys/syscall.h>
// After any call: there may be changes to report.
// Answers the request if it is one of these. An error is negative.
// Copyright 2026 Anthropic PBC
// Replaces a pointer to a name and an offset, unless it is null, by the address of those bytes.
// SPDX-License-Identifier: Apache-2.0
// The call may cut pages off a mapped file, so it must not run beside these functions.
// The files that the guest has mapped. Callers take turns.
// The guest's own calls with these numbers are not passed on. A mapping has a negative number
// until it is placed. Bytes of files are given as in put().
enum {
int keep_maps(long number, const long *args, long *result);
int may_shorten(long number, const long *args);
int note_change(long number, const long *args, long result);
void locate(long *place);
};

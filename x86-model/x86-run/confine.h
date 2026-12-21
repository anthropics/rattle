// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the stand-in process may do to the host.
#include <sys/syscall.h>

enum { FAILED = 125 };

// Ends the process with a message and status FAILED, unless ok.
void must(int ok, const char *what);

// Leaves the right to read and lock files, to write in the folder if one is named, and to use
// open descriptors. Of /dev only null, full, zero, random, urandom and shm stay. With net,
// sockets may reach other programs. /proc/self/exe will name the file, and the stack limit is set.
// The guest is told of cpus processors. Call before starting threads.
void confine(const char *folder, const char *file, long stack, int net, int cpus);

// The link in /proc leads to a file in the folder, or to a memfd.
int in_box(const char *link);

// Makes a call. An error is negative.

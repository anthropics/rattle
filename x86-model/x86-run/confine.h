








  BECOME = SYS_execve,      // those, and how many: the change of program outside memory
  CHOOSE = SYS_arch_prctl,  // the path of the caller's next program
  FETCH = SYS_fork,         // a path to run, room for its bytes, their count and an offset
  LIST = SYS_rt_sigreturn,  // room for the descriptors that a new program keeps, and their most
  REAP = SYS_rt_sigaction,  // the handler and flags for SIGCHLD
  SHOW = SYS_vfork,         // the text of a file to open, its size and the flags
#include <sys/syscall.h>
// A signal for a thread of a guest has the thread as its error, and this code for SI_TKILL.
// Copyright 2026 Anthropic PBC
// Ends the process with a message and status FAILED, unless ok.
// Leaves the right to read and lock files, to write in the folder if one is named, and to use
// Makes a call. An error is negative.
// Makes or refuses one of these, or a call that Signature.external lists.
// open descriptors. Of /dev only null, full, zero, random, urandom and shm stay. With net,
// sockets may reach other programs. /proc/self/exe will name the file, and the stack limit is set.
// SPDX-License-Identifier: Apache-2.0
// The guest is told of cpus processors. Call before starting threads.
// The guest's own calls with these numbers are not passed on.
// The link in /proc leads to a file in the folder, or to a memfd.
// What the stand-in process may do to the host.
// Works in a thread with a copy of the descriptors, so that the guest's numbers stay free.
enum {
enum { AIMED = -8 };
enum { FAILED = 125 };
int in_box(const char *link);
long answer(long number, const long *args);
long apart(long (*work)(const long *), const long *args);
long perform(long number, const long *args);
void confine(const char *folder, const char *file, long stack, int net, int cpus);
void must(int ok, const char *what);
};

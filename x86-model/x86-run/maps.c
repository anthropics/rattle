// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Maps in the stand-in the files that the guest maps, and finds changes by comparing copies.
#define _GNU_SOURCE
#include "maps.h"
#include "confine.h"
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/param.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/uio.h>
#include <unistd.h>

enum { PAGE = 4096 };

// A mapping like the guest's, which keeps the file, and a copy of what the guest last had.
static struct view {
  struct view *older;
  struct stat file;
  long number, name, offset, bytes;
  char *now, *told;
  int shared, writable, boxed, gone, stale;
  long held;  // the bytes of pages that the file reaches, as told
} *views;

static int same(const struct view *v, const struct stat *file) {
  return v->file.st_dev == file->st_dev && v->file.st_ino == file->st_ino;
}

static struct view *numbered(long number) {
  struct view *v = views;
  while (v->gone || v->number != number) v = v->older;
  return v;
}

// Shared zeros, also from /dev/zero, count as a file on device 0.
static long name(const long *a) {
  static long names;
  enum { ABOVE_4G = 0x80, HUGE_SIZES = 31 << MAP_HUGE_SHIFT };
  enum { VALID = MAP_SHARED_VALIDATE | MAP_FIXED | MAP_ANONYMOUS | MAP_32BIT | ABOVE_4G
                 | MAP_GROWSDOWN | MAP_DENYWRITE | MAP_EXECUTABLE | MAP_LOCKED | MAP_NORESERVE
                 | MAP_POPULATE | MAP_NONBLOCK | MAP_STACK | MAP_HUGETLB | MAP_SYNC | HUGE_SIZES };
  if ((a[3] & MAP_TYPE) == MAP_SHARED_VALIDATE && a[3] & ~VALID) return -EOPNOTSUPP;
  long kind = a[3] & (MAP_TYPE | MAP_NORESERVE | MAP_ANONYMOUS | MAP_SYNC);
  long bytes = roundup(a[1], PAGE), offset = kind & MAP_ANONYMOUS ? 0 : a[5];
  long now = perform(SYS_mmap, (long[6]){0, a[1], a[2], kind, a[4], a[5]});
  if (now < 0) return now;
  char *told = calloc(bytes, 1);
  if (told == NULL) return munmap((char *)now, bytes), -ENOMEM;
  struct view *v = malloc(sizeof *v);
  *v = (struct view){views, {0}, a[0], ++names, offset, bytes, (char *)now, told,
                     .shared = kind & MAP_SHARED};
  struct stat zeros = {.st_ino = names, .st_mode = S_IFREG, .st_size = bytes};
  if (kind & MAP_ANONYMOUS) v->file = zeros, v->held = bytes;
  else must(fstat(a[4], &v->file) == 0, "mapping a file");
  char link[40];
  sprintf(link, "/proc/thread-self/fd/%d", (int)a[4]);
  v->boxed = in_box(link);
  v->writable = v->shared && mprotect(v->now, bytes, PROT_READ | PROT_WRITE) == 0;
  if (!v->writable) mprotect(v->now, bytes, PROT_READ);
  else if (S_ISCHR(v->file.st_mode) && v->file.st_rdev == makedev(1, 5)) v->file = zeros;
  for (struct view *w = views; w; w = w->older)
    if (S_ISREG(v->file.st_mode) && same(w, &v->file))
      v->name = w->name, w->stale |= w->file.st_size != v->file.st_size, w->file = v->file;
  views = v;
  return v->name;
}

// More of the file of `old`. It is empty if there is no room, as the guest may get none either.
static void grow(long number, const struct view *old, long offset, long bytes) {
  long skip = offset - old->offset, keep = MREMAP_MAYMOVE | MREMAP_DONTUNMAP;
  long copy = perform(SYS_mremap, (long[6]){(long)old->now, PAGE, PAGE, keep});
  must(copy > 0, "growing a mapping");
  long now = perform(SYS_mremap, (long[6]){copy, PAGE, skip + bytes, MREMAP_MAYMOVE});
  if (now < 0) now = copy, skip = PAGE, bytes = 0;
  munmap((char *)now, skip);
  struct view *v = malloc(sizeof *v);
  *v = (struct view){views, old->file, number, old->name, offset, bytes, (char *)now + skip,
                     calloc(bytes, 1), old->shared, old->writable, .boxed = old->boxed};
  views = v;
}

static int placed_shared(const struct view *v) { return v->shared && v->number >= 0; }

static int shows(const struct view *v, long name, long offset, long bytes) {
  return v->name == name && placed_shared(v) && v->offset <= offset
         && offset + bytes <= v->offset + v->bytes;
}

void locate(long *place) {
  const long *a = (long *)*place;
  struct view *v = a ? views : NULL;
  while (v && !shows(v, a[0], a[1], 4)) v = v->older;
  *place = v ? (long)v->now + a[1] - v->offset : 0;
}

static int covered(const struct view *v) {
  for (struct view *w = views; w; w = w->older)
    if (w != v && shows(w, v->name, v->offset, v->bytes)) return 1;
  return 0;
}

// A shared mapping gets the pages that the guest already has.
static long place(struct view *v, long number) {
  for (struct view *w = views; w && v->shared; w = w->older)
    for (long at = 0; at < v->bytes; at += PAGE) {
      if (!shows(w, v->name, v->offset + at, PAGE)) continue;
      char *had = w->told + v->offset + at - w->offset;
      if (memcmp(v->told + at, had, PAGE) != 0) memcpy(v->told + at, had, PAGE);
    }
  v->number = number;
  return v->shared && !v->writable;
}

// The guest keeps the pages of a shared mapping for as long as the name is in use.
static void let_go(struct view *old) {
  long name = old->name, used = 0;
  old->gone = 1;
  for (struct view *v = views; v; v = v->older) used |= v->name == name && !v->gone;
  for (struct view **link = &views, *v; (v = *link);) {
    if (v->name != name || !v->gone || (used && placed_shared(v) && !covered(v))) link = &v->older;
    else *link = v->older, munmap(v->now, v->bytes), free(v->told), free(v);
  }
}

static void keep(const long *numbers, long count) {
  for (struct view *v = views; v;) {
    int kept = v->gone;
    for (long i = 0; i < count; i++) kept |= v->number == numbers[i];
    if (kept) v = v->older;
    else let_go(v), v = views;
  }
}

// The length of the rest, the name, and an offset with bytes or a new size with none.
static char *put(char *out, long name, long offset, const char *bytes, long count) {
  out = mempcpy(out, (long[3]){16 + count, name, offset}, 24);
  return mempcpy(out, bytes, count);
}

// Puts the part of the page that differs from what was told. Shared mappings are told as one.
static char *tell(char *out, struct view *v, long at, const char *page) {
  char *told = v->told + at;

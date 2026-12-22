




























                     .shared = kind & MAP_SHARED};
                     calloc(bytes, 1), old->shared, old->writable, .boxed = old->boxed};
                 | MAP_GROWSDOWN | MAP_DENYWRITE | MAP_EXECUTABLE | MAP_LOCKED | MAP_NORESERVE
                 | MAP_POPULATE | MAP_NONBLOCK | MAP_STACK | MAP_HUGETLB | MAP_SYNC | HUGE_SIZES };
         && offset + bytes <= v->offset + v->bytes;
        && (!w || v->writable)) w = v;
        || memcmp(part, v->told + at, count) != 0) return 1;
      char *had = w->told + v->offset + at - w->offset;
      if (!shows(w, v->name, v->offset + at, PAGE)) continue;
      if (memcmp(v->now + at, v->told + at, PAGE) != 0) out = tell(out, v, at, v->now + at);
      if (memcmp(v->told + at, had, PAGE) != 0) memcpy(v->told + at, had, PAGE);
      if (out >= full) return out;
      measure(v), v->stale |= differs(v);
      memcpy(w->told + offset - w->offset, told + low, count);
      v->name = w->name, w->stale |= w->file.st_size != v->file.st_size, w->file = v->file;
    any |= v->stale && v->number >= 0;
    else *link = v->older, munmap(v->now, v->bytes), free(v->told), free(v);
    else let_go(v), v = views;
    for (long at = 0; at < held; at += PAGE) {
    for (long at = 0; at < v->bytes; at += PAGE) {
    for (long i = 0; i < count; i++) kept |= v->number == numbers[i];
    if (!v->stale || v->number < 0) continue;
    if (found && same(v, &file)) v->stale = 1, v->file = file;
    if (held < v->held) out = put(out, v->name, size, "", 0), v->held = held;
    if (held > v->held) out = put(out, v->name, size, "", 0), v->held = held;
    if (kept) v = v->older;
    if (looks && watched && !v->stale && !(foreign(v) && number == SYS_clock_gettime))
    if (page[i] != w->told[at + i]) w->now[at + i] = page[i];
    if (process_vm_readv(getpid(), &to, 1, &from, 1, 0) != count
    if (S_ISREG(v->file.st_mode) && same(w, &v->file))
    if (shows(v, name, offset, PAGE) && offset < MIN(v->offset + v->held, v->file.st_size)
    if (v->name != name || !v->gone || (used && placed_shared(v) && !covered(v))) link = &v->older;
    if (w != v && shows(w, v->name, offset, count))
    if (w != v && shows(w, v->name, v->offset, v->bytes)) return 1;
    if (w->name == v->name) w->stale = 1, w->file.st_size = v->offset + held;
    int kept = v->gone;
    int watched = (v->shared || v->boxed) && v->number >= 0 && S_ISREG(v->file.st_mode);
    long size = v->file.st_size, held = extent(v);
    measure(v);
    return fstat(a[0], file) == 0;
    struct iovec to = {part, count}, from = {v->now + at, count};
    v->stale = 0;
    }
    }
  *place = v ? (long)v->now + a[1] - v->offset : 0;
  *result = 0;
  *v = (struct view){views, old->file, number, old->name, offset, bytes, (char *)now + skip,
  *v = (struct view){views, {0}, a[0], ++names, offset, bytes, (char *)now, told,
  case SYS_ftruncate: case SYS_fallocate: return mapped(a[0], (long)"");
  case SYS_open: case SYS_creat: case SYS_openat: case SYS_openat2: return fstat(result, file) == 0;
  case SYS_openat: case SYS_openat2: return mapped(a[0], a[1]);
  case SYS_sendfile: case SYS_ftruncate: case SYS_fallocate: case SYS_ioctl:
  case SYS_splice: case SYS_copy_file_range: return fstat(a[2], file) == 0;
  case SYS_truncate: case SYS_open: case SYS_creat: return mapped(AT_FDCWD, a[0]);
  case SYS_truncate: return result == 0 && stat((char *)a[0], file) == 0;
  case SYS_write: case SYS_pwrite64: case SYS_writev: case SYS_pwritev: case SYS_pwritev2:
  char *now, *told;
  char *told = calloc(bytes, 1);
  char *told = v->told + at;
  char link[40];
  const long *a = (long *)*place;
  default: return 0;
  default: return 0;
  else if (number == GROW) grow(a[0], numbered(a[1]), ((long *)a[2])[0], ((long *)a[2])[1]);
  else if (number == KEEP) keep((long *)a[2], a[0]);
  else if (number == LET_GO) for (long i = 0; i < a[1]; i++) let_go(numbered(((long *)a[0])[i]));
  else if (number == PLACE && a[1] < 0) let_go(numbered(a[0]));
  else if (number == PLACE) *result = place(numbered(a[0]), a[1]);
  else if (number == PUNCH) *result = punch(numbered(a[0]), a[1], a[2]);
  else if (number == READ) *result = read_for(numbered(a[0]), (char *)a[1], a[2]);
  else if (number == REPORT) *result = (long)report((char *)a[2] - 2 * PAGE, (char *)a[3]) - a[3];
  else if (number == STORE) *result = store(a[0], a[1], (char *)a[2], (char *)a[3]);
  else if (S_ISCHR(v->file.st_mode) && v->file.st_rdev == makedev(1, 5)) v->file = zeros;
  else must(fstat(a[4], &v->file) == 0, "mapping a file");
  else return 0;
  enum { ABOVE_4G = 0x80, HUGE_SIZES = 31 << MAP_HUGE_SHIFT };
  enum { VALID = MAP_SHARED_VALIDATE | MAP_FIXED | MAP_ANONYMOUS | MAP_32BIT | ABOVE_4G
  for (long at = 0, count; (count = MIN(extent(v) - at, (long)sizeof part)) > 0; at += count) {
  for (long i = 0; i < PAGE; i++)
  for (struct view **link = &views, *v; (v = *link);) {
  for (struct view *v = views; v && out < full; v = v->older) {
  for (struct view *v = views; v; v = v->older)
  for (struct view *v = views; v; v = v->older) used |= v->name == name && !v->gone;
  for (struct view *v = views; v; v = v->older) v->stale |= v->name == name && v != w;
  for (struct view *v = views; v; v = v->older) {
  for (struct view *v = views; v;) {
  for (struct view *w = views; w && held != old; w = w->older)
  for (struct view *w = views; w && v->shared; w = w->older)
  for (struct view *w = views; w; w = w->older)
  for (struct view *w = views; w; w = w->older)
  for (struct view *w = views; w; w = w->older)
  for (struct view *w = views; w; w = w->older) w->stale |= w->name == v->name;
  if (!v->writable) mprotect(v->now, bytes, PROT_READ);
  if (!w || memcmp(page, w->told + at, PAGE) == 0 || !reaches(w, at)) return 0;
  if (!w->writable) return -EACCES;
  if ((a[3] & MAP_TYPE) == MAP_SHARED_VALIDATE && a[3] & ~VALID) return -EOPNOTSUPP;
  if (foreign(v)) return memcmp(v->now, v->told, extent(v)) != 0;
  if (kind & MAP_ANONYMOUS) v->file = zeros, v->held = bytes;
  if (now < 0) now = copy, skip = PAGE, bytes = 0;
  if (now < 0) return now;
  if (number == NAME) *result = name(a);
  if (told == NULL) return munmap((char *)now, bytes), -ENOMEM;
  int found = views && target(number, a, result, &file) && S_ISREG(file.st_mode), any = 0;
  int looks = number != READ && number != STORE && number != REPORT;
  int shared, writable, boxed, gone, stale;
  long at = w ? offset - w->offset : 0;
  long bytes = roundup(a[1], PAGE), offset = kind & MAP_ANONYMOUS ? 0 : a[5];
  long copy = perform(SYS_mremap, (long[6]){(long)old->now, PAGE, PAGE, keep});
  long count = MAX(0, MIN(room, extent(v) - v->held));
  long held;  // the bytes of pages that the file reaches, as told
  long kind = a[3] & (MAP_TYPE | MAP_NORESERVE | MAP_ANONYMOUS | MAP_SYNC);
  long low = 0, high = PAGE - 1;
  long name = old->name, used = 0;
  long now = perform(SYS_mmap, (long[6]){0, a[1], a[2], kind, a[4], a[5]});
  long now = perform(SYS_mremap, (long[6]){copy, PAGE, skip + bytes, MREMAP_MAYMOVE});
  long number, name, offset, bytes;
  long offset = v->offset + at + low, count = high + 1 - low;
  long old = extent(v), held = old;
  long skip = offset - old->offset, keep = MREMAP_MAYMOVE | MREMAP_DONTUNMAP;
  measure(v);
  memcpy(told + low, page + low, count);
  memcpy(v->told + v->held, memcpy(out, v->now + v->held, count), count);
  munmap((char *)now, skip);
  must(copy > 0, "growing a mapping");
  must(v->bytes && v->told, "growing a mapping");
  old->gone = 1;
  out = mempcpy(out, (long[3]){16 + count, name, offset}, 24);
  return 0;
  return 0;
  return 1;
  return any;
  return count;
  return madvise(v->now + at, PAGE, MADV_POPULATE_READ) == 0 || errno != EFAULT;
  return madvise(v->now + offset - v->offset, bytes, MADV_REMOVE) ? -errno : 0;
  return MAX(0, MIN(roundup(v->file.st_size, PAGE) - v->offset, v->bytes));
  return mempcpy(out, bytes, count);
  return out;
  return put(out, v->name, offset, told + low, count);
  return tell(out, w, at, page) - out;
  return v != NULL;
  return v->file.st_dev == file->st_dev && v->file.st_ino == file->st_ino;
  return v->name == name && placed_shared(v) && v->offset <= offset
  return v->name;
  return v->shared && !v->writable;
  return v;
  sprintf(link, "/proc/thread-self/fd/%d", (int)a[4]);
  static char part[64 * PAGE];
  static long names;
  struct stat file;
  struct stat file;
  struct stat file;
  struct stat zeros = {.st_ino = names, .st_mode = S_IFREG, .st_size = bytes};
  struct view *older;
  struct view *v = a ? views : NULL;
  struct view *v = fstatat(folder, (char *)path, &file, AT_EMPTY_PATH) == 0 ? views : NULL;
  struct view *v = malloc(sizeof *v);
  struct view *v = malloc(sizeof *v);
  struct view *v = views;
  struct view *w = NULL;
  switch (number) {
  switch (number) {
  v->boxed = in_box(link);
  v->held += count;
  v->number = number;
  v->writable = v->shared && mprotect(v->now, bytes, PROT_READ | PROT_WRITE) == 0;
  views = v;
  views = v;
  while (held < v->bytes && reaches(v, held)) held += PAGE;
  while (held > 0 && !reaches(v, held - PAGE)) held -= PAGE;
  while (low < high && page[high] == told[high]) high--;
  while (low < high && page[low] == told[low]) low++;
  while (v && !same(v, &file)) v = v->older;
  while (v && !shows(v, a[0], a[1], 4)) v = v->older;
  while (v->gone || v->number != number) v = v->older;
  }
  }
  }
  }
  }
  }
  }
#define _GNU_SOURCE
#include "confine.h"
#include "maps.h"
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
// A mapping like the guest's, which keeps the file, and a copy of what the guest last had.
// A shared mapping gets the pages that the guest already has.
// Another process may have resized the file.
// Copies first, so that a file which a guest shrinks meanwhile counts as changed, without a fault.
// Copyright 2026 Anthropic PBC
// Maps in the stand-in the files that the guest maps, and finds changes by comparing copies.
// More of the file of `old`. It is empty if there is no room, as the guest may get none either.
// No guest can change it, and it may be large.
// Other mappings learn of it from the next report.
// Puts the part of the page that differs from what was told. Shared mappings are told as one.
// Shared zeros, also from /dev/zero, count as a file on device 0.
// SPDX-License-Identifier: Apache-2.0
// The file that a call may have changed.
// The guest keeps the pages of a shared mapping for as long as the name is in use.
// The last page may hold bytes past the end of the file.
// The length of the rest, the name, and an offset with bytes or a new size with none.
enum { PAGE = 4096 };
int keep_maps(long number, const long *a, long *result) {
int may_shorten(long number, const long *a) {
int note_change(long number, const long *a, long result) {
static char *put(char *out, long name, long offset, const char *bytes, long count) {
static char *report(char *full, char *out) {
static char *tell(char *out, struct view *v, long at, const char *page) {
static int covered(const struct view *v) {
static int differs(const struct view *v) {
static int foreign(const struct view *v) { return !v->boxed && !v->writable; }
static int mapped(int folder, long path) {
static int placed_shared(const struct view *v) { return v->shared && v->number >= 0; }
static int reaches(const struct view *v, long at) {
static int same(const struct view *v, const struct stat *file) {
static int shows(const struct view *v, long name, long offset, long bytes) {
static int target(long number, const long *a, long result, struct stat *file) {
static long extent(const struct view *v) {
static long name(const long *a) {
static long place(struct view *v, long number) {
static long punch(const struct view *v, long offset, long bytes) {
static long read_for(struct view *v, char *out, long room) {
static long store(long name, long offset, const char *page, char *out) {
static struct view *numbered(long number) {
static struct view {
static void grow(long number, const struct view *old, long offset, long bytes) {
static void keep(const long *numbers, long count) {
static void let_go(struct view *old) {
static void measure(struct view *v) {
void locate(long *place) {
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
} *views;

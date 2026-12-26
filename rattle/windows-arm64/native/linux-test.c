// Checks linux.c by itself: `clang -O1 linux.c linux-test.c`, then run it in an
// empty directory with the arguments `one` and `twö`.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t i64;
#define CALL(name) i64 rattle_sys_##name(i64, i64, i64, i64, i64, i64)
CALL(openat); CALL(close); CALL(read); CALL(write); CALL(pread64); CALL(pwrite64); CALL(readv); CALL(lseek);
CALL(ftruncate); CALL(fstat); CALL(newfstatat); CALL(statx); CALL(mkdirat); CALL(unlinkat); CALL(renameat2);
CALL(getdents64); CALL(getcwd); CALL(chdir); CALL(dup); CALL(clock_gettime); CALL(clock_nanosleep);
CALL(getrandom); CALL(sched_getaffinity); CALL(ioctl_tcgets); CALL(fsync); CALL(flock);
void *rattle_map_pages(uint64_t);
void rattle_unmap_pages(void *, uint64_t);
_Bool rattle_spawn(void (*)(void *), void *, uint64_t);
void rattle_wait(void *, uint32_t, uint32_t, uint64_t);
void rattle_wake(void *, uint32_t);
extern i64 rattle_input_bounds[6];

static int failures;
#define SAME(left, right) do { i64 a = (i64)(left), b = (i64)(right); if (a != b && failures++ < 20) \
    printf("line %d: %s is %lld, not %lld\n", __LINE__, #left, (long long)a, (long long)b); } while (0)
#define P(text) ((i64)(text))
enum { HERE = -100, CREATE = 0100, NEW = 0200, EMPTY = 01000, APPEND = 02000, DIR = 0200000 };

static i64 make(const char *name, i64 flags) { return rattle_sys_openat(HERE, P(name), flags, 0666, 0, 0); }

static void check_files(void) {
    char bytes[64] = {0};
    i64 file = make("a.txt", 2 | CREATE | EMPTY);
    SAME(file, 3);
    SAME(rattle_sys_write(file, P("hello world"), 11, 0, 0, 0), 11);
    SAME(rattle_sys_pwrite64(file, P("J"), 1, 0, 0, 0), 1);
    SAME(rattle_sys_pread64(file, P(bytes), 5, 6, 0, 0), 5);
    SAME(memcmp(bytes, "world", 5), 0);
    // Positioned calls leave the position at the end.
    SAME(rattle_sys_read(file, P(bytes), 5, 0, 0, 0), 0);
    SAME(rattle_sys_lseek(file, 0, 1, 0, 0, 0), 11);
    SAME(rattle_sys_lseek(file, -11, 2, 0, 0, 0), 0);
    SAME(rattle_sys_lseek(file, -1, 0, 0, 0, 0), -22);
    i64 twin = rattle_sys_dup(file, 0, 0, 0, 0, 0);
    SAME(twin, 4);
    i64 parts[] = {P(bytes), 2, P(bytes + 10), 0, P(bytes + 20), 20};
    SAME(rattle_sys_readv(twin, P(parts), 3, 0, 0, 0), 11);
    SAME(memcmp(bytes, "Je", 2) | memcmp(bytes + 20, "llo world", 9), 0);
    SAME(rattle_sys_lseek(file, 0, 1, 0, 0, 0), 11);
    SAME(rattle_sys_ftruncate(file, 4, 0, 0, 0, 0), 0);
    SAME(rattle_sys_fsync(file, 0, 0, 0, 0, 0), 0);
    SAME(rattle_sys_flock(file, 2, 0, 0, 0, 0), 0);
    SAME(rattle_sys_flock(file, 8, 0, 0, 0, 0), 0);
    int64_t status[18];
    SAME(rattle_sys_fstat(file, P(status), 0, 0, 0, 0), 0);
    SAME(status[6], 4);
    SAME(status[3] & 0170000, 0100000);
    struct { i64 seconds, rest; } now;
    SAME(rattle_sys_clock_gettime(0, P(&now), 0, 0, 0, 0), 0);
    SAME(llabs(now.seconds - status[11]) <= 5, 1);
    SAME(rattle_sys_ioctl_tcgets(file, 0, 0, 0, 0, 0), -25);
    SAME(rattle_sys_close(file, 0, 0, 0, 0, 0), 0);
    SAME(rattle_sys_close(file, 0, 0, 0, 0, 0), -9);
    SAME(rattle_sys_pread64(twin, P(bytes), 9, 0, 0, 0), 4);
    SAME(rattle_sys_close(twin, 0, 0, 0, 0, 0), 0);

    file = make("a.txt", 1 | APPEND);
    SAME(rattle_sys_write(file, P("!!"), 2, 0, 0, 0), 2);
    SAME(rattle_sys_write(file, P("?"), 1, 0, 0, 0), 1);
    SAME(rattle_sys_read(file, P(bytes), 1, 0, 0, 0), -9);
    rattle_sys_close(file, 0, 0, 0, 0, 0);
    file = make("a.txt", 0);
    SAME(rattle_sys_read(file, P(bytes), 60, 0, 0, 0), 7);
    SAME(memcmp(bytes, "Jell!!?", 7), 0);
    SAME(rattle_sys_write(file, P("x"), 1, 0, 0, 0), -9);
    rattle_sys_close(file, 0, 0, 0, 0, 0);
    SAME(make("a.txt", 1 | CREATE | NEW), -17);
    SAME(make("none.txt", 0), -2);
    SAME(make("a.txt/b", 0), -20);
    SAME(make("", 0), -2);
    SAME(make("\xff", 0), -84);
    SAME(make("a.txt", DIR), -20);
}

static void check_directories(void) {
    SAME(rattle_sys_mkdirat(HERE, P("d"), 0777, 0, 0, 0), 0);
    SAME(rattle_sys_mkdirat(HERE, P("d"), 0777, 0, 0, 0), -17);
    SAME(rattle_sys_mkdirat(HERE, P("no/d"), 0777, 0, 0, 0), -2);
    i64 d = make("d", DIR), byte;
    SAME(rattle_sys_read(d, P(&byte), 1, 0, 0, 0), -21);
    for (int i = 0; i < 700; i++) {
        char name[40];
        snprintf(name, sizeof name, "\xc3\xb6 file %d", i);
        i64 it = rattle_sys_openat(d, P(name), 1 | CREATE, 0666, 0, 0);
        if (it < 0) SAME(it, 0);
        rattle_sys_close(it, 0, 0, 0, 0, 0);
    }
    for (int round = 0; round < 2; round++) {
        int names = 0, dots = 0, files = 0;
        char buffer[1000];
        i64 got;
        while ((got = rattle_sys_getdents64(d, P(buffer), sizeof buffer, 0, 0, 0)) > 0)
            for (i64 at = 0; at < got; at += *(uint16_t *)(buffer + at + 16)) {
                names += !strncmp(buffer + at + 19, "\xc3\xb6 file ", 8);
                files += buffer[at + 18] == 8;
                dots += buffer[at + 19] == '.' && buffer[at + 18] == 4;
            }
        SAME(got, 0);
        SAME(names, 700);
        SAME(files, 700);
        SAME(dots, 2);
        SAME(rattle_sys_lseek(d, 0, 0, 0, 0, 0), 0);
    }
    rattle_sys_close(d, 0, 0, 0, 0, 0);
    SAME(make("d", 1), -21);
    SAME(rattle_sys_unlinkat(HERE, P("d"), 0, 0, 0, 0), -21);
    SAME(rattle_sys_unlinkat(HERE, P("d"), 0x200, 0, 0, 0), -39);
    // Renaming replaces a file, even one that is open.
    i64 open = make("a.txt", 0);
    SAME(rattle_sys_renameat2(HERE, P("d/\xc3\xb6 file 1"), HERE, P("a.txt"), 1, 0), -17);
    SAME(rattle_sys_renameat2(HERE, P("a.txt"), HERE, P("d/\xc3\xb6 file 1"), 0, 0), 0);
    rattle_sys_close(open, 0, 0, 0, 0, 0);
    int64_t status[18];
    SAME(rattle_sys_newfstatat(HERE, P("a.txt"), P(status), 0, 0, 0), -2);
    SAME(rattle_sys_newfstatat(HERE, P("d/\xc3\xb6 file 1"), P(status), 0, 0, 0), 0);
    SAME(status[6], 7);
    char wide[256];
    SAME(rattle_sys_statx(HERE, P("d"), 0, 0xfff, P(wide), 0), 0);
    SAME(*(uint16_t *)(wide + 28) & 0170000, 0040000);

    char here[2000], back[2000];
    i64 length = rattle_sys_getcwd(P(here), sizeof here, 0, 0, 0, 0);
    SAME(length, strlen(here) + 1);
    SAME(here[0], '/');
    SAME(rattle_sys_getcwd(P(here), 3, 0, 0, 0, 0), -34);
    SAME(rattle_sys_chdir(P("d"), 0, 0, 0, 0, 0), 0);
    SAME(rattle_sys_chdir(P(here), 0, 0, 0, 0, 0), 0);
    rattle_sys_getcwd(P(back), sizeof back, 0, 0, 0, 0);
    SAME(strcmp(here, back), 0);
    for (int i = 0; i < 700; i++) {
        char name[2100];
        snprintf(name, sizeof name, "%s/d/\xc3\xb6 file %d", i % 2 ? here : ".", i);
        SAME(rattle_sys_unlinkat(HERE, P(name), 0, 0, 0, 0), 0);
    }
    SAME(rattle_sys_unlinkat(HERE, P("d"), 0x200, 0, 0, 0), 0);
    // A path longer than 260 units.
    char part[] = "/a_long_name_that_repeats_a_long_name_that_repeats_a_long_name", deep[1000] = ".";
    for (int i = 0; i < 8; i++) SAME(rattle_sys_mkdirat(HERE, P(strcat(deep, part)), 0777, 0, 0, 0), 0);
    for (int i = 0; i < 8; i++) {
        SAME(rattle_sys_unlinkat(HERE, P(deep), 0x200, 0, 0, 0), 0);
        deep[strlen(deep) - strlen(part)] = 0;
    }
}

static void check_pages(void) {
    for (int round = 0; round < 3; round++) {
        char *at = rattle_map_pages(1 << 20);
        for (int i = 0; i < 1 << 20; i += 4096) SAME(at[i], 0);
        at[0x10000] = 1;
        rattle_unmap_pages(at, 0x10000);
        rattle_unmap_pages(at + 0x80000, 0x80000);
        SAME(at[0x10000], 1);
        rattle_unmap_pages(at + 0x10000, 0x70000);
    }
}

static _Alignas(64) uint32_t turn, done;
static _Thread_local int own = 5;
static void other(void *given) {
    own++;
    for (uint32_t i = 0; i < 1000; i++) {
        uint32_t now;
        while ((now = __atomic_load_n(&turn, __ATOMIC_ACQUIRE)) != 2 * i + 1) rattle_wait(&turn, now, 0, 0);
        __atomic_store_n(&turn, 2 * i + 2, __ATOMIC_RELEASE);
        rattle_wake(&turn, 1);
    }
    __atomic_store_n(&done, own == 6 && given == &turn ? 1 : 2, __ATOMIC_RELEASE);
    rattle_wake(&done, -1);
}
static void check_threads(void) {
    SAME(rattle_spawn(other, &turn, 1 << 20), 1);
    for (uint32_t i = 0; i < 1000; i++) {
        uint32_t now;
        __atomic_store_n(&turn, 2 * i + 1, __ATOMIC_RELEASE);
        rattle_wake(&turn, 1);
        while ((now = __atomic_load_n(&turn, __ATOMIC_ACQUIRE)) != 2 * i + 2) rattle_wait(&turn, now, 0, 0);
    }
    while (!__atomic_load_n(&done, __ATOMIC_ACQUIRE)) rattle_wait(&done, 0, 0, 0);
    SAME(done, 1);
    SAME(own, 5);
    struct { i64 seconds, rest; } before, after, delay = {0, 30000000};
    rattle_sys_clock_gettime(1, P(&before), 0, 0, 0, 0);
    rattle_wait(&done, 1, 1, 30000000);
    SAME(rattle_sys_clock_nanosleep(1, 0, P(&delay), 0, 0, 0), 0);
    rattle_sys_clock_gettime(1, P(&after), 0, 0, 0, 0);
    i64 passed = (after.seconds - before.seconds) * 1000 + (after.rest - before.rest) / 1000000;
    SAME(passed >= 40 && passed < 2000, 1);
}

int rattle_main(void) {
    char *at = (char *)rattle_input_bounds[0], **list = (char **)rattle_input_bounds[3];
    at += strlen(at) + 1;
    SAME(strcmp(at, "one"), 0);
    SAME(strcmp(at + 4, "tw\xc3\xb6"), 0);
    SAME(P(at + 9), rattle_input_bounds[1]);
    SAME(P(list[1]), at);
    SAME(P(list[3]), 0);
    SAME(P(list + 4), rattle_input_bounds[4]);
    SAME(P(list[4]), rattle_input_bounds[1]);
    SAME(((char **)rattle_input_bounds[5])[-1], 0);
    char *last = ((char **)rattle_input_bounds[5])[-2];
    SAME(P(last + strlen(last) + 1), rattle_input_bounds[2]);
    check_files();
    check_directories();
    check_pages();
    check_threads();
    i64 random[2] = {0}, cores = 0;
    SAME(rattle_sys_getrandom(P(random), 13, 0, 0, 0, 0), 13);
    SAME(random[0] != 0, 1);
    SAME(rattle_sys_sched_getaffinity(0, 8, P(&cores), 0, 0, 0), 8);
    SAME(cores != 0, 1);
    SAME(rattle_sys_write(1, P("tw\xc3\xb6\n"), 5, 0, 0, 0), 5);
    printf("%d failures\n", failures);
    fflush(stdout);
    return failures ? 1 : 42;
}

// Invoke the same generated Rattle entry from Windows threads. Only this
// test substitutes a thread number for the usual decimal command-line word.
#define rt_decimal_arg command_line_arg
#define rt_allocate heap_allocate
#define rt_release heap_release
#include "../runtime.c"
#undef rt_decimal_arg
#undef rt_allocate
#undef rt_release

enum { THREADS = 16 };
static HANDLE start;
static volatile LONG arrived;
static volatile LONG live;

uint8_t *rt_allocate(size_t size) {
    uint8_t *value = heap_allocate(size);
    InterlockedIncrement(&live);
    return value;
}

uint32_t rt_release(uint8_t *value) {
    if (!heap_release(value)) ExitProcess(273);
    InterlockedDecrement(&live);
    return 1;
}

uint32_t rt_decimal_arg(uint32_t fallback) {
    (void)fallback;
    LONG number = InterlockedIncrement(&arrived);
    if (number == THREADS && !SetEvent(start)) ExitProcess(265);
    if (WaitForSingleObject(start, 10000) != WAIT_OBJECT_0) ExitProcess(266);
    return (uint32_t)number;
}

extern int entry(void);
static DWORD WINAPI run(void *unused) {
    (void)unused;
    return (DWORD)entry();
}

int race_entry(void) {
    HANDLE threads[THREADS];
    start = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (!start) return 267;
    for (int i = 0; i < THREADS; ++i) {
        threads[i] = CreateThread(NULL, 0, run, NULL, 0, NULL);
        if (!threads[i]) ExitProcess(268);
    }
    if (WaitForMultipleObjects(THREADS, threads, TRUE, 15000) != WAIT_OBJECT_0) ExitProcess(269);
    DWORD observed = 0;
    int winners = 0;
    for (int i = 0; i < THREADS; ++i) {
        DWORD code;
        if (!GetExitCodeThread(threads[i], &code)) return 270;
        CloseHandle(threads[i]);
        if (code & 64) ++winners;
        DWORD id = code & ~64u;
        if (!id || id > THREADS || (observed && observed != id)) return 271;
        observed = id;
    }
    CloseHandle(start);
    // The global winner owns its Arc allocation and its vector buffer.
    if (live != 2) return 274;
    return winners == 1 ? 42 : 272;
}

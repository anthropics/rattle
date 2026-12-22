// Freestanding Windows ARM64 bindings for stage0/std/lib.rt.
// Only valid live buffers may cross this boundary. No CRT or text conversions.
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdint.h>

uint8_t *rt_allocate(size_t bytes) {
    uint8_t *p = HeapAlloc(GetProcessHeap(), HEAP_ZERO_MEMORY, bytes);
    if (!p) ExitProcess(257);
    return p;
}

uint32_t rt_release(uint8_t *p) {
    return HeapFree(GetProcessHeap(), 0, p) != 0;
}

uint32_t rt_read(uint8_t *buffer, uint32_t capacity) {
    if (!capacity) return 0;
    DWORD count = 0;
    if (!ReadFile(GetStdHandle(STD_INPUT_HANDLE), buffer, capacity, &count, NULL)) {
        DWORD error = GetLastError();
        if (error == ERROR_BROKEN_PIPE || error == ERROR_HANDLE_EOF) return 0;
        ExitProcess(258);
    }
    return count;
}

uint32_t rt_write(const uint8_t *buffer, uint32_t length) {
    HANDLE out = GetStdHandle(STD_OUTPUT_HANDLE);
    uint32_t done = 0;
    while (done < length) {
        DWORD count = 0;
        if (!WriteFile(out, buffer + done, length - done, &count, NULL) || !count)
            ExitProcess(259);
        done += count;
    }
    return done;
}

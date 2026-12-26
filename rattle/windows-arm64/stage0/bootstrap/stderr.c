// Exercise console conversion through a pipe, including short console writes.
// Only the test executable substitutes these two operating system calls.
#define WIN32_LEAN_AND_MEAN
#include <windows.h>

#ifdef TEST_CONSOLE
static BOOL capture_wide(HANDLE out, const WCHAR *text, DWORD count, DWORD *written) {
    DWORD bytes;
    if (count > 37) count = 37;
    if (!WriteFile(out, text, count * sizeof(WCHAR), &bytes, NULL)) return FALSE;
    *written = bytes / sizeof(WCHAR);
    return TRUE;
}

#define GetConsoleMode(handle, mode) (*(mode) = 0, TRUE)
#define WriteConsoleW(handle, text, count, written, options) capture_wide(handle, text, count, written)
#endif

#include "../huffman/checked.c"

int closed_entry(void) {
    if (!SetStdHandle(STD_ERROR_HANDLE, NULL)) return 264;
    return checked_entry();
}

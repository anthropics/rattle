// Freestanding Windows ARM64 bindings for stage0/std/lib.rt.
// Only valid live buffers may cross this boundary. No CRT.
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

// Parse one optional unsigned decimal argument without a CRT. The executable
// name may contain quoted spaces. Reject extra arguments and noncanonical
// numbers. UINT32_MAX is reserved for invalid input.
uint32_t rt_decimal_arg(uint32_t fallback) {
    const WCHAR *p = GetCommandLineW();
    int quoted = 0;
    while (*p && (quoted || (*p != ' ' && *p != '\t'))) {
        if (*p == '"') quoted = !quoted;
        ++p;
    }
    if (quoted) return UINT32_MAX;
    while (*p == ' ' || *p == '\t') ++p;
    if (!*p) return fallback;
    quoted = *p == '"';
    if (quoted) ++p;
    if (*p < '0' || *p > '9') return UINT32_MAX;
    if (*p == '0' && p[1] >= '0' && p[1] <= '9') return UINT32_MAX;
    uint32_t value = 0;
    while (*p >= '0' && *p <= '9') {
        uint32_t digit = *p++ - '0';
        if (value > (UINT32_MAX - digit) / 10) return UINT32_MAX;
        value = value * 10 + digit;
    }
    if (quoted) {
        if (*p != '"') return UINT32_MAX;
        ++p;
    }
    while (*p == ' ' || *p == '\t') ++p;
    return *p ? UINT32_MAX : value;
}

// Every output word fits in the original command line including its NUL
// in place of a separator. argv[0] has quoting but no backslash escapes.
static int split_arguments(const WCHAR *p, WCHAR *words) {
    WCHAR *out = words;
    int first = 1;
    for (;;) {
        int quoted = 0;
        while (*p && (quoted || (*p != ' ' && *p != '\t'))) {
            if (!first && *p == '\\') {
                const WCHAR *start = p;
                while (*p == '\\') ++p;
                size_t n = p - start;
                // Before a quote, each pair produces one backslash and
                // an odd trailing backslash makes the quote literal.
                size_t copies = *p == '"' ? n / 2 : n;
                for (size_t i = 0; i < copies; ++i) *out++ = '\\';
                if (*p == '"' && (n & 1)) *out++ = *p++;
            } else if (*p == '"') {
                ++p;
                if (!first && quoted && *p == '"') *out++ = *p++;
                else quoted = !quoted;
            } else {
                *out++ = *p++;
            }
        }
        while (*p == ' ' || *p == '\t') ++p;
        *out++ = 0;
        if (!*p) return (int)(out - words);
        first = 0;
    }
}

// Return packed, NUL-terminated UTF-8 words, including argv[0]. A zero
// capacity queries the exact size. Malformed UTF-16 fails the whole call.
uint32_t rt_arguments(uint8_t *buffer, uint32_t capacity) {
    const WCHAR *command = GetCommandLineW();
    size_t units = (size_t)lstrlenW(command) + 1;
    WCHAR *words = HeapAlloc(GetProcessHeap(), 0, units * sizeof(WCHAR));
    if (!words) return UINT32_MAX;
    int length = split_arguments(command, words);
    int bytes = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, words, length,
        capacity ? (char *)buffer : NULL, (int)capacity, NULL, NULL);
    HeapFree(GetProcessHeap(), 0, words);
    return bytes ? (uint32_t)bytes : UINT32_MAX;
}

// File operations return zero or the Windows error code. Save errors before
// cleanup, since HeapFree and CloseHandle can change the thread's last error.
uint32_t rt_file_open(const uint8_t *path, size_t length, uint32_t mode, uintptr_t *out) {
    DWORD access, disposition;
    switch (mode) {
    case 0: access = GENERIC_READ; disposition = OPEN_EXISTING; break;
    case 1: access = GENERIC_WRITE; disposition = CREATE_ALWAYS; break;
    case 2: access = GENERIC_WRITE; disposition = CREATE_NEW; break;
    default: return ERROR_INVALID_PARAMETER;
    }
    if (!length) return ERROR_INVALID_NAME;
    if (length > INT32_MAX) return ERROR_FILENAME_EXCED_RANGE;
    for (size_t i = 0; i < length; ++i) {
        if (!path[i]) return ERROR_INVALID_NAME;
    }
    int units = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)path,
                                    (int)length, NULL, 0);
    if (!units) return GetLastError();
    if (units >= 32767) return ERROR_FILENAME_EXCED_RANGE;
    WCHAR *name = HeapAlloc(GetProcessHeap(), 0, (units + 1) * sizeof(WCHAR));
    if (!name) return ERROR_NOT_ENOUGH_MEMORY;
    DWORD error = 0;
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)path,
                            (int)length, name, units) != units) {
        error = GetLastError();
    } else {
        name[units] = 0;
        HANDLE file = CreateFileW(name, access, FILE_SHARE_READ | FILE_SHARE_DELETE,
                                  NULL, disposition, FILE_ATTRIBUTE_NORMAL, NULL);
        if (file == INVALID_HANDLE_VALUE) error = GetLastError();
        else *out = (uintptr_t)file;
    }
    HeapFree(GetProcessHeap(), 0, name);
    return error;
}

uint32_t rt_file_read(uintptr_t file, uint8_t *buffer, size_t capacity, size_t *out) {
    DWORD count = 0;
    DWORD chunk = capacity > 65536 ? 65536 : (DWORD)capacity;
    if (!ReadFile((HANDLE)file, buffer, chunk, &count, NULL)) return GetLastError();
    *out = count;
    return 0;
}

uint32_t rt_file_write_all(uintptr_t file, const uint8_t *buffer, size_t length) {
    while (length) {
        DWORD count = 0;
        DWORD chunk = length > 65536 ? 65536 : (DWORD)length;
        if (!WriteFile((HANDLE)file, buffer, chunk, &count, NULL)) return GetLastError();
        if (!count) return ERROR_WRITE_FAULT;
        buffer += count;
        length -= count;
    }
    return 0;
}

uint32_t rt_file_close(uintptr_t file) {
    return CloseHandle((HANDLE)file) ? 0 : GetLastError();
}

uint32_t rt_validate_utf8(const uint8_t *bytes, size_t length) {
    if (!length) return 0;
    if (length > INT32_MAX) return ERROR_FILE_TOO_LARGE;
    return MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)bytes,
                               (int)length, NULL, 0) ? 0 : GetLastError();
}

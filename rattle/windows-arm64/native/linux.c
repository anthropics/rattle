// Linux's system calls, for what library/std doesn't ask of Windows itself yet. A call gives
// what the x86-64 Linux kernel gives, so a failure is a negated errno.
#define WIN32_LEAN_AND_MEAN
#define _CRT_RAND_S
#include <windows.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t i64;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint16_t u16;
typedef uint8_t u8;

enum {
    EPERM = 1, ENOENT = 2, EIO = 5, EBADF = 9, EAGAIN = 11, ENOMEM = 12, EACCES = 13, EFAULT = 14,
    EBUSY = 16, EEXIST = 17, EXDEV = 18, ENOTDIR = 20, EISDIR = 21, EINVAL = 22, EMFILE = 24,
    ENOTTY = 25, EFBIG = 27, ENOSPC = 28, ESPIPE = 29, EROFS = 30, EPIPE = 32, ERANGE = 34,
    ENAMETOOLONG = 36, ENOTEMPTY = 39, ELOOP = 40, EILSEQ = 84, EOPNOTSUPP = 95,
};

// ---- Errors ----

static i64 failure(DWORD error) {
    switch (error) {
    case ERROR_FILE_NOT_FOUND: case ERROR_PATH_NOT_FOUND: case ERROR_INVALID_NAME:
    case ERROR_BAD_PATHNAME: case ERROR_INVALID_DRIVE: case ERROR_BAD_NETPATH:
    case ERROR_BAD_NET_NAME: case ERROR_DELETE_PENDING: return -ENOENT;
    case ERROR_ACCESS_DENIED: case ERROR_PRIVILEGE_NOT_HELD: return -EACCES;
    case ERROR_FILE_EXISTS: case ERROR_ALREADY_EXISTS: return -EEXIST;
    case ERROR_DIRECTORY: return -ENOTDIR;
    case ERROR_DIR_NOT_EMPTY: return -ENOTEMPTY;
    case ERROR_NOT_SAME_DEVICE: return -EXDEV;
    case ERROR_INVALID_HANDLE: return -EBADF;
    case ERROR_NOACCESS: return -EFAULT;
    case ERROR_SHARING_VIOLATION: case ERROR_LOCK_VIOLATION: case ERROR_BUSY:
    case ERROR_USER_MAPPED_FILE: return -EBUSY;
    case ERROR_NOT_ENOUGH_MEMORY: case ERROR_OUTOFMEMORY: case ERROR_COMMITMENT_LIMIT: return -ENOMEM;
    case ERROR_DISK_FULL: case ERROR_HANDLE_DISK_FULL: return -ENOSPC;
    case ERROR_FILE_TOO_LARGE: return -EFBIG;
    case ERROR_WRITE_PROTECT: return -EROFS;
    case ERROR_BROKEN_PIPE: case ERROR_NO_DATA: return -EPIPE;
    case ERROR_FILENAME_EXCED_RANGE: return -ENAMETOOLONG;
    case ERROR_TOO_MANY_OPEN_FILES: return -EMFILE;
    case ERROR_INVALID_PARAMETER: case ERROR_NEGATIVE_SEEK: return -EINVAL;
    case ERROR_NOT_SUPPORTED: case ERROR_INVALID_FUNCTION: return -EOPNOTSUPP;
    default: return -EIO;
    }
}

static i64 last(void) { return failure(GetLastError()); }

// ---- Paths ----

// A path of Linux names a drive as `/C:/`, and one of Windows is taken as well.
// `*out` is absolute, has the prefix that lifts the limit on its length, and is
// the caller's to free.
static i64 resolve(const char *path, wchar_t **out) {
    if (!path) return -EFAULT;
    if (!*path) return -ENOENT;
    if (path[0] == '/' && ((path[1] | 32) >= 'a' && (path[1] | 32) <= 'z') && path[2] == ':') path++;
    int size = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, NULL, 0);
    if (!size) return -EILSEQ;
    wchar_t *whole = malloc(size * sizeof *whole);
    wchar_t *full = malloc((32768 + 8) * sizeof *full);
    if (!whole || !full) {
        free(whole), free(full);
        return -ENOMEM;
    }
    MultiByteToWideChar(CP_UTF8, 0, path, -1, whole, size);
    for (wchar_t *it = whole; *it; it++) if (*it == '/') *it = '\\';
    wchar_t *start = full + 8;
    DWORD length = GetFullPathNameW(whole, 32768, start, NULL);
    free(whole);
    if (!length || length >= 32768) {
        free(full);
        return -ENAMETOOLONG;
    }
    if (length > 3 && start[length - 1] == '\\') start[--length] = 0;
    if (wcsncmp(start, L"\\\\?\\", 4) && wcsncmp(start, L"\\\\.\\", 4)) {
        if (start[0] == '\\' && start[1] == '\\') {
            start -= 6;
            memcpy(start, L"\\\\?\\UNC", 7 * sizeof *start);
        } else {
            start -= 4;
            memcpy(start, L"\\\\?\\", 4 * sizeof *start);
        }
    }
    memmove(full, start, (wcslen(start) + 1) * sizeof *full);
    *out = full;
    return 0;
}

// Windows says "path not found" where a parent is a file. Linux distinguishes that.
static i64 failure_at(wchar_t *path, DWORD error) {
    if (error != ERROR_PATH_NOT_FOUND) return failure(error);
    for (wchar_t *it = path + wcslen(path); it > path + 6; it--) {
        if (*it != '\\') continue;
        *it = 0;
        DWORD found = GetFileAttributesW(path);
        *it = '\\';
        if (found != INVALID_FILE_ATTRIBUTES) return found & FILE_ATTRIBUTE_DIRECTORY ? -ENOENT : -ENOTDIR;
    }
    return -ENOENT;
}

i64 rattle_sys_chdir(i64 name, i64 b, i64 c, i64 d, i64 e, i64 f) {
    wchar_t *path;
    i64 error = resolve((const char *)name, &path);
    if (error) return error;
    // The current directory takes no such prefix.
    if (!SetCurrentDirectoryW(path + (wcsncmp(path, L"\\\\?\\", 4) || path[5] != ':' ? 0 : 4)))
        error = failure_at(path, GetLastError());
    free(path);
    return error;
}

i64 rattle_sys_getcwd(i64 buffer, i64 size, i64 c, i64 d, i64 e, i64 f) {
    wchar_t *path = malloc(32768 * sizeof *path);
    if (!path) return -ENOMEM;
    DWORD length = GetCurrentDirectoryW(32768, path);
    int bytes = length ? WideCharToMultiByte(CP_UTF8, 0, path, -1, NULL, 0, NULL, NULL) : 0;
    i64 result = bytes + 1;
    if (!bytes) {
        result = -ENOENT;
    } else if (result > size) {
        result = -ERANGE;
    } else {
        char *out = (char *)buffer;
        out[0] = '/';
        WideCharToMultiByte(CP_UTF8, 0, path, -1, out + 1, bytes, NULL, NULL);
        for (char *it = out; *it; it++) if (*it == '\\') *it = '/';
    }
    free(path);
    return result;
}

// Windows counts from 1601, in steps of 100 ns.
static const i64 EPOCH = 11644473600;
static i64 seconds_of(u64 time) { return (i64)(time / 10000000) - EPOCH; }
static u32 nanoseconds_of(u64 time) { return (u32)(time % 10000000) * 100; }

// ---- Time ----

struct time { i64 seconds, nanoseconds; };

i64 rattle_sys_clock_gettime(i64 clock, i64 out, i64 c, i64 d, i64 e, i64 f) {
    struct time *it = (struct time *)out;
    if (!it) return -EFAULT;
    FILETIME now, made, ended, kernel, user;
    switch ((u32)clock) {
    case 0: case 5: {
        GetSystemTimePreciseAsFileTime(&now);
        u64 time = (u64)now.dwHighDateTime << 32 | now.dwLowDateTime;
        *it = (struct time){seconds_of(time), nanoseconds_of(time)};
        return 0;
    }
    case 1: case 4: case 6: case 7: {
        LARGE_INTEGER ticks, rate;
        QueryPerformanceCounter(&ticks);
        QueryPerformanceFrequency(&rate);
        *it = (struct time){ticks.QuadPart / rate.QuadPart, ticks.QuadPart % rate.QuadPart * 1000000000 / rate.QuadPart};
        return 0;
    }
    case 2: case 3: {
        BOOL good = clock == 2 ? GetProcessTimes(GetCurrentProcess(), &made, &ended, &kernel, &user)
                               : GetThreadTimes(GetCurrentThread(), &made, &ended, &kernel, &user);
        if (!good) return last();
        u64 time = ((u64)kernel.dwHighDateTime << 32 | kernel.dwLowDateTime) + ((u64)user.dwHighDateTime << 32 | user.dwLowDateTime);
        *it = (struct time){(i64)(time / 10000000), nanoseconds_of(time)};
        return 0;
    }
    default: return -EINVAL;
    }
}

static DWORD milliseconds(u64 nanoseconds) {
    u64 it = nanoseconds / 1000000 + (nanoseconds % 1000000 != 0);
    return it >= INFINITE ? INFINITE - 1 : (DWORD)it;
}

static i64 sleep_for(i64 seconds, i64 nanoseconds) {
    if (nanoseconds < 0 || nanoseconds >= 1000000000) return -EINVAL;
    while (seconds > 1000000) {
        Sleep(1000000000);
        seconds -= 1000000;
    }
    if (seconds >= 0) Sleep((DWORD)(seconds * 1000) + milliseconds(nanoseconds));
    return 0;
}

i64 rattle_sys_nanosleep(i64 request, i64 left, i64 c, i64 d, i64 e, i64 f) {
    const struct time *it = (const struct time *)request;
    if (!it) return -EFAULT;
    return it->seconds < 0 ? -EINVAL : sleep_for(it->seconds, it->nanoseconds);
}

i64 rattle_sys_clock_nanosleep(i64 clock, i64 flags, i64 request, i64 left, i64 e, i64 f) {
    if (!(flags & 1)) return rattle_sys_nanosleep(request, left, 0, 0, 0, 0);
    const struct time *until = (const struct time *)request;
    struct time now;
    if (!until) return -EFAULT;
    i64 error = rattle_sys_clock_gettime(clock, (i64)&now, 0, 0, 0, 0);
    if (error) return error;
    i64 seconds = until->seconds - now.seconds, nanoseconds = until->nanoseconds - now.nanoseconds;
    if (nanoseconds < 0) seconds--, nanoseconds += 1000000000;
    return seconds < 0 ? 0 : sleep_for(seconds, nanoseconds);
}

// ---- The process ----

i64 rattle_sys_exit_group(i64 status, i64 b, i64 c, i64 d, i64 e, i64 f) {
    // Other threads may hold locks of the C library, so skip its exit handlers.
    TerminateProcess(GetCurrentProcess(), (u8)status);
    return 0;
}

i64 rattle_sys_getpid(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return GetCurrentProcessId(); }
i64 rattle_sys_gettid(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return GetCurrentThreadId(); }
// Windows has no such numbers. This is an ordinary user's.
i64 rattle_sys_getuid(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return 1000; }
i64 rattle_sys_geteuid(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return 1000; }
i64 rattle_sys_getgid(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return 1000; }
i64 rattle_sys_getegid(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return 1000; }

i64 rattle_sys_getrandom(i64 buffer, i64 size, i64 flags, i64 d, i64 e, i64 f) {
    u8 *to = (u8 *)buffer;
    for (i64 at = 0; at < size; at += 4) {
        unsigned it;
        if (rand_s(&it)) return -EIO;
        memcpy(to + at, &it, size - at < 4 ? size - at : 4);
    }
    return size;
}

i64 rattle_sys_sched_getaffinity(i64 thread, i64 size, i64 out, i64 d, i64 e, i64 f) {
    DWORD_PTR own, all;
    if ((u32)size < 8 || (size & 7)) return -EINVAL;
    if (!GetProcessAffinityMask(GetCurrentProcess(), &own, &all)) return last();
    memcpy((void *)out, &own, 8);
    return 8;
}

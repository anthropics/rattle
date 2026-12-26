// The machine that a program built by mir-native runs on: pages, threads, the
// process entry, and the Linux system calls that library/std makes. A call gives
// what the x86-64 Linux kernel gives, so a failure is a negated errno.
#define WIN32_LEAN_AND_MEAN
#define _CRT_RAND_S
#include <windows.h>
#include <shellapi.h>
#include <process.h>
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

// ---- Stops ----

static void say(const char *text) {
    DWORD done;
    WriteFile(GetStdHandle(STD_ERROR_HANDLE), text, (DWORD)strlen(text), &done, NULL);
}

// Linux reports the signal of such a stop as 128 plus its number.
__declspec(noreturn) static void stop(void) {
    TerminateProcess(GetCurrentProcess(), 132);
    __builtin_unreachable();
}

__declspec(noreturn) void rattle_abort(int kind) {
    static const char *const names[] = {
        "", "stack overflow\n", "out of memory\n", "a type is too large\n", "a table is too large\n",
    };
    // `std` has already explained a panic.
    if (kind > 0 && kind < 5) say(names[kind]);
    stop();
}

__declspec(noreturn) void rattle_unsupported(const char *what) {
    say("not supported on Windows ARM64: ");
    say(what);
    say("\n");
    stop();
}

static LONG WINAPI on_fault(EXCEPTION_POINTERS *info) {
    char text[160];
    EXCEPTION_RECORD *it = info->ExceptionRecord;
    if (it->ExceptionCode == EXCEPTION_STACK_OVERFLOW) {
        say("stack overflow\n");
    } else {
        snprintf(text, sizeof text, "fault %08lx at image offset %llx, address %llx\n", it->ExceptionCode,
            (u64)it->ExceptionAddress - (u64)GetModuleHandleW(NULL),
            it->NumberParameters > 1 ? (u64)it->ExceptionInformation[1] : 0);
        say(text);
    }
    TerminateProcess(GetCurrentProcess(), 139);
    return EXCEPTION_CONTINUE_SEARCH;
}

// ---- Pages ----

void *rattle_map_pages(u64 size) {
    return VirtualAlloc(NULL, size, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
}

// Windows releases a reservation only as a whole, so a part of one is only
// decommitted. The last part to go releases the address range. The lock keeps two
// threads from both finding themselves the last.
static SRWLOCK unmapping = SRWLOCK_INIT;

static void release_if_empty(char *base) {
    char *at = base;
    MEMORY_BASIC_INFORMATION it;
    while (VirtualQuery(at, &it, sizeof it) && it.State != MEM_FREE && it.AllocationBase == base) {
        if (it.State != MEM_RESERVE) return;
        at = (char *)it.BaseAddress + it.RegionSize;
    }
    if (at != base) VirtualFree(base, 0, MEM_RELEASE);
}

void rattle_unmap_pages(char *start, u64 size) {
    char *end = start + ((size + 4095) & ~(u64)4095);
    AcquireSRWLockExclusive(&unmapping);
    while (start < end) {
        MEMORY_BASIC_INFORMATION it;
        if (!VirtualQuery(start, &it, sizeof it) || it.State == MEM_FREE) {
            say("unmapped pages that were not mapped\n");
            stop();
        }
        char *next = (char *)it.BaseAddress + it.RegionSize;
        if (next > end) next = end;
        if (it.State == MEM_COMMIT) VirtualFree(start, next - start, MEM_DECOMMIT);
        release_if_empty(it.AllocationBase);
        start = next;
    }
    ReleaseSRWLockExclusive(&unmapping);
}

// The contract lets this refuse, and the caller then copies.
void *rattle_remap_pages(void *start, u64 size, u64 new_size) {
    (void)start, (void)size, (void)new_size;
    return NULL;
}

// ---- Threads ----

struct start { void (*entry)(void *); void *argument; };

static void reserve_stack_guard(void) {
    ULONG room = 64 << 10;
    SetThreadStackGuarantee(&room);
}

static unsigned __stdcall run_thread(void *given) {
    struct start it = *(struct start *)given;
    free(given);
    reserve_stack_guard();
    it.entry(it.argument);
    return 0;
}

_Bool rattle_spawn(void (*entry)(void *), void *argument, u64 stack) {
    struct start *it = malloc(sizeof *it);
    if (!it) return 0;
    *it = (struct start){entry, argument};
    // A frame here is not the size that it is on Linux, so leave more room.
    stack = stack * 2 + (1 << 20);
    if (stack > 0xf0000000) stack = 0xf0000000;
    uintptr_t thread = _beginthreadex(NULL, (unsigned)stack, run_thread, it, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    if (!thread) {
        free(it);
        return 0;
    }
    CloseHandle((HANDLE)thread);
    return 1;
}

static DWORD milliseconds(u64 nanoseconds) {
    u64 it = nanoseconds / 1000000 + (nanoseconds % 1000000 != 0);
    return it >= INFINITE ? INFINITE - 1 : (DWORD)it;
}

void rattle_wait(void *word, u32 expected, u32 has_timeout, u64 nanoseconds) {
    if (has_timeout && !nanoseconds) {
        SwitchToThread();
        return;
    }
    WaitOnAddress(word, &expected, sizeof expected, has_timeout ? milliseconds(nanoseconds) : INFINITE);
}

void rattle_wake(void *word, u32 count) {
    if (count > 64) {
        WakeByAddressAll(word);
    } else {
        while (count--) WakeByAddressSingle(word);
    }
}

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

// ---- Open files ----

// What Linux calls an open file description. Descriptors made by `dup` share one.
// A file keeps its own position, since a positioned read must not move it.
struct file {
    HANDLE handle;
    enum { STREAM, DISK, DIRECTORY } kind;
    u32 flags;
    LONG references;
    SRWLOCK lock;
    u64 position;
    // The entries of a directory that have been read but not yet given.
    char *entries;
    FILE_ID_BOTH_DIR_INFO *next;
    BOOL is_started;
};

enum { FILES = 8192, CHUNK = 0x7ffff000, ENTRIES = 1 << 16 };
static struct file *files[FILES];
static SRWLOCK table = SRWLOCK_INIT;

static void let_go(struct file *it) {
    if (InterlockedDecrement(&it->references)) return;
    if (it->handle) CloseHandle(it->handle);
    free(it->entries);
    free(it);
}

static struct file *hold(i64 number) {
    struct file *it = NULL;
    AcquireSRWLockShared(&table);
    if ((u32)number < FILES) it = files[(u32)number];
    if (it) InterlockedIncrement(&it->references);
    ReleaseSRWLockShared(&table);
    return it;
}

static i64 install(struct file *it, u32 from) {
    AcquireSRWLockExclusive(&table);
    u32 number = from;
    while (number < FILES && files[number]) number++;
    if (number < FILES) files[number] = it;
    ReleaseSRWLockExclusive(&table);
    if (number < FILES) return number;
    let_go(it);
    return -EMFILE;
}

static struct file *new_file(HANDLE handle, int kind, u32 flags) {
    struct file *it = calloc(1, sizeof *it);
    if (!it) {
        CloseHandle(handle);
        return NULL;
    }
    it->handle = handle;
    it->kind = kind;
    it->flags = flags;
    it->references = 1;
    return it;
}

i64 rattle_sys_close(i64 number, i64 b, i64 c, i64 d, i64 e, i64 f) {
    struct file *it = NULL;
    AcquireSRWLockExclusive(&table);
    if ((u32)number < FILES) {
        it = files[(u32)number];
        files[(u32)number] = NULL;
    }
    ReleaseSRWLockExclusive(&table);
    if (!it) return -EBADF;
    let_go(it);
    return 0;
}

static i64 duplicate(i64 number, u32 from) {
    struct file *it = hold(number);
    return it ? install(it, from) : -EBADF;
}

i64 rattle_sys_dup(i64 number, i64 b, i64 c, i64 d, i64 e, i64 f) { return duplicate(number, 0); }

i64 rattle_sys_fcntl_dupfd_cloexec(i64 number, i64 command, i64 from, i64 d, i64 e, i64 f) {
    return (u32)from < FILES ? duplicate(number, (u32)from) : -EINVAL;
}

i64 rattle_sys_fcntl_getfl(i64 number, i64 b, i64 c, i64 d, i64 e, i64 f) {
    struct file *it = hold(number);
    if (!it) return -EBADF;
    i64 flags = it->flags;
    let_go(it);
    return flags;
}

// ---- Reading and writing ----

static BOOL is_end(DWORD error) { return error == ERROR_HANDLE_EOF || error == ERROR_BROKEN_PIPE; }

// Without an offset, the system keeps the position.
static i64 transfer(struct file *it, void *bytes, u64 size, const u64 *offset, BOOL writes) {
    OVERLAPPED where = {0};
    DWORD done = 0;
    if (offset) {
        where.Offset = (DWORD)*offset;
        where.OffsetHigh = (DWORD)(*offset >> 32);
    }
    if (size > CHUNK) size = CHUNK;
    BOOL good = writes ? WriteFile(it->handle, bytes, (DWORD)size, &done, offset ? &where : NULL)
                       : ReadFile(it->handle, bytes, (DWORD)size, &done, offset ? &where : NULL);
    if (good) return done;
    DWORD error = GetLastError();
    if (!writes && is_end(error)) return 0;
    // The handle's access mode says which calls it takes.
    return error == ERROR_ACCESS_DENIED ? -EBADF : failure(error);
}

struct part { void *bytes; u64 size; };

static i64 transfer_parts(i64 number, struct part *parts, i64 count, const i64 *offset, BOOL writes) {
    if (count < 0 || count > 1024) return -EINVAL;
    if (offset && *offset < 0) return -EINVAL;
    struct file *it = hold(number);
    if (!it) return -EBADF;
    i64 total = 0;
    BOOL keeps = it->kind == DISK && !offset;
    if (it->kind == DIRECTORY) {
        total = writes ? -EBADF : -EISDIR;
        goto done;
    }
    if (it->kind == STREAM && offset && GetFileType(it->handle) != FILE_TYPE_DISK) {
        total = -ESPIPE;
        goto done;
    }
    if (keeps) AcquireSRWLockExclusive(&it->lock);
    u64 at = offset ? (u64)*offset : it->position;
    // An offset of all ones appends.
    BOOL appends = writes && it->kind == DISK && (it->flags & 02000);
    for (i64 i = 0; i < count; i++) {
        if (!parts[i].size) continue;
        u64 end = ~(u64)0;
        const u64 *where = appends ? &end : keeps || offset ? &at : NULL;
        i64 got = transfer(it, parts[i].bytes, parts[i].size, where, writes);
        if (got < 0) {
            if (!total) total = got;
            break;
        }
        total += got;
        at += got;
        if ((u64)got < parts[i].size) break;
    }
    if (keeps) {
        LARGE_INTEGER size;
        if (appends && GetFileSizeEx(it->handle, &size)) at = size.QuadPart;
        it->position = at;
        ReleaseSRWLockExclusive(&it->lock);
    }
done:
    let_go(it);
    return total;
}

i64 rattle_sys_read(i64 file, i64 bytes, i64 size, i64 d, i64 e, i64 f) {
    struct part it = {(void *)bytes, size};
    return transfer_parts(file, &it, 1, NULL, FALSE);
}
i64 rattle_sys_write(i64 file, i64 bytes, i64 size, i64 d, i64 e, i64 f) {
    struct part it = {(void *)bytes, size};
    return transfer_parts(file, &it, 1, NULL, TRUE);
}
i64 rattle_sys_pread64(i64 file, i64 bytes, i64 size, i64 offset, i64 e, i64 f) {
    struct part it = {(void *)bytes, size};
    return transfer_parts(file, &it, 1, &offset, FALSE);
}
i64 rattle_sys_pwrite64(i64 file, i64 bytes, i64 size, i64 offset, i64 e, i64 f) {
    struct part it = {(void *)bytes, size};
    return transfer_parts(file, &it, 1, &offset, TRUE);
}
i64 rattle_sys_readv(i64 file, i64 parts, i64 count, i64 d, i64 e, i64 f) {
    return transfer_parts(file, (struct part *)parts, count, NULL, FALSE);
}
i64 rattle_sys_writev(i64 file, i64 parts, i64 count, i64 d, i64 e, i64 f) {
    return transfer_parts(file, (struct part *)parts, count, NULL, TRUE);
}
i64 rattle_sys_preadv(i64 file, i64 parts, i64 count, i64 offset, i64 e, i64 f) {
    return transfer_parts(file, (struct part *)parts, count, &offset, FALSE);
}
i64 rattle_sys_pwritev(i64 file, i64 parts, i64 count, i64 offset, i64 e, i64 f) {
    return transfer_parts(file, (struct part *)parts, count, &offset, TRUE);
}

i64 rattle_sys_lseek(i64 number, i64 offset, i64 origin, i64 d, i64 e, i64 f) {
    struct file *it = hold(number);
    if (!it) return -EBADF;
    i64 result;
    LARGE_INTEGER size, to;
    if (GetFileType(it->handle) != FILE_TYPE_DISK) {
        result = -ESPIPE;
    } else if (it->kind == STREAM) {
        size.QuadPart = offset;
        result = (u32)origin > 2 ? -EINVAL
            : SetFilePointerEx(it->handle, size, &to, (DWORD)origin) ? to.QuadPart : last();
    } else {
        AcquireSRWLockExclusive(&it->lock);
        if (it->kind == DIRECTORY) {
            // Only a return to the start has a meaning here.
            result = origin == 0 && offset == 0 ? 0 : -EINVAL;
            if (!result) it->is_started = FALSE, it->next = NULL;
        } else {
            i64 base = 0;
            if (origin == 1) base = it->position;
            else if (origin == 2) base = GetFileSizeEx(it->handle, &size) ? size.QuadPart : -1;
            result = (u32)origin > 2 || base < 0 || offset > INT64_MAX - base || base + offset < 0
                ? -EINVAL : base + offset;
            if (result >= 0) it->position = result;
        }
        ReleaseSRWLockExclusive(&it->lock);
    }
    let_go(it);
    return result;
}

i64 rattle_sys_fsync(i64 number, i64 b, i64 c, i64 d, i64 e, i64 f) {
    struct file *it = hold(number);
    if (!it) return -EBADF;
    // Windows flushes neither a directory nor a file open for reading.
    i64 result = it->kind == DIRECTORY || FlushFileBuffers(it->handle)
        || GetLastError() == ERROR_ACCESS_DENIED ? 0 : last();
    let_go(it);
    return result;
}
i64 rattle_sys_fdatasync(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_fsync(a, b, c, d, e, f); }

i64 rattle_sys_ftruncate(i64 number, i64 size, i64 c, i64 d, i64 e, i64 f) {
    if (size < 0) return -EINVAL;
    struct file *it = hold(number);
    if (!it) return -EBADF;
    FILE_END_OF_FILE_INFO end;
    end.EndOfFile.QuadPart = size;
    i64 result = it->kind == DISK && SetFileInformationByHandle(it->handle, FileEndOfFileInfo, &end, sizeof end)
        ? 0 : it->kind == DISK && GetLastError() != ERROR_ACCESS_DENIED ? last() : -EINVAL;
    let_go(it);
    return result;
}

i64 rattle_sys_flock(i64 number, i64 how, i64 c, i64 d, i64 e, i64 f) {
    struct file *it = hold(number);
    if (!it) return -EBADF;
    // Windows enforces its locks. A byte that no file reaches makes one advisory.
    OVERLAPPED where = {0};
    where.Offset = 0xfffffffe;
    where.OffsetHigh = 0x7fffffff;
    i64 result = 0;
    UnlockFileEx(it->handle, 0, 1, 0, &where);
    if ((how & 3) && !LockFileEx(it->handle, (how & 2 ? LOCKFILE_EXCLUSIVE_LOCK : 0)
            | (how & 4 ? LOCKFILE_FAIL_IMMEDIATELY : 0), 0, 1, 0, &where))
        result = GetLastError() == ERROR_LOCK_VIOLATION ? -EAGAIN : last();
    let_go(it);
    return result;
}

// ---- Paths ----

// A path of Linux names a drive as `/C:/`, and one of Windows is taken as well.
// `*out` is absolute, has the prefix that lifts the limit on its length, and is
// the caller's to free.
static i64 resolve(i64 directory, const char *path, wchar_t **out) {
    if (!path) return -EFAULT;
    if (!*path) return -ENOENT;
    if (path[0] == '/' && ((path[1] | 32) >= 'a' && (path[1] | 32) <= 'z') && path[2] == ':') path++;
    int size = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, NULL, 0);
    if (!size) return -EILSEQ;
    BOOL is_absolute = path[0] == '/' || path[0] == '\\' || (path[0] && path[1] == ':');
    wchar_t *base = NULL;
    DWORD base_size = 0;
    if (!is_absolute && (int32_t)directory != -100) {
        struct file *it = hold(directory);
        if (!it) return -EBADF;
        i64 error = 0;
        if (it->kind != DIRECTORY) {
            error = -ENOTDIR;
        } else {
            base = malloc(32768 * sizeof *base);
            base_size = base ? GetFinalPathNameByHandleW(it->handle, base, 32768, 0) : 0;
            if (!base) error = -ENOMEM;
            else if (!base_size || base_size >= 32768) error = last();
        }
        let_go(it);
        if (error) {
            free(base);
            return error;
        }
        base[base_size++] = '\\';
    }
    wchar_t *whole = malloc((base_size + size) * sizeof *whole);
    wchar_t *full = malloc((32768 + 8) * sizeof *full);
    if (!whole || !full) {
        free(base), free(whole), free(full);
        return -ENOMEM;
    }
    if (base_size) memcpy(whole, base, base_size * sizeof *whole);
    MultiByteToWideChar(CP_UTF8, 0, path, -1, whole + base_size, size);
    for (wchar_t *it = whole + base_size; *it; it++) if (*it == '/') *it = '\\';
    free(base);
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

static const DWORD SHARED = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;

i64 rattle_sys_openat(i64 directory, i64 name, i64 flags, i64 mode, i64 e, i64 f) {
    enum { CREATE = 0100, EXCLUSIVE = 0200, TRUNCATE = 01000, WANTS_DIRECTORY = 0200000, NO_LINK = 0400000,
        TEMPORARY = 020000000 };
    if (flags & TEMPORARY) return -EOPNOTSUPP;
    if (!strcmp(name ? (const char *)name : "", "/dev/null")) name = (i64) "//./NUL";
    wchar_t *path;
    i64 error = resolve(directory, (const char *)name, &path);
    if (error) return error;
    static const DWORD accesses[] = {GENERIC_READ, GENERIC_WRITE | FILE_READ_ATTRIBUTES, GENERIC_READ | GENERIC_WRITE};
    if ((flags & 3) == 3) {
        free(path);
        return -EINVAL;
    }
    DWORD access = accesses[flags & 3];
    // CREATE_ALWAYS would also reset attributes, so truncate afterwards.
    DWORD creation = !(flags & CREATE) ? OPEN_EXISTING : flags & EXCLUSIVE ? CREATE_NEW : OPEN_ALWAYS;
    DWORD found = GetFileAttributesW(path);
    BOOL is_directory = found != INVALID_FILE_ATTRIBUTES && (found & FILE_ATTRIBUTE_DIRECTORY);
    HANDLE handle = INVALID_HANDLE_VALUE;
    if (is_directory && ((flags & 3) || (flags & CREATE))) {
        error = flags & EXCLUSIVE ? -EEXIST : -EISDIR;
    } else if (found != INVALID_FILE_ATTRIBUTES && !is_directory && (flags & WANTS_DIRECTORY)) {
        error = -ENOTDIR;
    } else if (found != INVALID_FILE_ATTRIBUTES && (found & FILE_ATTRIBUTE_REPARSE_POINT) && (flags & NO_LINK)) {
        error = -ELOOP;
    } else {
        handle = CreateFileW(path, access, SHARED, NULL, creation, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_BACKUP_SEMANTICS, NULL);
        if (handle == INVALID_HANDLE_VALUE) error = failure_at(path, GetLastError());
    }
    free(path);
    if (error) return error;
    int kind = is_directory ? DIRECTORY : GetFileType(handle) == FILE_TYPE_DISK ? DISK : STREAM;
    if ((flags & TRUNCATE) && (flags & 3) && kind == DISK) {
        FILE_END_OF_FILE_INFO end = {0};
        if (!SetFileInformationByHandle(handle, FileEndOfFileInfo, &end, sizeof end)) {
            error = last();
            CloseHandle(handle);
            return error;
        }
    }
    struct file *it = new_file(handle, kind, (u32)flags & 02003);
    return it ? install(it, 0) : -ENOMEM;
}
i64 rattle_sys_open(i64 name, i64 flags, i64 mode, i64 d, i64 e, i64 f) {
    return rattle_sys_openat(-100, name, flags, mode, 0, 0);
}

i64 rattle_sys_mkdirat(i64 directory, i64 name, i64 mode, i64 d, i64 e, i64 f) {
    wchar_t *path;
    i64 error = resolve(directory, (const char *)name, &path);
    if (error) return error;
    if (!CreateDirectoryW(path, NULL)) error = failure_at(path, GetLastError());
    free(path);
    return error;
}
i64 rattle_sys_mkdir(i64 name, i64 mode, i64 c, i64 d, i64 e, i64 f) {
    return rattle_sys_mkdirat(-100, name, mode, 0, 0, 0);
}

i64 rattle_sys_unlinkat(i64 directory, i64 name, i64 flags, i64 d, i64 e, i64 f) {
    wchar_t *path;
    i64 error = resolve(directory, (const char *)name, &path);
    if (error) return error;
    DWORD found = GetFileAttributesW(path);
    if (flags & 0x200) {
        if (!RemoveDirectoryW(path)) error = failure_at(path, GetLastError());
    } else if (found != INVALID_FILE_ATTRIBUTES && (found & FILE_ATTRIBUTE_DIRECTORY)) {
        // A link to a directory is a directory here, and is removed as one.
        if (!(found & FILE_ATTRIBUTE_REPARSE_POINT)) error = -EISDIR;
        else if (!RemoveDirectoryW(path)) error = last();
    } else if (!DeleteFileW(path)) {
        error = failure_at(path, GetLastError());
    }
    free(path);
    return error;
}
i64 rattle_sys_unlink(i64 name, i64 b, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_unlinkat(-100, name, 0, 0, 0, 0); }
i64 rattle_sys_rmdir(i64 name, i64 b, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_unlinkat(-100, name, 0x200, 0, 0, 0); }

i64 rattle_sys_renameat2(i64 from_directory, i64 from, i64 to_directory, i64 to, i64 flags, i64 f) {
    if (flags & ~(i64)1) return -EINVAL;
    wchar_t *old, *new;
    i64 error = resolve(from_directory, (const char *)from, &old);
    if (error) return error;
    error = resolve(to_directory, (const char *)to, &new);
    if (!error) {
        if (!MoveFileExW(old, new, flags & 1 ? 0 : MOVEFILE_REPLACE_EXISTING)) error = failure_at(old, GetLastError());
        free(new);
    }
    free(old);
    return error;
}
i64 rattle_sys_renameat(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_renameat2(a, b, c, d, 0, 0); }
i64 rattle_sys_rename(i64 from, i64 to, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_renameat2(-100, from, -100, to, 0, 0); }

i64 rattle_sys_faccessat(i64 directory, i64 name, i64 mode, i64 d, i64 e, i64 f) {
    wchar_t *path;
    i64 error = resolve(directory, (const char *)name, &path);
    if (error) return error;
    DWORD found = GetFileAttributesW(path);
    if (found == INVALID_FILE_ATTRIBUTES) error = failure_at(path, GetLastError());
    else if ((mode & 2) && (found & FILE_ATTRIBUTE_READONLY) && !(found & FILE_ATTRIBUTE_DIRECTORY)) error = -EACCES;
    free(path);
    return error;
}
i64 rattle_sys_access(i64 name, i64 mode, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_faccessat(-100, name, mode, 0, 0, 0); }

i64 rattle_sys_chdir(i64 name, i64 b, i64 c, i64 d, i64 e, i64 f) {
    wchar_t *path;
    i64 error = resolve(-100, (const char *)name, &path);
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

// ---- File status ----

struct status { u64 device, file, links, size, accessed, modified, changed, created; u32 mode; };

static BOOL describe(HANDLE handle, struct status *out) {
    memset(out, 0, sizeof *out);
    out->links = 1;
    switch (GetFileType(handle)) {
    case FILE_TYPE_CHAR: out->mode = 0020620; return TRUE;
    case FILE_TYPE_PIPE: out->mode = 0010600; return TRUE;
    case FILE_TYPE_DISK: break;
    default: return FALSE;
    }
    BY_HANDLE_FILE_INFORMATION it;
    FILE_BASIC_INFO times;
    if (!GetFileInformationByHandle(handle, &it)) return FALSE;
    if (!GetFileInformationByHandleEx(handle, FileBasicInfo, &times, sizeof times)) return FALSE;
    out->device = it.dwVolumeSerialNumber;
    out->file = (u64)it.nFileIndexHigh << 32 | it.nFileIndexLow;
    out->links = it.nNumberOfLinks;
    out->size = (u64)it.nFileSizeHigh << 32 | it.nFileSizeLow;
    out->mode = it.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 0040755
        : it.dwFileAttributes & FILE_ATTRIBUTE_READONLY ? 0100444 : 0100644;
    if (it.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) {
        FILE_ATTRIBUTE_TAG_INFO tag;
        // Other tags, such as those of cloud files, are not links.
        if (GetFileInformationByHandleEx(handle, FileAttributeTagInfo, &tag, sizeof tag)
            && (tag.ReparseTag == IO_REPARSE_TAG_SYMLINK || tag.ReparseTag == IO_REPARSE_TAG_MOUNT_POINT))
            out->mode = 0120777;
    }
    out->accessed = times.LastAccessTime.QuadPart;
    out->modified = times.LastWriteTime.QuadPart;
    out->changed = times.ChangeTime.QuadPart;
    out->created = times.CreationTime.QuadPart;
    return TRUE;
}

static i64 find_status(i64 directory, const char *name, i64 flags, struct status *out) {
    if ((flags & 0x1000) && (!name || !*name)) {
        struct file *it = hold(directory);
        if (!it) return -EBADF;
        i64 result = describe(it->handle, out) ? 0 : last();
        let_go(it);
        return result;
    }
    wchar_t *path;
    i64 error = resolve(directory, name, &path);
    if (error) return error;
    HANDLE handle = CreateFileW(path, FILE_READ_ATTRIBUTES, SHARED, NULL, OPEN_EXISTING,
        FILE_FLAG_BACKUP_SEMANTICS | (flags & 0x100 ? FILE_FLAG_OPEN_REPARSE_POINT : 0), NULL);
    if (handle == INVALID_HANDLE_VALUE) {
        error = failure_at(path, GetLastError());
    } else {
        if (!describe(handle, out)) error = last();
        CloseHandle(handle);
    }
    free(path);
    return error;
}

// Windows counts from 1601, in steps of 100 ns.
static const i64 EPOCH = 11644473600;
static i64 seconds_of(u64 time) { return (i64)(time / 10000000) - EPOCH; }
static u32 nanoseconds_of(u64 time) { return (u32)(time % 10000000) * 100; }

static i64 write_status(i64 error, const struct status *it, u8 *out) {
    if (error) return error;
    if (!out) return -EFAULT;
    u64 words[18] = {it->device, it->file, it->links, it->mode, 0, 0, it->size, 4096, (it->size + 511) / 512,
        seconds_of(it->accessed), nanoseconds_of(it->accessed), seconds_of(it->modified), nanoseconds_of(it->modified),
        seconds_of(it->changed), nanoseconds_of(it->changed)};
    memcpy(out, words, sizeof words);
    return 0;
}

i64 rattle_sys_newfstatat(i64 directory, i64 name, i64 out, i64 flags, i64 e, i64 f) {
    struct status it;
    i64 error = find_status(directory, (const char *)name, flags, &it);
    return write_status(error, &it, (u8 *)out);
}
i64 rattle_sys_fstat(i64 file, i64 out, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_newfstatat(file, 0, out, 0x1000, 0, 0); }
i64 rattle_sys_stat(i64 name, i64 out, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_newfstatat(-100, name, out, 0, 0, 0); }
i64 rattle_sys_lstat(i64 name, i64 out, i64 c, i64 d, i64 e, i64 f) { return rattle_sys_newfstatat(-100, name, out, 0x100, 0, 0); }

i64 rattle_sys_statx(i64 directory, i64 name, i64 flags, i64 mask, i64 out, i64 f) {
    struct status it;
    i64 error = find_status(directory, (const char *)name, flags, &it);
    if (error) return error;
    if (!out) return -EFAULT;
    struct { i64 seconds; u32 nanoseconds, spare; } time;
    u8 *to = (u8 *)out;
    memset(to, 0, 256);
#define PUT(at, type, value) do { type v = (type)(value); memcpy(to + (at), &v, sizeof v); } while (0)
#define PUT_TIME(at, value) do { time.seconds = seconds_of(value); time.nanoseconds = nanoseconds_of(value); \
        time.spare = 0; memcpy(to + (at), &time, sizeof time); } while (0)
    PUT(0, u32, 0xfff);
    PUT(4, u32, 4096);
    PUT(16, u32, it.links);
    PUT(28, u16, it.mode);
    PUT(32, u64, it.file);
    PUT(40, u64, it.size);
    PUT(48, u64, (it.size + 511) / 512);
    PUT_TIME(64, it.accessed);
    PUT_TIME(80, it.created);
    PUT_TIME(96, it.changed);
    PUT_TIME(112, it.modified);
    PUT(136, u32, it.device >> 16);
    PUT(140, u32, it.device & 0xffff);
    return 0;
}

i64 rattle_sys_getdents64(i64 number, i64 buffer, i64 size, i64 d, i64 e, i64 f) {
    struct file *it = hold(number);
    if (!it) return -EBADF;
    if (it->kind != DIRECTORY) {
        let_go(it);
        return -ENOTDIR;
    }
    AcquireSRWLockExclusive(&it->lock);
    i64 used = 0;
    if (!it->entries && !(it->entries = malloc(ENTRIES))) used = -ENOMEM;
    while (used >= 0) {
        if (!it->next) {
            BOOL good = GetFileInformationByHandleEx(it->handle,
                it->is_started ? FileIdBothDirectoryInfo : FileIdBothDirectoryRestartInfo, it->entries, ENTRIES);
            if (!good) {
                if (GetLastError() != ERROR_NO_MORE_FILES && !used) used = last();
                break;
            }
            it->is_started = TRUE;
            it->next = (FILE_ID_BOTH_DIR_INFO *)it->entries;
        }
        FILE_ID_BOTH_DIR_INFO *entry = it->next;
        int units = entry->FileNameLength / 2;
        int length = WideCharToMultiByte(CP_UTF8, 0, entry->FileName, units, NULL, 0, NULL, NULL);
        u16 record = (u16)((19 + length + 1 + 7) & ~7);
        if (used + record > (u32)size) {
            if (!used) used = -EINVAL;
            break;
        }
        u8 *to = (u8 *)buffer + used;
        memset(to, 0, record);
        used += record;
        u64 file = entry->FileId.QuadPart;
        i64 next = 1;
        memcpy(to, &file, 8);
        memcpy(to + 8, &next, 8);
        memcpy(to + 16, &record, 2);
        BOOL is_link = (entry->FileAttributes & FILE_ATTRIBUTE_REPARSE_POINT)
            && (entry->EaSize == IO_REPARSE_TAG_SYMLINK || entry->EaSize == IO_REPARSE_TAG_MOUNT_POINT);
        to[18] = is_link ? 10 : entry->FileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 4 : 8;
        WideCharToMultiByte(CP_UTF8, 0, entry->FileName, units, (char *)to + 19, length, NULL, NULL);
        it->next = entry->NextEntryOffset ? (FILE_ID_BOTH_DIR_INFO *)((char *)entry + entry->NextEntryOffset) : NULL;
    }
    ReleaseSRWLockExclusive(&it->lock);
    let_go(it);
    return used;
}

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

i64 rattle_sys_ioctl_tcgets(i64 number, i64 b, i64 out, i64 d, i64 e, i64 f) {
    struct file *it = hold(number);
    if (!it) return -EBADF;
    DWORD mode;
    i64 result = GetConsoleMode(it->handle, &mode) ? 0 : -ENOTTY;
    let_go(it);
    if (!result && out) memset((void *)out, 0, 36);
    return result;
}

i64 rattle_sys_ioctl_tiocgwinsz(i64 number, i64 b, i64 out, i64 d, i64 e, i64 f) {
    struct file *it = hold(number);
    if (!it) return -EBADF;
    CONSOLE_SCREEN_BUFFER_INFO info;
    BOOL good = GetConsoleScreenBufferInfo(it->handle, &info);
    let_go(it);
    if (!good) return -ENOTTY;
    u16 size[4] = {(u16)(info.srWindow.Bottom - info.srWindow.Top + 1), (u16)(info.srWindow.Right - info.srWindow.Left + 1)};
    memcpy((void *)out, size, sizeof size);
    return 0;
}

// ---- Entry ----

// Where the strings of the arguments start, where those of the environment start
// and where they end. Then the same for the list of their addresses, in which a
// null ends each half.
i64 rattle_input_bounds[6];

int rattle_main(void);

struct strings { char *bytes, **addresses; u64 size, count; };

static void add_string(struct strings *to, const wchar_t *text, int units) {
    int size = WideCharToMultiByte(CP_UTF8, 0, text, units, NULL, 0, NULL, NULL);
    if (to->bytes) {
        WideCharToMultiByte(CP_UTF8, 0, text, units, to->bytes + to->size, size, NULL, NULL);
        to->bytes[to->size + size] = 0;
        to->addresses[to->count] = to->bytes + to->size;
    }
    to->size += size + 1;
    to->count++;
}

static void add_inputs(struct strings *to, int count, wchar_t **arguments, const wchar_t *variables) {
    for (int i = 0; i < count; i++) add_string(to, arguments[i], (int)wcslen(arguments[i]));
    if (to->bytes) {
        rattle_input_bounds[1] = (i64)(to->bytes + to->size);
        rattle_input_bounds[4] = (i64)(to->addresses + to->count + 1);
    }
    to->count++;
    // Windows keeps the current directory of each drive in variables named `=C:`.
    for (const wchar_t *it = variables; *it; it += wcslen(it) + 1) if (*it != '=') add_string(to, it, (int)wcslen(it));
    to->count++;
}

static DWORD WINAPI run(void *unused) {
    reserve_stack_guard();
    return rattle_main();
}

int main(void) {
    static const DWORD standard[] = {STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, STD_ERROR_HANDLE};
    AddVectoredExceptionHandler(0, on_fault);
    SetErrorMode(SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX);
    SetConsoleOutputCP(CP_UTF8);
    for (int i = 0; i < 3; i++) {
        HANDLE it = GetStdHandle(standard[i]);
        // Closing a descriptor must not close the handle that a stop reports to.
        if (it && it != INVALID_HANDLE_VALUE
            && DuplicateHandle(GetCurrentProcess(), it, GetCurrentProcess(), &it, 0, FALSE, DUPLICATE_SAME_ACCESS))
            files[i] = new_file(it, STREAM, i ? 1 : 0);
    }

    int count;
    wchar_t **arguments = CommandLineToArgvW(GetCommandLineW(), &count);
    wchar_t *variables = GetEnvironmentStringsW();
    if (!arguments || !variables) return 127;
    struct strings it = {0};
    add_inputs(&it, count, arguments, variables);
    it.addresses = calloc(it.count, sizeof *it.addresses);
    it.bytes = malloc(it.size + 1);
    if (!it.addresses || !it.bytes) return 127;
    it.size = it.count = 0;
    add_inputs(&it, count, arguments, variables);
    rattle_input_bounds[0] = (i64)it.bytes;
    rattle_input_bounds[2] = (i64)(it.bytes + it.size);
    rattle_input_bounds[3] = (i64)it.addresses;
    rattle_input_bounds[5] = (i64)(it.addresses + it.count);

    // The linker's stack size would also apply to the threads of the system.
    HANDLE thread = CreateThread(NULL, (SIZE_T)1 << 30, run, NULL, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    DWORD status = 127;
    if (!thread) return 127;
    WaitForSingleObject(thread, INFINITE);
    GetExitCodeThread(thread, &status);
    TerminateProcess(GetCurrentProcess(), status);
    return 0;
}

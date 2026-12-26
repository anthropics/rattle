// Check the unoptimized programs for leaked buffers and file handles,
// including on early returns.
#define rt_allocate heap_allocate
#define rt_release heap_release
#define rt_file_open file_open
#define rt_file_close file_close
#include "../runtime.c"
#undef rt_allocate
#undef rt_release
#undef rt_file_open
#undef rt_file_close

#ifndef EXPECTED_LIVE
#define EXPECTED_LIVE 0
#endif

static size_t live, files;

uint8_t *rt_allocate(size_t size) {
    uint8_t *p = heap_allocate(size);
    ++live;
    return p;
}

uint32_t rt_release(uint8_t *p) {
    if (!live || !heap_release(p)) ExitProcess(260);
    --live;
    return 1;
}

uint32_t rt_file_open(const uint8_t *path, size_t length, uint32_t mode, uintptr_t *out) {
    uint32_t error = file_open(path, length, mode, out);
    if (!error) ++files;
    return error;
}

uint32_t rt_file_close(uintptr_t file) {
    if (!files || file_close(file)) ExitProcess(262);
    --files;
    return 0;
}

extern int entry(void);

int checked_entry(void) {
    int code = entry();
    if (files) return 263;
    return live != EXPECTED_LIVE ? 261 : code;
}

// Run the unoptimized decoder with the normal Windows heap bindings and
// check that every successful allocation is released, even on errors.
#define rt_allocate heap_allocate
#define rt_release heap_release
#include "../runtime.c"
#undef rt_allocate
#undef rt_release

static size_t live;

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

extern int entry(void);

int checked_entry(void) {
    int code = entry();
    return live ? 261 : code;
}

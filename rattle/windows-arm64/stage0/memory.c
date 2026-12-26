// Freestanding support for LLVM's bulk operations and aggregate copies.
// Compile with -ffreestanding -fno-builtin to avoid recursive library calls.
#include <stddef.h>
#include <stdint.h>

void *memcpy(void *restrict dst, const void *restrict src, size_t count) {
    unsigned char *out = dst;
    const unsigned char *in = src;
    for (size_t i = 0; i < count; ++i) out[i] = in[i];
    return dst;
}

void *memmove(void *dst, const void *src, size_t count) {
    unsigned char *out = dst;
    const unsigned char *in = src;
    if ((uintptr_t)dst <= (uintptr_t)src) {
        for (size_t i = 0; i < count; ++i) out[i] = in[i];
    } else {
        for (size_t i = count; i; --i) out[i - 1] = in[i - 1];
    }
    return dst;
}

void *memset(void *dst, int byte, size_t count) {
    unsigned char *out = dst;
    for (size_t i = 0; i < count; ++i) out[i] = (unsigned char)byte;
    return dst;
}

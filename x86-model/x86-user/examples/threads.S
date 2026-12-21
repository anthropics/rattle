# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Each of two threads increments a counter ten times. Exits with the count: 20, or 0 if clone fails.
        .include "elf.inc"
        .set COUNTER, DATA
        .set DONE, DATA + 64
start:  mov edi, 0x10F00                        # share memory, files and handlers; be a thread
        mov esi, DATA + 4096                    # the new thread's stack
        mov eax, 56                             # clone
        syscall
        test rax, rax
        js exit
        mov ecx, 10
count:  lock inc dword ptr ds:[COUNTER]
        dec ecx
        jnz count
        mov edi, DONE
        test rax, rax
        jz child
        xor esi, esi                            # wait while DONE is zero, with no time limit

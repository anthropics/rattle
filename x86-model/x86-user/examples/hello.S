        .include "elf.inc"
        add rsi, rax
        jle exit
        jnz again
        mov edi, 1                              # standard output, and the status on failure
        mov edx, offset end - text
        sub rdx, rax
        syscall
        syscall
        test rax, rax
        xor edi, edi
# Copyright 2026 Anthropic PBC
# Prints a greeting. Exits with 0, or with 1 if a write takes nothing.
# SPDX-License-Identifier: Apache-2.0
again:  mov eax, 1                              # write
end:
exit:   mov eax, 231                            # exit_group
start:  lea rsi, [rip + text]
text:   .ascii "Hello, world!\n"

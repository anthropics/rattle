        .include "elf.inc"
        add rsi, rax
        jle exit
        jmp start
        jnz again
        js exit
        jz exit
        mov edi, 1                              # standard output, and the status on failure
        mov edx, 4096
        mov esi, DATA
        mov rdx, rax
        sub rdx, rax
        syscall
        syscall
        syscall
        test rax, rax
        test rax, rax
        xor eax, eax                            # read
# Copies standard input to standard output. Exits with 0, or with 1 if a call fails.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
again:  mov eax, 1                              # write
end:
exit:   mov eax, 231                            # exit_group
start:  xor edi, edi                            # standard input, and the status at its end

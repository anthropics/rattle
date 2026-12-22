        .include "elf.inc"
        .set COUNTER, DATA
        .set DONE, DATA + 64
        dec ecx
        jmp join
        jne exit
        jnz count
        js exit
        jz child
        mov eax, 202                            # futex
        mov eax, 202                            # futex
        mov eax, 231                            # exit_group
        mov eax, 56                             # clone
        mov eax, 60                             # exit this thread
        mov ecx, 10
        mov edi, DONE
        mov edx, 1
        mov esi, 1                              # wake one waiter
        mov esi, DATA + 4096                    # the new thread's stack
        syscall
        syscall
        syscall
        syscall
        syscall
        test rax, rax
        test rax, rax
        xor edi, edi
        xor edx, edx
        xor esi, esi                            # wait while DONE is zero, with no time limit
        xor r10d, r10d
# Copyright 2026 Anthropic PBC
# Each of two threads increments a counter ten times. Exits with the count: 20, or 0 if clone fails.
# SPDX-License-Identifier: Apache-2.0
child:  mov dword ptr [rdi], 1
count:  lock inc dword ptr ds:[COUNTER]
end:
exit:   mov edi, ds:[COUNTER]
join:   cmp dword ptr [rdi], 0
start:  mov edi, 0x10F00                        # share memory, files and handlers; be a thread

# x86-64

What one instruction does, by the x86 model's own definition, and why a process on that model behaves like the threads of `../threads`. Only `specs/Subset.antt`, the instructions that an executable may run and what AVX-512 needs of the host, is trusted.

## Big ideas

- **A backend sees whole instructions and virtual addresses.** `Step` hides page tables, torn accesses and restarts after a page fault.
- **An instruction runs under rights.** It may touch only the bytes that they grant, and under atomic rights it makes exactly one access.
- **The instructions are already proved.** `compiler/backend/x86/theory/performs` ties each `Inst` to the model, so a backend reasons only about its `exec`, a function on numbers.

## Reading order

| File | What it has |

# Lemmas about the x86 model

The backends reason about numbers, a flat memory and whole instructions. The model of x86-64 and Linux has bit vectors, page tables and instructions that can stop halfway. These libraries connect the two. They are untrusted, and cover what the compiler emits: 64-bit user code, up to AVX2, and the AVX-512 of an `asm fn`.

| Library | What it shows |
|---|---|
| `words` | The model's bit vectors, integers and lists are the numbers and lists of `compiler/lemmas` |
| `arithmetic` | Its integer and vector operations, and their flags, are our functions on numbers |
| `floats` | Its float operations are `RattleIeee`'s |

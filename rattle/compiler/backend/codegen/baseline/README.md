














# The baseline generator
## What is proved
## What it refuses
## What its code does as it starts
- A coroutine whose body starts with a label other than 0. One that starts with no label is `IllTyped`.
- A generic argument that is read from a `dyn`'s table, the size or alignment of such a witness, and a pointer made from a C function's.
- A generic function lays out the types of all its variables. If one has no layout, it aborts, even if only a branch that isn't taken uses it. MIR says the same (`can_start`). A `size_of` aborts only where it runs. A `with_witness` does this for its own variables.
- An atomic on a generic type. Lowering refuses it first.
- An atomic on more than 8 bytes, which a program can write with `core::operations`, and a `fetch` by an operator that `can_fetch` doesn't name, or by a sum that doesn't wrap.
- An uninitialized constant as an argument that goes by address, if its type is generic or over 16 MiB (`MAX_FIXED_VALUE_BYTES`).
- It may run out of room for tables, as the tables' page lists.
- The frame has room for every branch, with the variables whose types are generic or over 16 MiB, so the stack may overflow there. Only storage that is generic, over 64 KiB (`MAX_FIXED_STORAGE_BYTES`) or aligned to more than 16 bytes waits until it is used.
- Work on lanes of a generic type. A generic count is fine, and so are copies of the whole vector, also to and from an array.
`compile` first guesses: that no `with_witness` needs room, that large values can be built in place, and that a switch can go by an enum's tag. A wrong guess gives `Unsupported`, and it tries again with fewer. The last try, at most the third, has none, so its refusal stands.
`LargeRecipe`, `TooManyMembers` and `BadRepr` come from the recipes that the crate above writes. [The tables' page](../../abi/tables/README.md#limits) has their limits.
It compiles MIR to x86-64 in one pass, and keeps every value in the frame. A generic function has one copy, which reads its table. The other two generators leave it what they decline, so what it refuses gets no code. It also writes every level's thunks and statics.
MIR gives these a meaning, and there is no code for them. We know of no program whose MIR has one.
No contract says when it may refuse. Only tests show that it compiles a valid function, and the list below is read from the code.
These fault in MIR, so no proved program runs one.
With `proved_only`, the code that `compile` gives meets `IsCompiled`. It doesn't panic. It may run out of memory or not end.
| `IllTyped` | MIR that is ill typed, even where it doesn't run, or typed only for some generic arguments, such as a sum of two `T`s. Not all such MIR is refused. A failed check of the generator's own slots gives it too |
| `LargeCode` | A function, a thunk or the start code is over 2 GiB |
| `LargeFrame` | The fixed part of a frame is over 2 GiB (`MAX_OFFSET`), or may be: a function or a call has 2^27 arguments, or a thunk about 2^26 |
| `LargeStatic` | A static is over `MAX_IMAGE_BYTES` |
| `LargeTable` | There are more than `MAX_TERMS` generic parameters, terms of a scope, slots, or methods or parts of a `dyn` |
| `LargeType` | A function with no generic parameters has a variable or a result with no layout, or a term with no value, even where it doesn't run. The same goes for a static's value |
| `MissingSignature` | The caller left out a function that `generic_callees` lists |
| `refinement/` | The ABI (`specs/Convention`), the code that each part of MIR gets (`specs/Internal`), and the proof that this code refines the MIR |
| `Refusal` | When |
| `src/`, `specs/`, `proofs/` | The generator, and the proof that it writes that code. Read `specs/Compiled` first |
| `tests/` | The size and shape of code, runs against the interpreter, and the programs that other backends' tests use |
| `Unproved` | With `proved_only`: a fold of lanes by a comparison, or work on lanes of a generic type |
| `Unsupported` | The cases below |
| Folder | What it has |
|---|---|
|---|---|

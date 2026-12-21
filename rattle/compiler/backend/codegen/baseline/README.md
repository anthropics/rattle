# The baseline generator

It compiles MIR to x86-64 in one pass, and keeps every value in the frame. A generic function has one copy, which reads its table. The other two generators leave it what they decline, so what it refuses gets no code. It also writes every level's thunks and statics.

| Folder | What it has |
|---|---|
| `refinement/` | The ABI (`specs/Convention`), the code that each part of MIR gets (`specs/Internal`), and the proof that this code refines the MIR |
| `src/`, `specs/`, `proofs/` | The generator, and the proof that it writes that code. Read `specs/Compiled` first |
| `tests/` | The size and shape of code, runs against the interpreter, and the programs that other backends' tests use |

## What is proved

With `proved_only`, the code that `compile` gives meets `IsCompiled`. It doesn't panic. It may run out of memory or not end.

No contract says when it may refuse. Only tests show that it compiles a valid function, and the list below is read from the code.

## What it refuses

`compile` first guesses: that no `with_witness` needs room, that large values can be built in place, and that a switch can go by an enum's tag. A wrong guess gives `Unsupported`, and it tries again with fewer. The last try, at most the third, has none, so its refusal stands.

| `Refusal` | When |
|---|---|
| `LargeFrame` | The fixed part of a frame is over 2 GiB (`MAX_OFFSET`), or may be: a function or a call has 2^27 arguments, or a thunk about 2^26 |
| `LargeCode` | A function, a thunk or the start code is over 2 GiB |
| `LargeType` | A function with no generic parameters has a variable or a result with no layout, or a term with no value, even where it doesn't run. The same goes for a static's value |
| `LargeStatic` | A static is over `MAX_IMAGE_BYTES` |

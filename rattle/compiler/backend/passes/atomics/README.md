# Plain accesses in a program with one thread

In a whole program that never starts a thread, a `swap`, `fetch` or `compare_exchange` of an integer may become a load, some arithmetic and a store. The executable is still `IsBuiltFrom` the original.

`pass` has the pass, which `../../build` runs at O3.

## What a pass has to ensure

`IsMadePlain`, in `theory/src/Plain.antt`, has the three shapes.

- **No function spawns, and any foreign code `IsTame`.** So unreachable functions should be dropped first.
- **The type is a written integer.** A new local of a generic type could lack a layout.
- **A function with a `with_witness` gets no new locals,** since that scope's variables are numbered on from the function's.


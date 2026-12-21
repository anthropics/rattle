






# Objects
## Big ideas
## How it differs from `specializing`
- **A session compiles only what an edit reaches** (`kept.rt`), and keeps the rest.
- **A thread that passes a function still reads it,** so that it can help with the instances that it calls.
- **A try that fails is made again with less** (`tries.rt`): without exposed copies, and then without specializing. One thread finds the error, so that it doesn't depend on timing.
- **The first thread to ask for an item or an instance compiles it** (`claims.rt`). Its code shouldn't depend on the thread, so the object shouldn't either, though [at O3 it sometimes has](../../passes/optimize/README.md).
`../specializing` does the same work under a theorem. Both use the specializer's session, schedule and `Visitor`.
This compiles a crate, or the top of a program, to an object, for a build with no verdict. It is proved not to panic. No theorem covers the code that it emits, so it is trusted wherever such a build is run.
| `lib.rt` | The entries |
| `linking.rt`, `declaring.rt`, `shelves.rt` | The object's order, imports and roots |
| `optimize.rt` | A crate at O3 |
| `tries.rt`, `build.rt` | The tries, and what the threads of one share |
| `worker.rt`, `emitter.rt` | One thread's walk, and the definitions that it makes |
| Between builds | Instances and code are kept | Nothing is kept |
| File | What it has |
| Order of functions | Over positions, on threads | Over ids, proved to be a permutation |
| Two instances with one id | Found while claiming | Found by the last comparison |
| What is lent | Bodies, with headers and linked functions | Units of a proved library |
| | Here | There |
|---|---|
|---|---|---|

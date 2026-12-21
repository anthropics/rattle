# MIR's semantics

MIR is the language that source is lowered to, proved in and compiled from. These libraries say what a MIR program does. In each, the definitions in `src/` are trusted, and AnTT checks `src/Proofs/` and `tests/`.

## Big ideas

- **A local is a value, and memory is bytes.** A layout converts between the two. Enums use niches, and each byte of a pointer carries its provenance. A stored value loads back, and a copy only loses information, though a `maybe_nan`'s NaN may change its bits.
- **Generic code isn't copied.** It takes types, constants and witnesses as arguments, and builds more from them. A witness is the impl that meets a bound, and a table is a witness at run time.
- **No constant is computed at run time.** An impl's constant is a read-only static, or is forwarded from one of its own parameters: a witness's constant, or a const argument. So reading one is a load.
- **The target is a parameter.** It gives a pointer's size and alignment, the largest alignment of an integer, the byte order, the widest atomic, which fetches are one instruction, and the page size, which a backend has to check at entry. It also says whether there are system calls, mapping, threads and thread locals. The [type checker](../guarantees/typecheck/README.md) refuses one that the target lacks, and using it faults. The exception is a panic's `report`, a system call that every target has. Nothing holds foreign code to that. A crate may list the targets that it supports. The default, and the only one so far, is `x86_64-linux`.
- **Arithmetic has a mode.** `strict` faults on integer overflow or a NaN, `wrapping` wraps an integer, `saturating` clamps one, and `any_nan` is float arithmetic that may give any NaN. The type `maybe_nan` has one NaN with no bits, so its arithmetic is total and deterministic. That NaN gets bits when it becomes bytes, or from `choose_bits`.
- **A function means a tree.** Its nodes are choices, operations and calls, and its leaves return or fault. A call is just a node, so a function's tree doesn't depend on any other body.
- **A fault is undefined behavior,** which a proof has to rule out. An ill-typed statement faults too. An abort is defined, and says why it happened.
- **MIR has no files or processes.** A platform describes each of its system calls: the memory that it touches, and what it may answer. A call is two steps, a request and a reply, each with an event in the trace. So calls can overlap, and a read can return what a write that is still under way has sent.
- **The machine picks addresses,** so a proof has to cover every placement. A pointer reaches only the allocation, or block, that it came from.
- **One machine interleaves the threads' trees.** Each thread has a view, which is the set of accesses that it has seen. An access that conflicts with an unseen one is a race.
- **Termination has a precondition on the run,** usually that it is fair: no thread stays runnable without moving, and no atomic write is passed over forever. A deadlock is a fair run that never ends.
- **Much is left to libraries.** MIR has no lifetimes, drops, closures, `Box`, allocator or `join`.

## Reading order

| Library | Depends on | Read | Then skim |
|---|---|---|---|
| `integers` | | | `Integer` |
| `ieee` | `integers` | `Float`, `Round` | `Arithmetic`, `Compare`, `Convert`, `Bits` |
| `language` | `ieee`, `integers` | `Syntax`, `Target`, `Types`, `Value`, `Floats`, `Bytes`, `Layout` and its parts, `MemoryOp` | `Operators`, `Bits`, `Options`, `Limits` |
| `trees` | | `Node`, `Tree` | `Tree/Encoding` |
| `denotation` | `language`, `trees` | `Operations`, `Constants`, `Tables`, `Denotation`, `Platform`, `Program` | `Context`, `Expressions`, `Intrinsics`, `Vectors`, `Sha256`, `Bulk`, `Coroutine` |
| `memory` | `language` | `Result`, `Memory` | `ThreadLocals` |
| `machine` | All of those | `History`, `World`, `Machine`, `Fairness` | `Statics`, `Thread` |

## Vectors

A vector has a type of its own, so a backend needn't guess which arrays belong in vector registers. It is aligned to its size, so unaligned code uses an `unaligned` place. Its lanes are scalars. A mask can be `bool` lanes, integers' top bits, a number's bits or a count, since processors have each. The number of lanes is part of its type, and can be a const parameter. `each_lane` runs a scalar operation in every lane, so vectors need almost no arithmetic of their own. A fault in any lane is a fault, even if a `select` then discards that lane. So such code uses `wrapping`, `any_nan` or `maybe_nan` lanes, or selects safe operands first.

A `simd` type whose count isn't a power of two, or whose lanes aren't scalars, has no layout.

The type checker takes an operation on vectors at any count, but only at a concrete lane type, unless it converts to or from an array. A backend splits a vector that is wider than its registers. We expect the operations to map as follows, but no backend targets these. SSE, AVX2 and NEON are closest to wasm's column.

| MIR | AVX-512, with BW and VBMI | wasm | SVE, at a fixed width |
|---|---|---|---|
| A vector of `bool`s | A mask register | A vector of all-ones and zero lanes | A predicate register |
| `select` | A blend | `bitselect` | `sel` |
| `shuffle`, `shuffle_by` | A two-source permute | A byte `shuffle`, or two `swizzle`s | Two `tbl`s |
| `swizzle` | A masked permute | `swizzle` | `tbl` |
| `to_bitmask` | `kmov` | `bitmask` | A short sequence |
| The SHA-256 steps | The SHA extension | Plain code | The SHA-2 extension |
| Gather and scatter | One instruction, for lanes of 32 bits or more | A branch for each lane | The same as AVX-512 |
| Masked load and store | One instruction | A branch for each lane | One instruction |

## Details and limits

- An integer's overflow or division by zero, and a cast that changes the number, are undefined. Wrapping and truncating have to be asked for.
- A NaN that comes out can be any NaN. Nothing is promised about its payload or quiet bit.
- A cast between a float and an integer takes only whole numbers other than -0, up to 2^24 for `f32` and 2^53 for `f64`. Other casts round, truncate or saturate.
- A float's `%`, `mul_add` and `to_whole`, and 128-bit division and float casts, aren't instructions on every processor, so a backend needs proved helpers for them. Some other operations need a test around their instruction, such as a wrapping `MIN / -1`.
- Of two zeros, a float's `min` and `max` give the first.
- `language/src/Layout/Rules.antt` chooses tags and niches. None is wider than 8 bytes, even in an enum whose fields are all aligned to 16.
- MIR never reorders fields: a type's `repr` gives their order. So foreign code may lay out the same type differently, as with a few enums that have several fields in a variant. Generic foreign types will be opaque.
- A type that's larger than the largest `isize`, or nested more than the build's `max_type_depth` deep, has no layout. Using one aborts at run time, but faults in a static, a thread local or a `dyn`'s size.
- There is no life before or after `main`. A thread local has no destructor, just as a static has none, and no hook runs when a thread or the program ends.

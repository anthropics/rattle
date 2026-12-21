# Rattle's logic

Each library's `src/Lib.antt` lists its modules in reading order.

| Library | What it holds |
|---|---|
| [`semantics`](semantics/README.md) | What a MIR program does |
| [`guarantees`](guarantees/README.md) | What is proved of a whole program |
| `assertions`, `triples`, `ownership`, `specs`, `descriptions`, `generated` | The [definitions](#what-to-read) that a crate's theorem is stated in |
| `sep` | The rules of the separation logic, and its adequacy |
| `types` | The rules for lifetimes, borrows and ownership |
| `contracts` | The rules for calls and witnesses, and linking |
| [`statements`](statements/README.md) | Goals, and the theorems that join their proofs |
| `glue` | What else the compiler's terms cite |
| [`typing`](typing/README.md) | The rules that prove safe code |
| [`coroutines`](coroutines/README.md), [`futures`](futures/README.md) | Proving a body that yields as straight-line code |
| [`checker`](checker/README.md) | Checking a generated derivation |
| [`reordering`](reordering/README.md) | A claim also holds with each `close` counted at its request |
| `floats` | A float's value in AnTT's reals, rounding, and bounds on rounding errors |
| [`assembly`](assembly/README.md) | Writing an `asm fn`'s code, and proving it |
| [`routines`](routines/README.md), `swapping` | A program's theorem with an `asm fn`'s code in it |
| [`foreign`](foreign/README.md) | A program's theorem, given its foreign functions' contracts |
| `linux` | Linux's system calls, and the host that programs link with |

All of the logic beyond the choice tree, its folds and the form of a spec may still change.

## Big ideas

- **A function means a tree, and its contract is a spec, which is any predicate on its run.** A run is the tree with its calls left open, and the ownership that its signature gives. `requires` and `ensures` are sugar for `partial`, and each triple read off a spec is a row that callers may pick. What a thread owes and its shares of the right to start endless threads are one value, its account. `partial` and `total` leave it alone. A function that returns or takes a guard or a handle writes a triple whose conditions also bind the account, before and after the call. A crate can export only rows that its specs imply. Generic code is proved once for `partial` and `total` alike.
- **The logic knows no system call by name, but for a panic's `report`.** It keeps a log of requests and replies, and one rule extends it by the caller's own ghost step for each. Most contracts and claims read only its completed calls, through `calls_of`. Reading, writing, errors and descriptors are defined by libraries. A crate states the calls that it makes, and the link checks them against the host's table.
- **The log is shared out among sessions.** An invariant owns it. The `io` clauses own session 0 and the right to start others, and a value such as a `File` owns one of those, which it may end for good. An `always io` holds of the log after each call of its function, and of the sessions that the function starts.
- **Exiting and IO with no spec are permissions in a signature.** A function in source has them only if it is `#[unconfined]`. Detaching a thread is a third, which only a handwritten contract asks for. Whoever makes a witness shows them, so generic code and `dyn` never mention them.
- **A triple can say which operations its code may perform.** Panics, running out of heap, spawns, system calls, mapping, remapping and unmapping pages, waits and wakes each need the triple's permission, and a callee or a new thread does only what its caller may. By default a triple permits them all.
- **Assertions depend on what a thread has seen.** So memory changes hands only through a release and an acquire, even at the end of a lifetime.
- **Borrows and invariants store formulas, and formulas name types and specs.** So a type can recur through a lock or a `dyn`, with no step index.
- **Each thread reads a formula as its own.** Only a type's definition says "this thread", as `Cell`'s sharing does. An impl of `Send` or `Sync` owes that every thread reads the definition alike, and a spawn passes only such formulas.
- **A `&mut` has a ghost name that tracks its value.** Its lender learns the last value, with no prophecy.
- **Sharing is delayed.** A shared place stays a full borrow until someone looks into it, so no spec has to pass a type's laws. At any type, `shared_place` shows that it is aligned.
- **A proof sees its callees' contracts and never their bodies.** One theorem links the crates. Termination needs a measure that falls at each call.
- **A promise binds whoever makes it.** A thread that owes a wake-up, such as for a lock that it holds, can't loop, recur, wait or hang freely, even in partial code. So on a fair run with finitely many setbacks a total call returns unless the program ends, whatever `main` and the other threads claim.
- **Any code may start a thread that never ends, but `main` has to account for it.** A spawn leaves a share of `running` in the child's name, and the child gets it out only by binding itself to end. `main` hands in the whole when it returns, or at its start if it is a total `main` in source. So on such a run every thread returns once `main` has, unless the program may detach.
- **A crate is proved for every valid target.** It states anything more that it needs, such as aligned atomics or a platform's system calls. `core` needs 64 bits, so today every program that uses it does.
- **The logic is generic in a universe level.** Clauses, ghost parameters and the predicates in a type's name are at that level or lifted to it, and all crates link at one level. An item with further levels is proved once for all of them. No term ranges over levels, so the link adds it at each list of levels that the program uses (`statements/src/Linking/Instances.antt`).

## What to read

**A program's theorem** is in [`guarantees`](guarantees/README.md). Its README lists what it trusts, which includes parts of `generated`, but not the triple. It covers only `main`'s contract.

**A crate's theorem** covers every other contract, and is stated in the logic. Nearly all of its meaning comes from these libraries. In reading order:

| Library | What it defines |
|---|---|
| `assertions` | Assertions and ghost state |
| `triples` | The triple, and the machine's state as an assertion |
| `ownership` | Lifetimes, borrows, what a type owns, and how a clause reads a value |
| `specs` | Specs, calls, bounds and markers |
| `linux/signatures`, `linux/inputs` | How a crate describes each system call, and what Linux gives a program at launch |
| `descriptions` | What the compiler's description of a function, a type or a crate means |
| `generated` | What a header in source means |

A few of their definitions are built from a proof. Most such lemmas are in those libraries' `Proofs/`, which a reader can skip; `specs`' has the first rules of the separation logic, and in `SepScript` the proof mode's steps, such as `have` and `update`. `triples` also cites `NoneBelow` and `All`, from the semantics' `Proofs/`. `//logic/generated:trusted_test` lists the files that do either, and fails on any other.

The theorem also depends on:

- Whatever else its specs cite, or those of a crate below it. The library's stay within these, but for `core`'s bounds on rounding errors, which cite `floats`' `Value` and `Rounds` and so trust what those import. `core`'s `Element` also cites `coded_by_model`, in `types/src/Rules/Algebras.antt`.
- What its statics' descriptions cite, such as `sep`'s `repeated` in `heap`'s. The crate's proof checks each description's type and first value against the static's MIR.
- The `pub from` lines of `glue`, through which the compiler names many of these definitions.
- The data in a few records of `glue` that also hold long proofs, and what that cites there: `proved_copy`, `tuple_copies`, `tuple_uses` and `rule_by_fields`.
- For a library, the check that its MIR is well typed: `TypedCrate`, in `statements/src/Linking/Headers.antt`, and what that cites. A program's verdict doesn't trust it.
- [`assembly`](assembly/README.md), and `swapping`'s `stub_uses`, for an `asm fn`.
- Each `impl Owns` that it mentions. No law constrains how one decodes a value.
- The descriptions and readers that the compiler writes for it.

The theorem names only the contracts that the crate exports. Any other is stated by its function's goal, `GoalOf` in `generated/src/Linking.antt`, and by what `ranked` in `glue/src/Linking.antt` makes of the goal's proof.

The compiler refuses any other text of the logic, so editing it rebuilds the compiler. The exceptions are `checker`, `reordering`, `linux/descriptors`, `linux/host` and AnTT's `text`, which a build may replace, along with what a spec cites from them. `//bazel:stated_logic` has the list.

Adequacy ties the triple to the machine through `main`, and through each call whose every row gives a total row's precondition (`contracts/src/Returning.antt`), or that of a row within a limit (`contracts/src/Limits.antt`).

**Twelve tests of the hard parts** conclude the same `IsCorrect`, in `contracts/tests/src/HardParts.antt`. They run on a toy Linux and have no headers, so they aren't `IsVerified`. The server has a partial `main` and the allocator's test leaves an endless thread behind, so that their total calls return is a second theorem, `AlwaysReturns`.

**The other tests in `contracts`** stop at the lemma before it, `IsAdequate` in `contracts/src/Main.antt`. To believe one, read that, `contracts/src/{Program,Crate}.antt`, `sep/src/Conclusion.antt`, `specs/src/{Spec,Forms/Header,Termination}.antt`, `triples/src/{Outside,Fold}.antt` and `semantics`. Read the claim's `Outside` too, since nothing checks which calls it assumes to return. It also uses `sep`'s `Cost.raised` and `triples`' `Memory.{Protocol,Permissions}`. Its fields `specs` and `marked` alone are stated in the logic, so they mean only what the triple does. If the executable lists `rules`, those decide which types are `Send` and `Sync` in its specs; otherwise the specs hold whichever are.

AnTT checks the rest, with no axiom and with its native numbers and strings. For the design, read `specs/src/Spec.antt` and `Forms/Header.antt`, `ownership/src/{Formula,Meaning,Stored/World}.antt`, then `triples/src/{Rule,Triple}.antt` and `specs/src/Contract.antt` with `Forms/Picking.antt`.

## Tests

These are under `contracts/tests/src`, in handwritten MIR. Most come with a broken twin, which runs on x86-64. A closed theorem holds on every valid target that has what it needs, or else on three: 32 and 64 bits little-endian, and 64 bits big-endian.

| Part | Folder |
|---|---|
| Guarantees without effect rows | `Termination`, `Effects` |
| Linking crates | `Basics`, `Termination`, `Types/{Vec,Weakening}` |
| Types and contracts by name | `Queue`, `Types/Lender`, `Termination/StoredDrops` |
| Witnesses | `Types/{Traits,Vec,Opened,Constants,Markers}` |
| Specs with several triples and other predicates | `Specs` |
| What a lender gets back | `Types/Lender`, `Queue` |
| `Send` and `Sync` | `Types/SendAndSync`, `Memory/Cells` |
| Borrows under weak memory | `Threads/Sync` |
| Deadlock and waiting | `Threads/{Levels,Waiting,Condvar,Channel,Fifo,Servers}` |
| Joining and detaching | `Threads/Joining`, `Together` |
| Ownership and algebras that an author defines | `Types/{OwnedEnum,Algebras}` |
| Floats and `MaybeNan` | `Floats`, `Numbers` |
| Vectors and wide arithmetic | `Basics/Vectors`, `Numbers` |
| Addresses and niches | `Memory/Addresses`, `Types/{SafeCode,Reprs,Chars}` |
| Statics, the allocator and cells | `Memory/{Heap,Fair,Cells,ReadOnly,Stages}` |
| IO and foreign code | `Io` |
| Async and coroutines | `Async` |
| `impl Trait` | `Types/ImplTrait`, `Async/Woken` |
| Typing rules for safe code | `Types/{SafeCode,Indirect}` |
| Several parts in one program | `Queue`, `Together` |
| A contract in a higher universe | `../../universes`. `tests/programs/levels` is the compiled case |

## Limits

Some of these limit only the handwritten tests in `contracts`. [`guarantees`](guarantees/README.md#limits) lists those of a program's theorem.

### What would need a redesign

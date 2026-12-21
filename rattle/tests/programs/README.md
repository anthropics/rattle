# The programs

Each is ordinary source, and most have variants that must not prove. `variants.sh` checks that each fails for its own reason, and usually that a harmless edit in the same place still proves.

Start with a program's `main`, whose contract is its claim. The build gives an executable only if AnTT proves that the program's MIR meets it. [The backend's theorem](../../compiler/backend/codegen/specs/Program.antt) then says that the executable [meets it too](../../compiler/backend/refinement/linux/specs/Claim.antt), on the model of x86-64 and Linux. A claim to end holds only of fair runs, in which no thread is starved. Any system call may block, so a program that does IO has no such claim.

| Folder | What it shows | Exits with | Must not prove |
|---|---|---|---|
| `quadratic` | Plain floats never give a NaN, and only a `MaybeNan`'s bits are nondeterministic | 3 | The square root of a number that may be negative. That a NaN's sign is clear. |
| `quadratic/solve` | The same formula, for coefficients from its input, up to 2^500 and with `a` not 0 | 0 to 3 | Letting `a` be 0. Claiming another formula. |
| `vec` | Unsafe code, generics compiled once, a returned `&mut`, and termination across crates | 33 | Keeping the old buffer after growing |
| `counter`, `dekker` | Starting and joining threads, atomics and a `Mutex` | 200, 0 | Dekker's lock with only acquire and release |
| `mutex` | A `Mutex` with no level, and no clauses | 0 | Taking it under a lock with a level |
| `endless` | A total function that starts a thread which never ends | 7 | Calling it from a total `main` |
| `queue` | A `&mut` inside a `dyn` closure behind a lock | 15 | Forgetting to spawn a task |
| `assuming` | Calling C, whose contracts the verdict lists as axioms | 42 | Dividing by zero. An import that the build doesn't list, even a dependency's. |
| `importing` | A claim through an import that gives its module terms | 42 | Giving it another term |
| `cat` | A contract about IO, for a run that may never end | 0 | Ignoring a short write |
| `cat/vectored` | The same with `readv` and `writev`, on a list whose length depends on the input | 0 | Ignoring a short write. Listing the wrong buffer. |
| `inputs/echo` | A claim that names the program's arguments | 0 | Skipping an argument. Printing a fixed string. |
| `inputs/variable` | A claim about its environment | 102 | Reading another variable |
| `cp` | A claim about two files | 0 or 1 | Copying a file onto itself. A use after close. Swapping the files. A zero byte in a path. |
| `cp/named` | A claim about files that names the program's arguments | 0 to 2 | |
| `linux/others` | Raw calls with unusual parameters | 42 | `openat2` without `O_NOCTTY`. A message of another size. |
| `linux/unclaimed` | Raw system calls | 42 | A path with no zero. A call from total code. |
| `linux/exists` | A claim about raw calls | 1 | Closing another descriptor. |
| `linux/signals` | Reading a signal while another thread runs | 15 | |
| `linux/sockets` | Raw calls whose buffer's size is in memory, over the loopback | 42 | |
| `linux/options` | A socket's options, by raw calls | 0 | |
| `linux/tcp` | A connection's options, counts and abrupt close, and a thread's name, by raw calls | 0 | |
| `reopen` | One thread drops a file while another opens and writes a second | 0 | |
| `replace` | Renames a file into place only after it has written and closed it | 0 | |
| `replace/durable` | The same, after a sync, with `OpenOptions` and a clock | 0 | Renaming before the sync. Ignoring its failure. |
| `save` | Copies its input to a file, and writes only what a read gave. | 0 or 1 | |
| `head` | Reads its input through a buffer, and prints the first line of all that it read. | 0 or 1 | |
| `printers` | Two threads print with no lock. The claim is of attempts, which may fail. | 0 | |
| `ended` | A session ends, so its one write is all that it made. | 0 | |
| `cancel` | `async`, a borrow across an `await`, pinning and cancellation | 0 | Breaking its `canceled` clause |
| `allocator` | A trait whose methods own memory, and whose impls each say what, also through a `dyn` | 1 | Freeing a block twice. An impl that gives too small a block. A `dyn` whose clauses aren't its hidden type's. |
| `bare` | A program without `std` that picks its global allocator | 5 | |
| `chosen` | A program that picks its global allocator, and allocates in a destructor | 42 | An allocator that calls `Global`. A destructor that doesn't declare `Global`. |
| `noting` | A global allocator in the program's own crate, with a thread local that is destroyed | 7 | An allocator that calls `std`, directly or through another definition, may not end, lends for less than the run or has a heap for each handle. One whose thread local uses `Global` or an `extern "Rattle"` type. One whose static holds an `UnsafeCell` directly. |
| `text` | Showing an integer and parsing it gives it back, and so does pushing and popping a character. Every text is UTF-8. | 42 | Parsing at a type that is too small. Claiming the digits of a padded or hex number. Learning what a `dyn` iterator gives. Making text from bytes that aren't UTF-8. |
| `boxes` | `core`'s `Allocator`, by hand and through a `Box<T, A>`, over the heap and an arena | 7 | Using a freed block. Freeing twice, or with another size, alignment or heap. A box that outlives its arena. An impl that ignores the alignment. |
| `separate` | Separate, pipelined proofs that stop early | 42 | `b`'s old proof, after `a` weakens a contract |
| `reports` | A panic prints, under a claim of no IO. `reports/never` is proved not to panic. | Aborts | |

`steps`, `triples`, `allowing` and `local` are small extra ones. `steps` is proved to end, though it calls through a function pointer, and has a destructor that allocates through one. `triples` shows `spec { λ run. .. }`, which the other clauses are sugar for, `triples/marks` writes each mark as one, and `allowing` limits what a call does. `local` has a thread local, and exits with 42 only if each thread has its own, though its claim is just a bound. `operations` uses MIR's operations from outside `core`. `destructors` has programs whose thread locals have destructors. Start with `initial` and `cache`, which use `thread_local!`. `diamond` and `chain` test the order, and `uses` and `layers` rely on it across crates. `branch` proves that a use which isn't declared is never reached, and `late` makes one and aborts. `nested` takes two locks in a destructor. `levels` has a clause and a ghost parameter in `Type 1`, and items with several levels.

`by_hand` has the worked examples of [the page on proofs by hand](../../docs/BY_HAND.md) and [the reference](../../docs/REFERENCE.md). `hello` prints a line in the dialect. `asm_identity` and `assembly` have an `asm fn`, and `blocks` has an `async` block with clauses. `linear` holds linear items in a container, `migrating` moves futures between threads, and `showing` claims what a `Display` writes.

`macros` shows proofs about code that macros wrote. `impl_trait` shows that a caller's proof needs no edit when the type behind an `impl Trait` changes. [`orders`](orders/README.md) shows named impls, and `keyed` shows invariants that cite a bound, whose members `keyed/bank` picks at run time. `keyed/channel` is a library's channel, over a `KeyedMutex`.

`later` has generic `async fn`s, which another crate runs without seeing their frames.

`forks` has total generic code that forks and joins to any depth, and a join under a lock.


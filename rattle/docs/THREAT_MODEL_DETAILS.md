# Threat model

Rattle defends against a wrong proof. It doesn't defend against a wrong specification, a bug in its own trusted parts, or an attacker on the build machine.

Proofs are about MIR, the compiler's intermediate code, and **only the step from MIR to the executable is proved:**

- **The front end isn't proved correct.** The source language has no formal semantics yet, so the steps down to MIR are best effort, and a verdict is about the MIR. If the front end makes the wrong MIR, the proof is of a different program than the one you wrote.
- **The backend's proof is of its source.** It is about the MIR that the front end makes of the compiler, and the binary that you run is built with no verdict. So that binary is trusted to act as its source does. [A section below](#what-the-compilers-own-proofs-say) has more.

## What a proved build guarantees

Provided that everything under "What is trusted" is right, each run of the executable:

- has no undefined behavior, for any input and any schedule of its threads;
- meets `main`'s contract;
- doesn't panic, if that contract says so;
- ends, if `main` is total and no thread is starved. Any system call that the program makes may block forever, so total code does no IO, except to print a panic. Linux is assumed not to hold up the runtime's own calls.

Undefined behavior here is MIR's, which has no aliasing rules and treats the heap as ordinary library code. So an access past the end of a heap allocation, a use after free or a double free is ruled out by the contracts of `core`, `alloc`, `heap`, `global` and `std`, and not by this list.

Any run may still abort if it runs out of memory, stack, threads or room for generic code's tables, or if it uses a type that is too large or too deeply nested. A `Vec`, or a `Box` from `new_in`, counts as out of memory whenever its allocator refuses. No proof shows that Linux refused anything before an abort for memory or threads. The compiler's theorem also allows a stack overflow at any call, even when the stack has room. So an executable that reports one at once satisfies it. There is no way to state or prove a program's stack requirements.

That happens in practice, and depends on the build. At O3, some short programs overflow at a recursion depth of about 100, where a dev build goes far deeper, and one local array of 5 MB can overflow. In a dev build, a frame grows with its function's length.

A limit on `main` can rule out the abort for memory, and can say which system calls the program's own code makes. That is proved of its MIR, and carries over to its executable, where all overflows look alike. It leaves out the runtime's calls, for memory, threads, startup and the final exit, and a verdict ignores a ban on mapping, spawning or waiting. No limit rules out the abort for a type that is too large or too deeply nested. A limit that allows a panic allows its write to descriptor 2, whichever calls it bans. A limit's words take only the name of a row in our table of calls. But a ban on `write` leaves `writev` and `pwrite64`, and one on `recvfrom` or `accept4` leaves its `_no_address` row, so list the calls that are allowed. Of the executable's requests, a limit fixes only the name and the numbers among its arguments, so one on a path's size or on an address says nothing there. Nothing checks a name that an IO clause or an author's own predicate tests, as with `is_named`.

**So a verdict doesn't show that a program gets anywhere before it runs out of memory or stack.** Only running the verdict's own executable does, since another build may need less stack. This body always runs out of memory, since that length can't fit in a `usize`. So it meets any `ensures`, even as `#[total]`. `tests/programs/variants.sh` proves it in place of a solver that should read three numbers and write a root. A call of `std::alloc::out_of_memory` does the same, and so does endless recursion for a contract that isn't total.

```
let mut all = std::vec::from_elem(0u8, !0);
all.push(0);
let _count = all.len();
0
```

Other functions' contracts are proved only of their MIR, and count only once a proved program uses them. A library may build with some functions unproved, if its rule has `unproved`. One with an `extern` block assumes its functions' contracts, so a false one lets it prove anything. Only an `unsafe` block can have written clauses. But a function with none is still assumed to be safe and, unless it is `#[unconfined]`, not to exit, which can be false too.

A build with `proved = False` guarantees nothing, and safe code in it can corrupt memory. For example, a closure or a returned `impl Trait` can count as `'static` while one of its associated types borrows, and only the prover refuses the use after free that this allows. A program that foreign code calls needs such a build. `rattle_join` always makes one, and checks no proof, even if its crate doesn't say `proved = False`. Every step but the verdict refuses to write an executable without `--unproved`.

A proved executable runs [an `asm fn`](../logic/assembly/README.md)'s machine code, and not its body, unless the code needs AVX-512 and its crate isn't built for that. The guarantees above are proved with that code in the program. Only the function's contract relates it to the body. The code can use the bits of a NaN that it computes, so a verdict may rest on which NaN the processor makes. For FMA and AVX-512 on AMD's processors, our model assumes that this is Intel's choice (its notes N28 and N30).

The exact statement about MIR is in [`logic/guarantees`](../logic/guarantees/README.md), or with an `asm fn`'s code in [`logic/routines`](../logic/routines/README.md).

## What the compiler's own proofs say

Each crate of `compiler/` has contracts and a theorem, like any library, except for `pruning_selected`, `listing`, many tests and their harness. No module of those proved crates is left unproved, outside a test. They are checked by the compiler's binary and AnTT. A crate's lemmas are in `lemmas/`, or in `specs/Lemmas` if a spec or a ghost member reaches them, or if a trusted statement is among them or imports them. `IsBuiltFrom` reaches none.

- **From MIR to bytes.** If the function that makes a verdict's executable returns bytes, they meet `IsBuiltFrom`, whatever its options. [Its README](../compiler/backend/refinement/DETAILS.md) says what that means, which definitions to read, and what it assumes. A claim above `Type 0` reaches the executable by a lemma, whose statement is trusted and which that README names. Nothing says that a build succeeds, ends or optimizes anything.
- **Builds with no verdict aren't covered.** That includes `rattle build`, objects that are linked, and the steps that build the compiler itself. Only the first stage's backend has [a theorem](../bootstrap/BACKEND.md#the-theorem), and only when AnTT builds that stage. It assumes that the reference's MIR never faults, which nothing proves.
- **Elsewhere, mostly safety.** The front end, the prover and the command line are proved to have no undefined behavior, if each call of AnTT is safe. They are proved to panic only inside a call of AnTT: a function that reaches it panics only if [`AnttMayPanic`](../compiler/antt/specs/Panics.antt). That is true, but its definition is hidden from every proof. So the claim rests on that opacity, and isn't a theorem. `rattle`'s verdict doesn't say that, since `main` can't have the clause, and `listing` may panic for any reason. Some of their functions have contracts that say more, but none relates source to MIR, or a contract to its statement.
- **A smaller compiler has a full verdict.** [`verified`](../compiler/cli/verified) is the compiler without its prover, as a filter. If its step from a file of MIR to an executable exits with 0, its output is compiled from its input, provided that the MIR has all that it names, gives each static a value of its type, and never faults. The filter doesn't check that. Nothing is claimed of its step from source to MIR, but that it is safe, doesn't panic and uses only the standard streams.
- **`rattle`'s verdict is [the weaker one](#with-foreign-code).** It calls AnTT as foreign code, so the verdict is about MIR alone, and lists those functions' contracts as about 140 axioms. The bootstrap's binary isn't made by that verdict.

These say less than their names may suggest:

- An executable that overflows at once meets `IsBuiltFrom`, so a backend that only makes those would have this proof too.
- Any function may run out of stack, and most may run out of heap or never end.
- A function of the command line that its crate's `specs/Allows.antt` lists as `unrestricted` may do any IO, or exit. Most of those start threads or reach AnTT. So may `rattle`'s `main`, all of `bootstrap` and `listing`, and the functions of `known-logic` that read files. The others, and `Disk::read` in `files`, make only the system calls that their table names, on any file, beside those for memory and for a panic's message.
- The code that fills the executable's file is proved for a file under a claim, if the file starts empty, isn't opened to append, and gets no other writes, and Linux acts as [`Writes`](../compiler/cli/sparse/specs/Writing.antt) says. `rattle`'s own file is under no claim, so this rests on its making the same calls. A verdict with `--image` isn't tied to its bytes in this way.
- Each call of AnTT, and each drop of a value that it holds, is assumed to return or abort. [The facade](../compiler/antt/src/facade.rt) lists them all, and a proof that a function of ours ends may rest on them. A thread that Linux refuses to start may abort or never end.
- The axioms on AnTT's handles cover any address, so the real AnTT doesn't strictly meet them. A proof can't forge a handle.
- Reading a file may never end.
- A few public functions never panic only if a method that the caller gives them never does, or if a length fits half a word.
- A spec has its own copy of each constant that isn't a plain unsigned number. Only the proofs that use both tie it to the code's.
- Two modules of the interpreter are in the dialect, so their float operations have no clause about NaN.

## With foreign code

A program that calls foreign functions lists their contracts as axioms, and its verdict prints each one. [That verdict](../logic/foreign/README.md) is weaker:

- **It holds only if every axiom does.** A false one voids all of it, memory safety included. A safe function with no clause is still assumed to be safe at any arguments, to give valid values of its types, and not to exit. An import that takes a raw pointer and has no starred clause is assumed to touch nothing there. So if `memset` is declared `safe`, or with only a plain `requires`, a caller that passes a `MaybeUninit`'s `as_mut_ptr()` proves its old value, with no proof by hand. Have such a function take a `&mut`, or ask for the bytes by `requires*`. The verdict refuses an import whose types have an invariant, a `Model` or an `Owns`, other than core's and the language's, since the axiom wouldn't print those. A clause can say the same. A starred clause that owns a value by its type's name, as `types.Odd-name`, assumes that type's invariant. A valid slice or `str` has a non-null, aligned address even when it is empty. Only an exported function's own slice parameters are mended, so C has to keep to that in a field, in a result and behind a reference. A valid value has no cycle of references outside a cell, so a result whose type needs one says that the function never returns.
- **Each axiom has to hold on any threads at once,** and after proved code has closed a descriptor that foreign code holds. A program exits by libc's `exit`, which two exiting threads may both call. Other threads go on while its handlers run, so each axiom has to hold then too.
- **An axiom is printed as its source spells it, under its type and the definitions that it relies on, as the compiler resolved them.** Read those lines, since an alias can make the source read as true while it assumes more. With `type u32 = Nine`, an enum of one variant, `getpid() -> u32` assumes that the result is 9. `--axiom app::abs::*` also admits an import inside a function `abs`, though that axiom is still printed.
- **Whatever lets a contract [say less than it reads](#contracts-that-mislead) lets an axiom assume more,** so it can be false and read as true. Read an import's clause as the logic means it, and not as it would read of C. The verdict prints a clause's text, and not what its names mean. For example, a constant's name in a pattern binds a variable, so a `requires` that matches `Some LIMIT` asks for nothing, and the verdict misses that if a `use` renamed the constant. A `requires` that two cells or atomics be equal asks for nothing either, and the verdict catches that only where the right side is a path from a parameter or `result`. Two references are equal if their targets are, and `.new` is a value [when its borrow ends](../compiler/backend/abi/ffi/README.md#writing-an-axiom), which may be after the call returns.
- **Nothing checks that a type's layout is the one that foreign code expects.** The verdict refuses [some types with no `repr`](../compiler/backend/abi/ffi/README.md#what-is-proved), but doesn't look behind a raw pointer or a `NonNull`, where such a struct's fields may be in another order.
- **A foreign function that is declared as `main` is the program's own,** and a call of it starts the program again.
- **It is about MIR alone.** The proved backend compiles it, with all its checks, and that code is then linked again with the hosted runtime. But the backend's theorem is about its own link, and about foreign code that only computes with numbers and the bytes that its arguments point to. So we also trust that its stages stay right beside real foreign code. And we trust the adapters and shims, the hosted runtime, the second link, the steps that write the image's table and join the program to it, the system's linker, libc and all other code in the image. An image is usually dynamic, which adds the loader and each shared object that it finds.
- **It sees only what the contracts say.** Foreign code's own memory, threads and system calls aren't in the trace, so a claim about IO covers only Rattle's calls. We assume that it doesn't unwind or jump past Rattle, change the float mode, or use more than its stack.
- **The logic's meaning of a contract is trusted,** as are the specs that each axiom cites.

## With axioms in proofs

A crate's build may [list axioms](REFERENCE.md#axioms) that its proofs can use: excluded middle, choice, or one that a library of its logic declares. Every crate above it has to list them too, and the verdict prints all that the program lists, whether or not a proof uses them. Our logic, library and compiler use none.

- **The verdict holds only if every axiom does.** It prints each as AnTT's kernel holds it, with whole names, and where its library is. Read there the definitions that it names. AnTT has univalence, which refutes some familiar forms of choice, and a false axiom proves any contract. By hand, a library's folder is printed as it was given, so control characters in its path can forge or hide lines in that list of axioms.
- **We trust that AnTT is consistent with excluded middle and choice.** AnTT expects that but hasn't proved it, and the usual Cartesian cubical model, which it otherwise relies on, refutes excluded middle. An unpublished proof in another model covers an earlier version of its rules, at two universe levels.
- **A function in a spec may no longer be computable.** So a claim that something is decidable may say nothing.

## The adversary

The adversary is the author of `proofs/`, who may be wrong, lazy or looking for a shortcut within the language. So a proof can't use a hole, declare an axiom or use one that the build doesn't list, and no spec or exported clause can name anything in `proofs/`. Contracts take the laws that an impl leaves out from `proofs/Impls.antt`, but only through opaque definitions, so they hold for any answer. This covers only `.antt` files, so our rules for Bazel refuse a crate whose `proofs/` has any other file, or a package. Such a package still builds by its own name, like any other build file.

A crate's `lemmas/` has the proofs that other crates may import, as `Rattle.CRATE.specs.Lemmas`. It is checked with `specs/`, under the same rules for holes and axioms. The prover would let a clause or a spec import from it, so `//compiler:lemmas_test` checks that none of ours names one of its modules. In any other crate, read it as you would `specs/`.

These are out of scope:

- **A hostile `src/`, `specs/`, build file or command line.** Someone has to read the contracts and the specs that they cite. A weak `ensures` says little, and a `requires` that no caller can meet says nothing. That includes a dependency's, whose macros can declare items in your crate, even `main`. Crafted text can also look unlike how it parses, so that a `main` which you see lies in a comment. For example, a `--` after a tab starts no AnTT comment.
- **A hostile Bazel module.** Any module that you depend on can run code that changes our rules or the checked results, even if you use none of its targets. So it can make any claim pass. Copy an untrusted library's files under a build file of your own instead.
- **The build machine.** We don't defend against forged, stale or corrupted files and caches, or races in the file system. Checksums are there to catch accidents. They can miss a few. An author can also make them collide, so that a verdict is of the source before an edit. Steps under Bazel take none, so a source that is saved during such a build may get a verdict for its earlier text. After such a save, delete the build's outputs and caches, and build again.

### Checking what a contract says

An author can arrange a clause's names so that it means something other than it reads. The compiler refuses many such clauses, and [the next section](#contracts-that-mislead) lists others, but neither is complete.

No command prints what a clause resolves to, and an open goal repeats the clause's own text. So if you don't trust its author, state what you need yourself:

- **For a program,** write its claim in AnTT, and prove by `refl` that `main-guarantee` equals it, as [this file](../tests/programs/allowing/frugal/proofs/Guarantee.antt) does. If they differ, the error shows what the program's claim computes to at that place. Use only the logic's names, and don't rely on the author's copy of that file.
- **For a library,** write a program that calls the function, with an `ensures` of your own, and get its verdict. That checks only the uses that you wrote.

### Contracts that mislead

The compiler accepts each of these with no warning. They are easy to write by accident:

- A constant's or a parameter's name in a pattern binds a variable, so `Some LIMIT` matches any `Some`. Write `result ≡ Some types.LIMIT`. A misspelled constructor after the first case binds one too, in a clause or in `specs/`, and AnTT's warning isn't shown. So does a variant's own name inside a pattern, if its type is one of the recursive types whose fields clauses can't see. For a `Json` that recurs through a map, `Some Null` matches any `Some`.
- A variant's name, alone or as `Color::Red`, binds a variable too wherever the value isn't that enum itself, such as a reference, a cell, a wrapper or a type parameter. So `Some Color::Red` matches any `Some` of an `Option<&Color>`.
- A literal with a suffix, a sign or quotes also binds a variable, so `Some 1u8`, `Some -1` and `Some 'a'` each match any `Some`. So does a constructor of AnTT's that isn't in scope, such as `zero`.
- In a `let`'s pattern, `Hue::Warm` or `1u8` binds a variable too, so `let (Hue::Warm , n) = result` tests nothing, and nor does `let Warm = result`. An operator with no spaces around it is part of a name, so the pattern `x∷[]` is one variable, which matches any list, and so is `n+1`.
- `T-Trait` and `result-Trait` go by a trait's declared name. So with a renamed import they can mean another bound than the one that is written so.
- A clause is AnTT: `--` starts a comment, `^` is a power, `-` stops at 0 and a division by 0 gives 0.
- A name or an operator that a clause imports means whatever its crate defines. In an ordinary function's `spec`, an operator can take a whole triple and give it another meaning.
- An item inside a function sees none of the generics, parameters or variables around it. In its clauses and imports, such a name can be the prelude's or an import's.
- `types.SAFE` doesn't name a constant that the root only imports, nor one in a module, an impl or a body, nor one that runs at each use, as with a `Vec`. It can then be a variant, even one that a macro declares. After `struct SAFE`, a `const SAFE` that no clause can name, such as a reference or a float, leaves it meaning the struct.
- `types.LIMIT` is whatever the code defines, so editing that constant changes each claim that cites it, with no edit to a contract.
- Inside a module, `types.LIMIT` is still the crate root's. Write `types.window-LIMIT`. That is the module's constant, even if a function `window` has one inside it.
- A `λ`, a `let` or a quantifier may bind a parameter's name again.
- A trait's clauses use the trait's names for the parameters, even if an impl swaps them.
- `min` and the prelude's other names are never the crate's own functions or types. A mistaken name can also be the prelude's in a closure's clause, a `spec`, or an impl's `total_if` or `panics_only_if`.
- An impl for `str` or `[T]` needn't meet its trait's supertraits, the bounds on its parameters, or those of a returned `impl Trait`.
- A mark on a trait's default body doesn't bind an impl that overrides it.
- A tactic, an instance or an `unfold` in a spec's definition may choose otherwise in a build than over the texts together, or when specs are split into crates differently, so read what the build states.
- If a type parameter is named `bounds`, and has an associated type `panic` or `end`, then `bounds-panic` or `bounds-end` in a clause can mean that type.
- A spec with operators can be read another way than it looks, where one of them is hidden, shadowed or refused at that place, or where levels clash inside a longer one.
- A reference's `.new` in a precondition or an invariant can make a contract empty. That isn't caught in a `spec`, a closure or a ghost field, through `let`, `elim` or a function, or later on a line where a string or a name contains `--`. Nor is it on a `&pin mut`, by comparing the whole reference, through a model that renames it, or inside a struct that has a field `new` of its own. The check reads only the text, so it misses other forms too, such as a trait's ghost member, `( x ).new` and `max (x.new)(y)`.
- An existential over a struct ignores its invariant. So a proof of `(it : types.Tally) × ..` can make up a value that no program could hold, and a wrong body may then meet the claim. State the invariant beside it.
- Files of `specs/`, closures' clauses, another crate's variants, a variant that is imported from `specs/` and an `impl Owns` take parameters and fields by position. Reread them after reordering any.
- Reordering two impls whose names differ only by a count swaps their members in `specs/Impls.antt`.
- An entry of `specs/Allows.antt` doesn't limit `main`, an `async` function or block, or [some other functions](../compiler/proving/statements/README.md#a-modules-limit), even if it names one. Give `main` a `limited_to`.
- An entry is for every item of its name. So one that frees `fn run` also frees the default methods of a `trait run`, and one for a type `Pool` is accepted if any function has that name, though it doesn't limit `impl Pool`.
- A `spec` that ends in `requires run ensures` replaces the crate's `#![total]` or `#![never_panics]`, with no `#[partial]` on the function. So does any `spec` on a closure. On `main` it can replace only `#![total]`, and the program may then panic or run forever.
- On an impl of a generic method, such a `spec` is read as a mark by its text, and AnTT doesn't check that reading directly.
- Impls for `S` and `&S` are numbered together, as are those for `u8` and `(u8,)`, so entries for `impl-S` and `impl-S-2` may each limit the wrong one.
- An entry for a trait doesn't limit its methods that have no body.
- An entry for a function also covers a module with the same path.

Equality can say less than it does in code:

- A clause sees nothing inside a `Cell`, `RefCell`, `OnceCell`, `Mutex`, `RwLock`, `OnceLock`, `LazyCell`, `LazyLock`, `TakeOnce`, atomic or `Weak`, even as a field, except for a lock's level. So `result ≡ a` holds of a function that takes two cells and returns `b`. The `.field-0` of an `Rc` or `Arc` of a cell of a `dyn` reads as that `dyn`, but isn't what the cell holds.
- Any two C function pointers are equal too, as are any two `Waker`s, and any two `Weak`s of a `dyn`.
- Any two `MaybeUninit`s that a clause sees as `None` are equal, whatever bytes they hold. That holds in an import's clause too.
- Equal `dyn`s behind a reference, a `Box`, an `Rc` or an `Arc` have the same impls. But a proof by hand picks how their hidden values are read, so those may differ, even if they are functions. Any two guards of a `dyn`, such as `Ref`s or `MutexGuard`s, are equal.
- Equal function pointers are the same function, but a proof by hand can show that two pointers to one function differ. Likewise two values of [some recursive types](../compiler/proving/statements/README.md#recursive-types) may differ though their fields are equal.
- A `KeyedCell`'s or `KeyedMutex`'s `.first` is the value that it was made with, and only its key is true of what it holds. A `KeyedOnce` is seen as its key, so two with equal keys are equal, whatever they hold. A `Seen` owns nothing, so a proof by hand can pick what it saw. Behind a `&`, it can also pick an `UnsafeCell`'s content, the `.new` of a `&mut` or an `IoSliceMut`, a guard's `.debt`, a future's state and, by our reading, a B-tree `OccupiedEntry`'s `.map.old`. A `File`'s history means nothing unless it was opened under a claim.

Some claims cover less than they seem to:

- `proofs/Invariants.antt` may describe a static or a thread local of its crate. The compiler holds that to the item's type, but its author picks the model. So read those descriptions, if you rely on a library's theorem with no verdict of your own.
- Describing a static that nothing uses also puts it in the executable. So `proofs/` can change the executable's size and addresses, and so whether it has room to start, though the verdict covers the executable that results.
- In a function with a level parameter, a static whose name clashes with a loop's generated name can be described wrongly, even as another crate's private static. A library's theorem accepts that, but a program that calls the function gets a verdict only if the description is true.
- If `main`'s contract allows it, as it does by default in the dialect, a function whose own contract shows no IO can do some, or exit.
- `always io` says nothing of a `File` that its function is given, so one that allows no IO may still close it.
- Outside `main`, a function with `requires io` or `ensures io` may leave out `always io`. So `ensures io { result ≡ 1 }` alone allows any IO.
- `main`'s `always io` holds after each call that completes, so it says nothing of one that never returns. A proof may also share the calls out among sessions in any way, so a claim about one session says nothing of the others. It may even add starts of sessions that never happened, so a run that makes no call can show several in `own_calls`. Use `Own`, or `Kept` with a claim about every session.
- `main`'s `ensures` sees an exit's status modulo 256, and covers only arguments and environments that fit in memory beside the statics.
- `bytes_in` and `bytes_out` miss calls like `pwrite64`, and a descriptor that is opened again. Use `Transfers`, or rule out every other call.
- A total function also needs the thread locals that it reaches to be alive, which fails only in a destructor.
- A generic function's `#[total]` or `#[never_panics]` holds only if its bounds' methods have that mark, and implied bounds count. Under `trait Finds<K: Tr>`, a `#[total]` function with `Q: Finds<u8>` may loop at every `Q`, if `Tr` has clauses and a method of `impl Tr for u8` lacks the mark.
- A `const fn`'s `requires` doesn't bind a constant that calls it, and an invariant doesn't bind a value that a constant drops. A constant can also call an unproved function, and the verdict doesn't refuse it. No theorem assumes any of these, or that call's `ensures`: proofs see only the constant's final value, which has to meet its invariants. A read-only static, or a constant of a trait or an impl, owes that only where proved code uses it, so a proved library can give unproved code one that breaks it.
- A library's theorem doesn't show the `requires` of a function that one of its statics, or an impl's constant, points to. Proved code can't call it that way, but unproved safe code can.
- A precondition on the locks that a thread holds can contradict itself, and then any body meets the contract.
- An impl of `Display` can meet its contract by returning an error.
- A function needn't prove the `Unconditional` or `ExactClone` on its returned `impl Trait`. A proved caller that relies on it has to.
- Code under `S: Dup<K>` needn't prove a `K: ExactClone` that the impl's header has, or that a method adds to the trait's `K: Clone`. Whoever picks the impl has to, so an unproved caller can pick one that breaks that code's contract.
- Through a `dyn`, a starred clause's `Self-name` and a ghost parameter under `for<'a>` are read at `'static`.
- Under a `for<..>` bound on `P`, a header that names `<P as Parse<..>>::Out` inside another bound, a field or an impl's associated type may have it at `'static`, or at another binder's lifetime. The function's theorem then doesn't cover a call as the source reads. It can be empty there, or false if unsafe code that is proved by hand takes the two types for one. A proved caller is refused. A parameter, a result or a function pointer can't name such a type or hold it in a field, but may have a type with that impl, and nothing checks how that is read.

These are rarer:

- A trait or a type that is imported or aliased under another name still goes by its own, as in `T-Shape` and `result-Shape`.
- With two returned `impl Trait`s, `result-Shape` is the first's, even if only the second writes `Shape`.
- With several `dyn`s or function pointers in a header, `dyn-Shape` and `the-fn` may not be the first that is written. It is the same for `Queue-ghosts`, with a `Queue<u8>` and a `Queue<u16>`.
- An impl's name drops signs, `&`, `*`, brackets, parentheses and a word's leading `_`. So `types.impl-T-for-S-K` may be the constant of the impl for `&S`, and `types.impl-W-1-K` one of `W<-1>`.
- A constant, a ghost field or an associated type doesn't hide an import in `ghost { .. };` of the same name.
- An imported constructor or `pattern` turns a pattern's variable of that name into a match.
- If a clause leaves out an instance, an imported one that is generic is passed over, so another import can fill it.
- A ghost member in `specs/Impls.antt` gets a signed const parameter's bits, so `-5i8` is 251 there.
- A tactic such as `search` in a definition of `specs/` means whatever it found, since the kernel checks only that value's type. A clause can call only `cc`.
- In a macro's rules, a `--` starts no comment in code, or even in a closure's `spec`. Brackets after it count, so the macro can swallow the items and marks that follow.
- A variable named `types` or `specs` hides that module only in the clauses that can see the variable.
- A tuple of one is its content, so `t.0` on `((u8, u8),)` is the first byte. That isn't caught in a closure, a generic field, a trait's argument or associated type, or an `async fn`'s result.
- In a closure's clause, `Self` is the closure's own type, `x` can be a shadowed variable that a macro captures, and `x.now` can be the captured reference's and not a field of that name.
- A type has more values in a clause than in a program. A `u8` field may be any number, so `(s : types.S) → s.a < 256` is false, and an enum with no variants has one value, so `types.Void → ⊥` is too. Either makes a claim empty as its premise. A struct's values also ignore its invariant.
- A file of `specs/` can give a library's name to its own child module or import. Its `from std.Path use ◌≡◌` then needn't bring AnTT's equality.
- An import's name can look like another, such as `result`, by a letter from another alphabet.
- An `impl Model` or `impl Owns` applies to every instance of its type, whatever bounds it adds.
- A name that the compiler makes, such as a thread local's `types.POOL-stage`, hides a constant that would have that name. A static's `types.X-id` is the exception: it means the constant `X::id`, if there is one.
- Nothing checks the order of fields if a clause's constructor is a macro's `$name`, or of parameters in a triple that an import in `ghost { .. };` renames.

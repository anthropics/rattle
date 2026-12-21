# Rattle reference

In Rattle each value has one owner, who can lend it to many readers with `&`, or to one writer with `&mut`. It has structs, enums, pattern matching, generics, traits, closures and `async`.

**Where the types can't show that code is safe, Rattle asks for a proof.** The same proofs can show that it is correct.

Most examples here are from our tests.

## A crate

| Path | What it holds |
|---|---|
| `src/` | The code and its contracts, in `.rt` files. Code with no contracts may be in `.rs` files. |
| `specs/` | The definitions that contracts use, in AnTT |
| `proofs/` | The proofs, in AnTT |
| `lemmas/` | Proofs that other crates may import. They are the modules below `specs/Lemmas.antt`, which lists them. With `pub mod Lemmas` in `specs/Lib.antt`, they are `Rattle.CRATE.specs.Lemmas.NAME`. |
| `BUILD.bazel` | A `rattle_library` or `rattle_binary` rule |

```
load("@rattle//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "program",
    deps = ["@rattle//library/std"],
)
```

The rule's name is the crate's, so it has to be an identifier, and not a keyword. The crate's root is `src/main.rt` or `src/lib.rt`. By default, every rule in a Bazel package takes that package's `src/`, `specs/` and `proofs/`, so give a library with proofs and its binary a folder each.

A crate may be in a Bazel module of your own, as [this one](../tests/outside) is. Copy `.bazelversion` there, and write our labels as `@rattle//library/std`, and our flags as `--@rattle//bazel:max_type_depth`. A crate is visible to every package unless its rule says otherwise, but a `rattle_logic` needs a `visibility` for that. Each module checks the logic and the library's proofs again.

A crate's name is its target's, up to the first dot. So a second rule for the same proved source, such as one with `o3 = True`, needs a name like `NAME.o3`. With `whole_program = True` as well, O3 optimizes all of a program's crates as one, which can make it faster.

In `specs/`, `proofs/` and `lemmas/`, a folder `NAME` needs a file `NAME.antt` beside it, with a `pub mod` line for each of its files. `proofs/Invariants.antt` takes no such line. A clause writes `specs.name` for what `specs/Lib.antt` exports, and needs [an import](#imports) for anything else. A file of `specs/` imports its crate's types from `Rattle.CRATE.types`, as in `from Rattle.tree.types use Tree`.

To learn what a crate promises, read its contracts and `specs/`, and whatever they import from `lemmas/`. You needn't read `proofs/`, since AnTT checks them.

To import another AnTT library there, list it in a `rattle_logic`, and give that as the `logic` of the crate and of each one above it, as [here](../tests/prover/libraries/order/BUILD.bazel). One above may list more libraries, but has to keep these in the same order. Read whatever the contracts cite of it, as you would `specs/`. AnTT's warnings, such as for a misspelled pattern, aren't errors there, so run `antt check` on it.

Such a library can't share a name with one that our logic uses, which [`bazel/BUILD.bazel`](../bazel/BUILD.bazel) lists. One of those is `collections`, AnTT's `port/collections`. [The recheck's scripts](../bootstrap/recheck/README.md) don't mount it, so they fail on a claim or a spec that imports it directly. The name `mathlib` is free, but these rules have no target for the full Mathlib translation.

A build proves a crate afresh after any edit. While you work on a large one, `bazel run //PACKAGE:NAME.dev` rechecks only what changed. It gives no verdict. Add `-- --only PREFIX` to check just some functions, and run `NAME.tests.dev` for its tests.

A crate's root may list the targets that it supports, as in `#![targets("x86_64-linux")]`, and each of its dependencies has to support those too. That is the only target so far. Without the line a crate still builds for it, but its goals have to hold for a 32-bit `usize` too.

A constant or a static that calls the library, such as `AtomicUsize::new(0)` or `size_of`, needs `const_eval = True` in its crate's rule. So does a `thread_local!`.

A program starts at `main`, which may also return its exit status as a `u8`. The build fails unless the proofs check. A rule with `proved = False` skips them, and those of the crates below it. Then nothing is guaranteed, even of safe code, and a proved crate can't depend on it.

A proved build that passes usually prints nothing. Its verdict prints any axioms, and notes on unusual options, such as changed limits or a small stack. `NAME.verdict` is the verified executable, and `bazel-bin/PACKAGE/NAME` is a copy of it. Both are the last successful build's, and can stay there after a build that fails. So go by Bazel's exit status, and not by whether they exist.

`rattle build --unproved` skips them too, and needs no Bazel. With `--incremental` it keeps running, and builds again each time you press Enter, redoing only what your edits reach. With `--watch` it builds again whenever a file changes. It patches the executable, so the program behaves like a fresh build's but has other bytes. Unlike a fresh build, it needs a definition of each `extern "Rattle"` function, such as the allocator's, even if only unreached code calls it. Leaving out unused crates can avoid that. A session also doesn't recheck an impl for `str` or `[T]` when just its trait changes, so restart it then.

[`#[test]` functions](../tests/runner/README.md) are proved like any other, by every build of a proved crate, unless its rule lists their module in `unproved_tests`. Crates that only tests use go in `test_deps`. To call a function with `io` clauses, [a test writes `always io { ⊤ }`](../tests/runner/README.md#tests-that-do-io).

### A rule's attributes

These are the common ones. [`rules.bzl`](../bazel/rules.bzl) and [`proofs.bzl`](../bazel/proofs.bzl) have the rest.

| Attribute | Meaning |
|---|---|
| `deps`, `test_deps` | The crates that it names, and those that only its tests name |
| `o3` | Makes a release build. The default is a dev build. |
| `whole_program` | With `o3`, optimizes all the crates as one |
| `profile` | With `o3`, a file of what ran when it was last measured, which guides the optimizer |
| `fuel` | A dev build's budget for optimizing |
| `stack_size` | The stack size in bytes, when `ulimit -s` is too large. [A library that foreign code calls](../compiler/backend/abi/ffi/README.md#a-library) ignores `ulimit -s`. |
| `processor` | Which processor's `asm fn`s run their code. A verdict with such code holds only there. |
| `const_eval` | Its constants run another crate's `const fn`, or need the layout of another crate's type |
| `crate_edition`, `crate_features`, `crate_env`, `debug_assertions` | The edition, `cfg` features, `env!` values and debug assertions of its `.rs` files |
| `proved` | `False` skips its proofs |
| `unproved` | Modules that its theorem leaves out, except for what the crate's other modules use, which still needs a proof. A program that needs the rest at run time gets no verdict. A constant that is computed while compiling may call into such a module, since proofs see only its value. |
| `axioms` | [The axioms](#axioms) that its specs and proofs may use |
| `logic` | A `rattle_logic`, if its specs or proofs import other AnTT libraries |
| `sliced` | Each verdict takes only the items that the program reaches, which is faster for a large library |
| `large`, `proof_megabytes` | Its steps of proving reserve more memory |
| `threads` | Threads for each step. Raise it for a large crate. |

## Starting with no proofs

In a module with `#![dialect(Rust)]`, overflow and bad indices panic, a float may be a NaN, and every type that it declares can be dropped. So [this](../tests/first_programs/word_frequency/src/main.rt) is proved safe with no contract and no `proofs/`:

```rattle
fn normalize(word: &str) -> String {
    word.chars()
        .filter(|c| c.is_alphabetic())
        .collect::<String>()
        .to_lowercase()
}
```

That proof says only that the program is safe. It may still panic, run forever or print anything.

A `.rs` file is in that dialect with no attribute, and you can't write a contract in it. Its comparisons and collections have no laws, unless it imports those of `std::lang::rust::native`. Then a handwritten `Eq` or `Ord` [states its function in `specs/`](../tests/dialect/earliest/specs/Impls.antt) and [proves its laws in `proofs/`](../tests/dialect/earliest/proofs/Impls.antt). If that needs a contract on a helper or a closure, rename the file to `.rt` and add the attribute. To add a first contract to a large `.rs` file, you can instead move just that type or function into a small `.rt` file, and the rest is then verified against it. The two dialects can call each other, and [the dialect's README](../tests/dialect/README.md) has its rules. The rest of this guide is about plain Rattle.

## Contracts

The syntax in this section is still changing.

```rattle
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { y } else { x }
}
```

The text in a clause's braces is AnTT, and is never run. It sees mathematical values, so a `u8` is a natural number and a `Vec` is a list. `≡` is equality, `×` is "and", `⊎` is "or" and `→` is "implies". To write just `larger`, add `ghost { from Rattle.CRATE.specs use larger };` to the file. Unlike an AnTT file, a clause can't skip [the import](#imports) by writing a whole path like `std.List.map`.

AnTT reserves some words, so a clause writes a parameter with such a name between marks, as `«data»`. They are `data`, `record`, `module`, `package`, `open`, `elim`, `axiom`, `abbrev`, `unfold`, `unfolding`, `unfoldable`, `ruleset`, `mutual`, `infix`, `infixl`, `infixr`, `Type`, `coe`, `fcoe`, `tcoe`, `com` and `hcom`. No parameter of a proved function can be called `deriving`. A function with a reserved name needs the marks in `proofs/`, as in `abbrev pub «open» {𝓁} : open-given {𝓁, _}`.

A signed integer is a `ℤ`, which has its own operators, as in `x <ℤ pos 100` and `x +ℤ pos 1`. Write -5 as `pos 0 -ℤ pos 5`. This `ℤ` is `RattleIntegers.Integer`'s, and not `std.Int`'s.

[`specs/Lib.antt`](../tests/programs/separate/a/specs/Lib.antt) defines `larger`. It is an `abbrev` so that proofs can compute with it.

```antt
from Prim.Native.Nat use ℕ
from native.Bool use ltb
from std.Bool use cond

abbrev pub larger : ℕ → ℕ → ℕ
larger x y = cond (ltb x y) y x
```

AnTT's `docs/primer.md` teaches that language. In this module, `bazel build @antt_src//:antt` builds the `antt` command. A clause gets [the prelude's names](../logic/generated/src/Prelude.antt), such as `⊤`, but a file of `specs/` imports what it uses, such as `length` from `native.List`.

| Written | Means |
|---|---|
| Nothing | The function has no undefined behavior and does no IO of its own. It may panic, or never return. |
| `requires { P }` | Each function that calls it proves `P`. |
| `ensures { Q }` | `Q` holds if the function returns. |
| `#[never_panics]` | It doesn't panic. |
| `#[total]` | It doesn't panic, and it ends. A system call may block, so total code does no IO, except through a foreign function whose axiom says that it returns. |
| `#[unconfined]` | It may exit and do any IO, such as `println!`. Such a `main` can promise nothing, but may have a `limited_to`. |

Such a function may still do IO through what it is passed or finds in a static, such as a function pointer or a value that it drops. The code that makes that pointer or value needs the permission instead.

The first row also has an exception. If a crate's root is a `.rs` file, or has `#![dialect(Rust)]` and its `main` has no clause or is written by a macro, any function there with no clause about IO is unconfined, even in a plain Rattle module. We call that an unconfined crate.

That holds for a library too, so confined code can't call those functions. To avoid that, give the library a plain root, with `mod all; pub use all::*;`, and put `#![dialect(Rust)]` in that module.

`#![total]` and `#![never_panics]` set a crate's default. A function's `total_if` or `panics_only_if` replaces that, and `#[partial]` cancels `#![total]`, even on `main`, or on a type for its derives. `#![total(derives)]` leaves out each function whose body you or a macro write, and still covers the standard derives, constants and the closures in statics. On a generic function, each mark assumes the same of its bounds' methods. That includes methods that it never calls. If it calls none, write `total_if { ⊤ }` and `panics_only_if { ⊥ }` in place of the mark, so that its callers needn't show anything of them. Most functions can [say the same in a `spec`](../compiler/proving/statements/README.md#naming-the-other-clauses).

A closure keeps its crate's mark even if its function has a `panics_only_if`. To let it panic, give it its own, as in `|it| panics_only_if { ⊤ } { check(it) }`.

Ending assumes that no thread is starved. For an `async fn` it means that each poll returns, and not that the future finishes. No contract rules out running out of stack. A [limit](../compiler/proving/statements/README.md#what-a-call-may-do) can rule out the heap's abort, for code that uses the `try_` methods, as in [this program](../tests/programs/allowing/frugal).

A clause of several lines has to start below its `{`.

What the compiler computes, such as a constant or an array's length, is run and not proved. So its calls prove no `requires` and assume no `ensures`. A fault in that run is an error, and proofs see only the final value, which has to meet its type's invariants. To have such a call checked, make it in a `const fn`. A constant that holds a tuple or another crate's type, such as `(1 + 1, 2)`, has its operators' goals instead, unless its rule has `const_eval = True`.

A clause sees what a `&` points to as `x.now`. For a `&mut`, `x.old` is the value at the call and `x.new` is its value when the borrow ends. For a `&mut [T]`, the two are equally long.

```rattle
pub fn push(&mut self, value: T)
    ensures { self.new ≡ self.old ++ [ value ] }
```

Contracts can also describe [IO](../tests/programs/cat/src/main.rt), [locks](../tests/programs/counter/src/main.rt) and [cancellation](../tests/programs/cancel/src/main.rt). For a first proof about IO, start from [`cat`'s](../tests/programs/cat/proofs), and std's lemmas on [IO](../library/std/specs/Lemmas/Io.antt) and [claims](../library/std/specs/Lemmas/Claims.antt). [`std::algebra`](../library/core/src/algebra.rt) has ghost state in an algebra that you define, which [this program](../tests/programs/keyed/in_order) uses to prove what a channel delivers. [`core`'s README](../library/core/README.md#reading-a-contract) has the notation for these, and [the contract reference](../compiler/proving/statements/README.md) has the other clauses.

### Imports

An AnTT file starts with its imports. `from` brings items, and `use` brings a module. An operator's name has a `◌` for each operand.

```antt
from RattleGenerated.Prelude use List, length, ℕ, ◌>◌, ◌≡◌
from Rattle.CRATE.specs.Sizes use IsSmall, limit as bound
use Rattle.core.specs.Text.Utf8 as utf8
```

A `.rt` file puts each one in a block of its own, as in `ghost { from std.List use map };`. [The contract reference](../compiler/proving/statements/README.md#imports) has the rules, and [this file](../tests/prover/imports/src/lib.rt) has examples.

- **`RattleGenerated.Prelude` has the names that a clause gets.** Its `ℕ` is `Prim.Native.Nat`'s and its `length` is `native.List`'s. The `ℕ` of `std.Nat` and the `length` of `std.List`, which AnTT's primer uses, don't fit a clause.
- **A path is whole.** Another file of `specs/` is `Rattle.CRATE.specs.File`, and one of `proofs/` is `Rattle.CRATE.crate.proofs.File`. An AnTT file may also start a path at its own `mod` child.
- **`pub mod File` doesn't let a clause write `specs.File.name`.** Add `pub from File use *` to `specs/Lib.antt` for `specs.name`, or `pub use Rattle.CRATE.specs.File as file` for `specs.file.name`.
- **In a library's contract, `specs` is that library's,** also where a goal prints it. To cite `specs.utf8.encode`, import the path that its `specs/Lib.antt` gives for `utf8`, as above. A `ghost` block refuses `Rattle.core.specs.utf8`.
- **A `ghost` block can't import anything that is named like a library,** such as `text`, `native` or `std`. Rename it with `as`. Importing from those libraries is fine.
- **A named module needs a file of its own.** Only `mod _` may have an indented body.
- **A proof sees inside an `abbrev`.** For an `unfoldable` definition, it imports the name from the file that defines it, and has the line `unfolding NAME` under its signature. Any other stays shut outside its module, so prove a `pub` lemma beside it.

### Each clause

Clauses come after the signature and any `where`, in any order. [This crate](../tests/programs/by_hand/clauses/src/lib.rt) has one of each.

| Written | Means |
|---|---|
| `ensures sum { result.0 + result.1 ≡ n }` | A clause with a name, which a `requires` may have too. Its goal is `returns-clause-sum`, and a caller has it among the call's facts, as `.ensures.sum`. One with no name is `.ensures.value`. |
| `ghost limit: { ℕ }` | A parameter that only clauses see. The caller's `Invariants.antt` gives it, as in `below-ghosts = record { limit = 5 }`. |
| `total_if { forever ≡ false }` | It ends if that holds. A total caller has the goal `-ends`. |
| `panics_only_if { n ≡ 0 }` | If it panics, that holds. With `⊥`, it never does. |
| `canceled { n.new ≡ n.old }` | On an `async fn`: it holds if the future is dropped before it is ready. |
| `requires io { io.old ≡ [] }` | Of the caller's own system calls so far |
| `always io { specs.Own (λ calls. length calls ≤ 1) io.log }` | It holds after each system call that the function makes. |
| `ensures io { length io.new ≡ 1 }` | Of those calls, once it returns |
| `requires* { specs.bytes_at place size }`, `ensures* { .. }` | Raw memory that it takes, or gives back. These need [a proof by hand](BY_HAND.md). |
| `spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }` | [A limit](../compiler/proving/statements/README.md#what-a-call-may-do) on what it does. The inner `λ` binds the call, and then each parameter. |

A closure's clauses follow its result's type, and its body is then a block.

```rattle
let next = |n: u8| -> u8
    requires { n < 9 }
    ensures { result ≡ n + 1 }
{ n + 1 };
```

A claim that relies on a hash has to name the two inputs that might collide. For example, `result ≡ file ⊎ Collision` is always true if `Collision` only says that some two inputs share a hash, since some always do. Write `result ≡ file ⊎ Collide result file` instead, where `Collide a b` says that `a` and `b` differ but have the same hash.

### Invariants and models

A `ghost` field states a type's invariant. Code that makes or changes such a value proves it, and code that has one may assume it. An `impl Model` says what clauses see of a type, here a number in place of its fields.

```rattle
use std::marker::Model;

#[derive(Drop)]
pub struct Even {
    n: u8,
    ghost even: { n % 2 ≡ 0 },
}

impl Model for Even {
    ghost Value = { ℕ };
    ghost Even = { λ n. n };
}

impl Even {
    #[total]
    pub fn new() -> Even
        ensures { result ≡ 0 }
    {
        Even { n: 0 }
    }
}
```

A trait can have ghost members too, which its clauses name and each impl defines. This is from [a program's crate](../tests/programs/impl_trait/cards/src/lib.rt), and [the contract reference](../compiler/proving/statements/README.md#a-traits-methods) has the rules.

```rattle
pub trait Score {
    ghost value: { Self → ℕ };

    fn score(&self) -> u8
        ensures { result ≡ value self.now };
}

impl Score for Card {
    ghost value = { λ it. it.rank };

    fn score(&self) -> u8 {
        self.rank
    }
}
```

### Empty slots and snapshots

A `std::slot::Slot<T>` is room for a `T`, with no flag. A clause sees an `Option T`, so a buffer that is partly full can be safe code. Its `put`, `get`, `get_mut`, `take` and `clear` are safe, and all but `put` require that it is full.

```rattle
pub struct Stack<T> {
    slots: [Slot<T>; 8],
    len: usize,

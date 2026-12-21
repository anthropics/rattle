# A guide to Rattle

Rattle should feel familiar if you know Rust. Each value has a single owner, who can lend it to many readers with `&` or to one writer with `&mut`, and the language has structs, enums, pattern matching, generics, traits, closures and `async`.

The main difference is that Rattle asks for a proof wherever the type system can't show that code is safe. You can then use the same machinery to prove that your code is correct. Contracts and proofs are written in AnTT, a proof assistant similar to Agda or Lean, and we explain its syntax as we go. This guide covers the basics, and [the reference](REFERENCE.md) has the detailed rules and edge cases.

## Setting up a crate

A crate keeps its code, specifications and proofs in separate folders. To learn what a crate promises, you only need to read its contracts, its `specs/`, the definitions that they import, and its Bazel file, since AnTT checks the proofs for you.

| Path | Contents |
|---|---|
| `src/` | The code and its contracts, in `.rt` files. Code without contracts can also use `.rs` files. |
| `specs/` | The definitions that contracts use, written in AnTT |
| `proofs/` | The proofs, also written in AnTT |
| `lemmas/` | Proofs that other crates can import |
| `BUILD.bazel` | A `rattle_library` or `rattle_binary` rule |

```
load("@rattle//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "program",
    deps = ["@rattle//library/std"],
)
```

The crate's name is defined in its Bazel file, and its root is `src/main.rt` or `src/lib.rt`. See [`tests/outside`](../tests/outside) for how to use Rattle from your own Bazel module. If the crate uses `thread_local!` or has a constant or static that calls into the library, like `AtomicUsize::new(0)`, add `const_eval = True` to its rule.

Building a crate also verifies it, including its [`#[test]` functions](../tests/runner/README.md), and the build fails unless every proof checks, apart from any modules that its Bazel file lists as unproved. A passing build prints nothing about its proofs except for any axioms, and `o3 = True` in a binary's rule gives you an optimized executable. A build verifies the whole crate again after each edit, so we have a few ways to iterate faster.

- **Incremental checking**: `bazel run //PACKAGE:NAME.dev` only rechecks what changed, and adding `-- --only PREFIX` narrows it to specific functions. You still need a normal build to verify the whole program.
- **Skipping proofs**: `proved = False` in a rule skips its proofs and its dependencies' proofs, and a verified crate can't depend on it. `rattle build --unproved` also skips proofs, works without Bazel, and supports `--incremental` and `--watch`. Rattle makes no guarantees for these builds, even for safe code.

## Starting without proofs

The easiest way to get started is the Rust dialect, which you get from `#![dialect(Rust)]` or a `.rs` file. In this dialect, overflows and out of bounds indices panic, floats can be NaN, and every type that you declare can be dropped. For example, Rattle proves [this function](../tests/first_programs/word_frequency/src/main.rt) safe without any contracts or handwritten proofs.

```rattle
fn normalize(word: &str) -> String {
    word.chars()
        .filter(|c| c.is_alphabetic())
        .collect::<String>()
        .to_lowercase()
}
```

This only shows that the program is safe, so it may still panic, run forever or print the wrong answer. The two dialects can call each other, and [the dialect's README](../tests/dialect/README.md) describes how it differs from Rust. The rest of this guide is about plain Rattle.

## Contracts

A contract states what a function assumes and what it guarantees.

```rattle
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { y } else { x }
}
```

The text within a clause's braces is an AnTT proposition, and it never runs. AnTT applies functions without parentheses, so `specs.larger x y` is like `specs::larger(x, y)`, and this clause reads "the return value equals the larger of `x` and `y`". The compiler puts the following names in scope for each clause:

- **Arguments**: Each of the function's parameters is available under its own name.
- **The return value**: An `ensures` clause calls it `result`.
- **Your specifications**: `specs` is the crate's own AnTT library, from its `specs/` folder. Clauses can't call Rattle functions, so this is where you define the vocabulary for your contracts.
- **Your types and constants**: `types` has the AnTT definitions that the compiler generates for them, such as `types.LIMIT`.
- **A prelude**: [Common definitions](../compiler/proving/statements/README.md#the-prelude) for numbers, lists and logic are always available, and [`ghost { from .. use .. };`](REFERENCE.md#imports) imports more.

Clauses work with mathematical values, so a `u8` is a natural number and a `Vec` is a list. We write `≡` for equality, `×` for "and", `⊎` for "or" and `→` for "implies". Signed integers have type `ℤ` and their own operators, as in `x <ℤ pos 100`.

Here is `larger`, from the crate's [`specs/Lib.antt`](../tests/programs/separate/a/specs/Lib.antt).

```antt
from Prim.Native.Nat use ℕ
from native.Bool use ltb
from std.Bool use cond

abbrev pub larger : ℕ → ℕ → ℕ
larger x y = cond (ltb x y) y x
```

After the imports, the first line says that `larger` takes two natural numbers (`ℕ`) and returns one, and the second defines it as `if x < y { y } else { x }`. `abbrev` lets proofs see through the name to its definition. See AnTT's `docs/primer.md` to learn more.

A function's contract is made up of the following clauses and attributes.

| Syntax | Meaning |
|---|---|
| No contract | The function has no undefined behavior and does no IO except through its arguments or a static, but it may panic or never return. |
| `requires { P }` | Each verified caller must prove `P`. Nothing checks it at run time. |
| `ensures { Q }` | `Q` holds if the function returns. |
| `#[never_panics]` | The function doesn't panic. |
| `#[total]` | The function doesn't panic, and it terminates if no thread is starved. A system call may block, so total code does no IO. |
| `#[unconfined]` | The function may exit and do any IO, such as `println!`. |

You can set a default for the whole crate with `#![total]` or `#![never_panics]`, and `#[partial]` opts a function out of `#![total]`. Crates in the Rust dialect generally default to `#[unconfined]`, so they can do IO anywhere. A `main` that uses `println!` has to be unconfined, so it can't be total or have an `ensures`.

References need a way to talk about change. For a `&`, `x.now` is the value that it points to. For a `&mut`, `x.old` is the value before the call and `x.new` is the value when the borrow ends. So this contract says that the new vector is the old one with `value` appended.

```rattle
pub fn push(&mut self, value: T)
    ensures { self.new ≡ self.old ++ [ value ] }
```

A contract never rules out running out of stack, and only [a special limit](../compiler/proving/statements/README.md#what-a-call-may-do) rules out running out of heap. A generic function's contract assumes that the trait methods it calls behave too. [The reference](REFERENCE.md#contracts) has the other limits, including for threads, `async` and IO.

Contracts can also describe [IO](../tests/programs/cat/src/main.rt), [locks](../tests/programs/counter/src/main.rt) and [cancellation](../tests/programs/cancel/src/main.rt). See [the notation table](../library/core/README.md#reading-a-contract) for how to read these, and [the contract reference](../compiler/proving/statements/README.md) for the other clauses.

### Invariants and models

Types can have contracts too. An invariant is a fact that verified code keeps true for every value of a type, and a model is the mathematical value that stands for it in contracts.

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

- **The invariant**: `even` is a `ghost` field, so it only exists in proofs. Code that creates or modifies an `Even` has to prove it, and any code that has an `Even` can assume it.
- **The model**: `Value` says that contracts see an `Even` as a natural number, and the next line says how to compute that number from its field (`λ n. n` is like `|n| n`). This is why `new` can simply say `result ≡ 0`.

This example leaves two goals, which the default tactic in the next section proves.

Traits can have ghost members too, as shown in [the reference](REFERENCE.md#invariants-and-models).

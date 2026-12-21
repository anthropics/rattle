# Debug-only checks

Every line in the sources of AnTT's crates (what is read is below) that mentions `debug_assert!`, `debug_assert_eq!`, `debug_assert_ne!` or `debug_assertions`, and why it may stay as it is.
Each such line is a place.
`devloop.sh` compares this table with the code (`tools/debug-only-places/places.py --check`).
The gate fails when the number of such lines in a function, or other item, differs from its row: a line added, removed, or moved to another item.

## The rule

A check that needs to be there should be an assert, not a debug assert.
Debug asserts are fine in some cases: where a condition is not expected ever to happen, and the potential bad behavior is sealed away behind an API.

So ask of each place: if the condition were false here, what is the worst that a build without debug assertions goes on to do?
If that is a silent wrong answer, the check should run in every build.
Two letters are for such a check that does not: D, where a decision or the row says why it does not, and O, for a cheap check that has not yet been turned into an `assert!`.
No row has O today. Four rows have D: two by the exception below, and two for their cost, which their rows state.

**Two rows that the question above would not let through.**
The code that the kernel generates, such as the eliminators' types that it derives from a `data` declaration, is assumed correct: making sure of it is what attacks on it are for. Code should not defensively guard against itself too much. Some tasteful `debug_assert`s are always an option.
The check of that kind in `antt-terms`, at every `data` declaration, is debug-only; that in `antt-judge` runs in every build.

By this page's question it does not fit the cases where a debug assert is fine: the worst outcome there IS a silent wrong answer, and no API seals it away.

So its rows (`data.rs` `(file)` and `globals.rs` `PreparedItem::check_into`) are an exception to this page's question. They have the letter D. The exception is not a new answer to the question for any other place.

The rule's second sentence asks for more than the question above: the harm must be sealed away behind an API.
A correct text refused, or an equality missed, is not: it goes out through the API as a wrong no.
So a check with that worst outcome runs in every build too, unless it costs too much or only answers a caller's mistake, and then its row says so.
That has been applied to every crate. Wasted steps alone are not counted: they can reach the step limit, but what AnTT then says is that it could not tell, which is true. What is left under R is a wrong message, statistic or displayed text, wasted steps, a cache that holds an earlier run's bytes for this run's, a caller's mistake answered by a limit (`StackBudget::at_thread_entry`), or a check whose row says that it should run in every build and does not.

A second rule follows.
Code that runs only with debug assertions may read, panic and keep debug-only state of its own, but it must not change a verdict, a report or a cache record.
A row that differs between builds on purpose says why.
No program checks this rule: a reviewer does.
The check of what the kernel derives for a data declaration keeps it for a report and a cache record, by running in a task of its own: it adds to no cost and no reads of the task that checks the declaration.
It differs from the rule on purpose in one thing. Where it FAILS, it does not panic: a build with debug assertions refuses the declaration as `Internal`, and a build without them admits it. So there the verdict differs between the builds, and only a fault in AnTT gets there.

## What watches the places that stay debug-only

The gate's tests run with debug assertions on.
A nightly run builds trunk twice, plain and with debug assertions, and is red wherever the two programs do not say the same of a text. It runs over `lib`, the ports, consumers' proofs and standing sets of texts.
A host, a program that links AnTT's crates, may build them without debug assertions. It then doesn't run the debug-only checks over its own texts. So about once a day Rattle's driver is built from trunk with debug assertions on, and run over Rattle's texts.

The rows with the letter D lean on such runs more than any other row, because nothing in a build without debug assertions stands behind them.
A `data` declaration is checked again only where a build with debug assertions checks it, not from a cache, and within the limits: a check that meets a limit in its own task says nothing, so a declaration that costs it that much goes unchecked with the gate green.
In the gate, and so in the nightly run of it, that covers the `data` declarations of `lib`, `lib/native`, the ports, the repository's other projects and the fixtures (`library_gate`, `native_library_gate`, `port_gate` and `project_gate` under `crates/antt/tests`; the first three fail at once if the kernel that they link has debug assertions off).
It does not cover what only a host's driver or plug-in checks: a `data` declaration that a host generates is checked again only where that host is built with debug assertions on.
A text that a generator or an attacker runs on a release build does not meet that check. Such a run has to use a build with debug assertions, or compare with another kernel. Trunk's program built with debug assertions is kept beside the shared release build for that, and the nightly's watch on the cache is set to run such a build.

## How to read a row

A row is one item with the number of places in it.
The item is the innermost function around the place, with the type or trait whose `impl` or `trait` block it stands in (`Type::f`); outside any function it is the innermost type, trait, module or macro, or `(file)`.
Where an item's places have different letters, the row carries each letter.

| letter | if the condition were false in a build without debug assertions |
|---|---|
| K | a wrong term results, and the kernel's check of the finished term refuses it |
| P | a panic follows later, in every build |
| R | a correct file is refused, steps are wasted (they can reach the step limit, where AnTT says that it could not tell), an answer does not come, or a message, statistic or displayed text is wrong |
| N | nothing happens |
| S | something that runs in every build prevents the harm; the row names it |
| D | a silent wrong answer is possible, and the row says why the check is debug-only all the same. Either it costs too much to run in every build, and the row states the cost: the rows of `antt-refiner` and `antt-values`, which hold what the elaborator writes to what it found. Or it is there to guard what the kernel itself derives ("The rule", above). Or it guards an invariant of the kernel's own code |
| O | a silent wrong answer is possible: the check is cheap and should become an `assert!`; it has not been changed yet. No row has this letter now |
| L | no check: a lint, an attribute, a compile-time bound or a value chosen at compile time |
| T | test code inside a file of other code, compiled only under `#[cfg(test)]`, so in no build that a user runs |

The rows marked K rely on the kernel's second pass, which type-checks every finished term from scratch.
If the second pass is removed, each K row must be given a letter again.

AnTT's own release build keeps debug assertions on for the one package `antt-appendvec` (`Cargo.toml`), so that crate's rows do run in every build that Cargo makes here.
A build that does not use this workspace's Cargo profiles, such as a Bazel build, must turn debug assertions on for that crate itself.
A step of `devloop.sh` ("the crates that Rattle links compile as Rattle builds them") has Clippy read the libraries of `antt-terms`, `antt-elab`, `antt-text`, `antt-ide` and `antt-appendvec` with the release profile's debug assertions and overflow checks, as Rattle's build compiles them.
It denies every warning (`-D warnings`), which Rattle's build does not do in AnTT's crates.
No other step denies warnings with debug assertions off.
The step shows that the code compiles without a warning where the debug-only places of the four crates other than `antt-appendvec` are left out. It runs no test, and it takes neither Rattle's compiler nor Rattle's other flags, its optimization level among them.

## What the tool reads, and what it cannot see

It reads `src` and `build.rs` of each crate under `crates/` and of each published kernel under `kernels/`, except the files of a module that is declared under `#[cfg(test)]`.
It does not read `crates/*/tests`, `examples` or `benches`, or `tools/`, which is not part of the checker.
It cannot see the following, so a reviewer must check them:

- a call of a function whose body is debug-only, such as `Whnf::assert`: the row is the function's, and a new call needs no row;
- `debug_assert!` under another name (`use std::debug_assert as …`), and the uses of a macro that wraps it;
- a check that runs only under a `--cfg` name of `tools/cfg/`, without mentioning `debug_assertions`;
- a place removed and another added in the same item: the count does not change;
- two items of one name in one file, such as `f` in two trait impls for one type, or `g` in two modules: they share a row, so a place moved between them passes;
- whether a row marked T is really test code;
- a module that `#[path]` loads from a file outside `crates/*/src`.

## To change the table

Run `python3 tools/debug-only-places/places.py --check` from AnTT's directory: it names each item whose count differs from its row.
`--list` prints every item and count that it finds.

- A place removed or moved: change the row's count or item, or delete the row if nothing is left.
- A new place: answer the question above.
  If the answer is a silent wrong answer, make it `assert!`. (Three of the rows with the letter D are an exception, for those checks alone: "The rule".)

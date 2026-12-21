# Running tests

A `#[test] fn name() { .. }` passes if it returns. Each runs in a process of its own, so an abort or a timeout fails only that test. `#[cfg(test)]` marks other items that only tests use. `stack/BUILD.bazel` shows the `rattle_test` rule, which runs them one at a time with `bazel/run_tests.sh`.

- **A test may have a result,** as `main` may. Then it fails if that is an `Err` or a `u8` other than 0, and nothing can call it. Outside the dialect, one that returns a `Result` has to be `#[unconfined]`.
- **`#[should_panic]`** makes it pass only if it panics, on any thread. With `(expected = "text")`, the message has to have that text.
- **`#[ignore]`** compiles and proves it, but doesn't run it.

A crate's `test_deps` are the crates that only its tests name, as in `checked`.

## Tests are proved

Tests and their helpers are proved like any function, by every build of a proved crate. So one with undefined behavior or a false `ensures` fails that build. The tests' executable gets a verdict, that it is safe.

A test may panic, so a false `assert!` fails only when it runs. Under its crate's `#![total]` or `#![never_panics]`, that takes `panics_only_if { ⊤ }`.

A test can have no `ghost` or `spec` clause, and no `requires` but `requires io`. If it has a result, its `ensures` sees the exit status, as `main`'s does.

What you write in AnTT for tests goes in one of these files, or below it, as in `halves` and `members`.

| For the crate | For its tests |
|---|---|
| `specs/Lib.antt` | `specs/ForTests.antt`, which a clause calls `ForTests` |
| `proofs/Lib.antt` | `proofs/ForTests.antt`, but a default tactic stays in `Lib.antt` |
| `Invariants.antt` or `Impls.antt` | `Invariants/ForTests.antt` or `Impls/ForTests.antt` |

To leave a module of tests unproved, name it in the crate's `unproved_tests`, with a nested one as `a-b`. Its `rattle_test` then has to say `proved = False`, as it does for tests in an `unproved` module or crate. Such a test can pass with undefined behavior, so run it in a sandbox.

## Tests that do IO

Only a function with `io` clauses can call one whose only contract is about IO. So a test of such a function says that it may do any IO, and that nothing has done any before it, as in `headers`.


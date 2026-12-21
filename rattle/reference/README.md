# The front end's reference

This is a second front end, which translates source to MIR. It doesn't define the language. It has to accept the compiler, for the bootstrap, and follows the rest of the language as a best effort. It's written in AnTT to be read, and prefers a plain rule to a fast one. Its MIR should behave like the compiler's, but isn't the same text.

`RULES.md` gives some of its rules in prose.

## Reading it

A function takes four forms: syntax, a typed tree, a typed body (statements with explicit drops, imported as `Code`), and MIR. The first and last steps are outside this folder, so it also rests on about 2,700 lines of `compiler/syntax/specs` and 1,500 of `compiler/body/specs`.

Read `src/Types.antt` first, and then `Program/Crates`, the entry point. The rules are in `Names`, `Traits`, `Typing` and `Elaboration`:

| Question | File | Definition |
|---|---|---|
| What does a path mean? | `Names/Scopes` | `resolve_rest` |
| Which name wins under globs? | `Names/Scopes` | `seen_in` |
| How are imports resolved? | `Names/Imports` | `repeat_rounds` |
| What is a thread local's stage? | `Names/Externs` | `stage_of` |
| What does a macro write? | `Macros/Expansion` | `output_of` |
| Which borrows last for ever? | `Typing/Promotion` | `is_promoted` |
| Which impls may meet a bound? | `Traits/Candidates` | `candidates` |
| Which of them does? | `Traits/Solving` | `choose` |
| In what order are types inferred? | `Typing/Bodies` | `infer` |
| Which method is called? | `Typing/Members` | `method_of` |
| Which coercion applies? | `Typing/Coercions` | `coerce` |
| How is an expression evaluated? | `Elaboration/Expressions` | `place_expression`, `value_expression` |
| When is a temporary dropped? | `Elaboration/Temporaries` | `temporary` |
| In what order are variables dropped? | `Elaboration/Jumps` | `drop_scope` |
| What is dropped after a partial move? | `Elaboration/Drops` | `pieces` |
| What does a closure capture? | `Elaboration/Captures` | `captures`, `kind_of_closure` |

Leave two folders for last. `Checks` only refuses programs, and `Encoding` writes types, tables and constants in MIR's form.

### AnTT for a Rattle programmer

| AnTT | Rattle |
|---|---|
| `abbrev pub f : A → B`, then `f a = e` | `pub fn f(a: A) -> B { e }`. Several clauses are a `match`. |
| `λ x. e` | A closure |
| `elim x [ p ↦ e ]` | `match x { p => e }` |
| `elim [ p ↦ e ]` | A closure that matches on its argument |
| `Action S A` | `fn(&mut S) -> Result<A, Failure>`. A `Result A` has no state, and `pure` is `Ok`. |
| `x ← e` and `f (← e)`, in a `do` | `let x = e?;` and `f(e?)` |
| `◌++◌` | An operator's name, with `◌` for each operand |
| `record x { a = e }` | `S { a: e, ..x }` |
| `mod M (a : A) where` | Each definition in it takes `a` first. `from M a use f` passes that once. |
| `⦃x : A⦄` | A parameter that is passed implicitly |

## What it doesn't check

It accepts some programs that the compiler refuses, and what it says of those means nothing. For example, a value that is moved twice is dropped twice. It doesn't check:

- Contracts, levels, lifetimes, borrows, moves or mutability
- That a linear value is used up and never assigned over
- That a value with a written `Drop` is only taken apart as `RULES.md` allows
- `unsafe` or pinning
- Which of core's functions a constant may call
- That each `extern "Rattle"` function has a definition
- How many traits a `dyn` lists
- Which orderings an atomic operation may be given
- That a glob doesn't hide the prelude's or an outer scope's name from a macro call
- Empty ranges such as `5..=1`, and unused parameters as in `struct S<T>;`

## Known faults

The reference translates these wrongly:

- `Any` works only for a type with no arguments, `type_name` is empty, and `needs_drop` is always true.
- Outside the library, the compiler adds `Clone` to a bound `T: Copy`, and so runs a written `clone`. The reference copies the value.
- In the Rust dialect, an operator that overflows is undefined, where it should panic.

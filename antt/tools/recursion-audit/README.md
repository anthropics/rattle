# recursion-audit

A stack overflow aborts the process: `antt check` exits with "has overflowed its stack", and a program that links AnTT dies with it.
So a recursion that goes as deep as its input should check the stack budget (`crates/antt-terms/src/stack.rs`) before it goes deeper, or be a loop.
This tool lists the recursions of `antt-terms`, `antt-judge`, `antt-proved`, `antt-proved-kernel`, `antt-proved-store`, `antt-elab`, `antt-text`, `antt-refiner`, `antt-tactics`, `antt-tree` and `antt-values` that neither check it nor are excused with a reason.
It cannot tell how deep a recursion goes.

`devloop.sh` runs it, and fails if it lists a cycle, a late check or an entry that excuses nothing, or cannot tell.

## What it does

It reads the LLVM IR of these crates, built without optimization, so that nothing is inlined but what is marked `#[inline(always)]`, as the stack checks are.
That is the call graph after monomorphization: drop glue, derived impls, closures and the standard library's adaptors are in it, as these crates instantiate them.
From the graph it takes out:

- every function that **checks the stack**.
  Such a function names `antt_terms::stack::stack_address`, which is what `StackBudget::exhausted` compiles to, the `stack_address` of another of these crates, or a function named `probe_stack`.
  Or it names a small helper of the crate that does one of those and is named `probe`, `gives_out` or `descend`, or is `termmap::Steps::step`.
  The program and the list say that such a function *asks*.
- every function that `allowed.txt` **excuses**, each with what bounds the recursion that it stands in.

It prints each cycle that is left: every function of AnTT's in it, a closure under the function that it is written in, and up to four of the functions that enter it.
For a cycle of drop glue or of the library's impls alone, it prints those that name a type of AnTT's.
A cycle that is wholly the standard library's or `serde_json`'s (a sort, a B-tree) is excused by an entry that begins with `whole cycle: `, which takes nothing out of the graph: so a type of AnTT's that nests through a `BTreeMap` is still seen.

Then it holds each function that checks the stack, and stands in a cycle, to checking first: on every path through its body, before it names anything of that cycle.
An entry that begins with `asks late: ` excepts one call, `FUNCTION -> CALLEE`.

It also prints each entry of the list that excuses nothing.
Its last line has four counts, for a program to read: the cycles, the names printed in them (`functions`), the functions that check late, and the entries that excuse nothing (`idle`).
It exits with 0 if it printed none of the three, with 1 if it printed some, and with 2 if it could not tell.

## If it reddens your change

In this order of preference:

1. Make the recursion a loop with a work list.
   A fold over a tree (an `any`, an `all`, a `find`, a `collect`) almost always can be: `Shape::walk`, `clauses::pat_walk` and `ast::Cof::any` are such loops.
   A `Drop` or a `Clone` must be: neither can refuse.
2. Have it check the stack as its first statement.
   While a declaration is being checked: `st.probe_stack()` with the store in hand, `el.metas.probe_stack()` with the elaborator.
   It unwinds, the declaration's task catches that, and the declaration is refused.
   It does not count against the step limit.

# With-functions that call their function back: matched in the clause, or given the calls, and one that stays a hole

`agda/WithNamedType.agda` has five functions with a `with` whose branches call the function back, so that the function Agda makes for the `with` (`with-N`) is in one reference cycle with it.
Where the with-clauses only match the one value, the converter writes the match in the clause, `elim e [ … ]`, and the with-function is gone; otherwise it makes the calls in the function's own clause and passes them to the with-function, which it prints at the top level (`src/passed.rs`; the README's "Agda lifts a clause's `where` helpers").
It reads no type of the with-function's leading arguments, which Agda writes normalized after the matched value (the slips module `WithNormalized` has that shape from source; `fixtures/slips/README.md`).

- `pick` is a function of a section whose parameter `s` is typed through a one-clause name, `Same k` (a copy made by a module application).
  Its `with` is matched in the clause.
  The unit test `a_with_function_s_calls_are_passed_to_it_or_its_hole_says_why` in `src/main.rs` reads the dump twice, as it is and with `Same k` replaced by `k ≡ k` in `with-44`'s type by hand: whole both times.
- `reach` has a with-branch that matches `refl` and so determines a variable of the parent's clause, `n`.

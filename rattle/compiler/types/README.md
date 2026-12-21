# Types

This crate has source types, the items that declare them, and their inference. Every pass from name resolution to lowering uses it. Start with `src/head.rt`, and then read `specs/Unify.antt`.

## Big ideas

1. **A type is an index into a table.** Each item and each body has its own table, so threads share no interner, and an item's encoding depends on nothing else.
2. **Types, bounds and witnesses have one form:** a head, its lifetimes and its children. A witness is the evidence that a bound holds. So the trait solver finds a witness just as inference finds a type.
3. **Unification ignores lifetimes and universe levels.** The borrow checker and the prover infer them afterwards.
4. **A generic associated type is two hidden traits,** one for the type and one for its bounds. So most passes treat it as any other trait's associated type (`src/family.rt`).

## Limits of generic associated types

- An argument isn't checked to be well formed. Nor is it checked against its bounds, if a header names a known impl's type.
- A type that is endless only at one instance aborts at run time.
- A method's bound can't give a value to a type that its impl's bound leaves open.
- `tests/language/families/errors/unsupported.rt` has forms that are refused.

## Limits of associated types under a `for<..>`


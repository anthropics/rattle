# Typed bodies

A typed body is what elaboration hands to the borrow checker, the proof generator and lowering. It's MIR's structured control flow with the source's types, places, moves and names. Start with `specs/Syntax.antt`. `specs/Meaning.antt` says which typed body the Rattle types in `src/` stand for, and `compiler/lower` is proved to give its MIR, if `known` admits it.

## Big ideas

1. **A body means the MIR that it lowers to.** `specs/Lowering.antt` defines that one statement at a time. It reads no lifetime and runs no analysis, so a bug in the borrow checker can't change what a program means.
2. **Elaboration writes every drop.** A drop always runs, unless its place is *flagged*. Then a write sets the flag, a move clears it, and the drop tests it (`specs/Moves.antt`). The borrow checker refuses an unflagged drop of a place that may be empty, and a value that is left undropped.
3. **Nothing is left implicit.** Every temporary, reborrow and coercion is a statement, and every bound has a witness. No later pass runs the trait solver.
4. **It lines up with MIR.** Variable *n* is local *n*, each compound type that it stores and each generic argument that it passes is one of MIR's terms, and exits have the same depths. A *point* is a statement's number in written order, and it lowers to a few adjacent MIR statements.
5. **A type is an index into its item's table.** Inferred lifetimes are left blank, and the borrow checker numbers them by position, so equal types share an entry.

## How source is written

`reference/src/Elaboration` has the rules for temporaries and captures. A `match` on only a variant or a literal reads it once, whatever a guard writes through a raw pointer. Another `match` may read a place again after a guard that runs code, and so see such a write. That is refused only where it is plain to see: if the subject is behind a raw pointer, or `&raw` or a cast takes its own variable's address. A derived `clone` copies a type that derives `Copy` and has no type parameter, even if `Copy` is in a later `#[derive]`.

| Source | In a body |
|---|---|
| Patterns, `if let`, `?` | Nested `switch`es and `branch`es, which `exit` to a shared arm. A binding is a move, a copy or a borrow. |
| Moving out of a struct | Each field has its own drop. It is refused if another crate's private fields would be left. |
| Moving out of an enum with several variants, or a struct with a written `Drop` | `unpack` empties the whole and fills its fields. |
| A linear value | It has no drop, and the borrow checker requires a move. |
| `*r = value` | `replace`, which needs no flag. |
| `v.push(v.len())` | A `reserves` note, the other arguments, and then the borrow. If an argument assigns a pointer on the way to `v`, or that way has a raw pointer, the borrow comes first. |
| `slice[index]` | A place. An index past the end faults. |
| `do .. finally` | The block is written at each way out, like a drop. |
| A closure | A struct that is generic in its captures, and a separate body. That body has a lifetime parameter for each lifetime in the struct. |

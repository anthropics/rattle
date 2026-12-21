# fixtures/passed: helpers that call the function they belong to

A small Agda development, all but `UnderAField` and `AbsurdPlace` written to make `src/passed.rs` emit text that AnTT accepts and that means something else.
The functions under test are followed by equations proved by `refl` whose right-hand sides are the values Agda 2.8.0 computed (81 of them), chosen so that a value changes if two variables of one type, two calls, two cases or two arguments are exchanged.
They do not see everything: replacing the right-hand side of each of the library's clauses in turn found 22 of 201 that no equation observes, five of them helpers' `zero` clauses that hold passed calls (`f1`, `f2`, `g4`, `g6`, `k1`).
AnTT's fixture gate re-checks them on the emitted library, `fixtures/surface/libraries/agda2antt-passed`.

`Pre` has the data types and the small functions the others use; `Base` is the other fixtures' `Base`.

- `OneType`: where-helpers with several variables of ONE type, in an order other than the parent's arguments; a place that the parent matches on.
- `ThreeDeep`: a helper of a helper of a helper, each calling the parent, so that a call is passed on twice.
- `WithFields`: a `with` on a value whose constructors have several fields of one type; nested ones whose inner matched value mentions the outer pattern's variables; `with` and `where` under one clause.
- `NamedRec`: top-level functions called `rec`, `rec1`, `e`, `k`, of the very types of what is passed in: the new arguments and the bound names must not capture them.
- `NamesACall`: helpers that only name a call, with their arguments in another order, used twice, under a λ, and in each other.
- `HeadLambdas`: clauses of different lengths, λs at the head of a body, more arguments at a mention than the helper's clauses bind, a λ with a call handed to a variable.
- `FieldOfACall`, `FieldsNested`: parents defined by copatterns whose helpers name fields of calls, `(c1 y x l).la`, with same-typed arguments permuted; more copatterns after the field.

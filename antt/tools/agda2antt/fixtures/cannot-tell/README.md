




# Five helpers that only name a recursive call
`agda/CannotTell.agda`: five functions by clauses on an indexed family `P A m`, each with a where-helper `go` that calls it back through a constructor's function-valued field.
`ee` (η at a type with one value), `te` (an argument of a stuck definition), `ae` (the matched type written through a name), `pe` and `ke` (an argument that a one-clause name computes away).
`fixtures/redump.sh` makes the dump again (Agda 2.8.0).
Agda lifts such a helper to the top level, where it and its parent are one reference cycle.
All five come out whole, and AnTT admits them (run by hand, 16 declarations; the fixture is in no library that the gate checks).
Each `go` only names a call, so the call is written where the name stood, as Agda has it, and which arguments a hypothesis takes is AnTT's business alone.
For that it had to know which of the function's arguments AnTT's hypothesis takes, and in these five it could not tell from the dump, so each stayed a group of holes:
Now no clause names a hypothesis and no helper calls its parent (`src/passed.rs`).
The converter once printed the helper back under the clause's `where` and wrote its call through an induction hypothesis that the clause named.
The unit test `a_helper_that_only_names_a_call_is_written_out` in `src/main.rs` emits the dump and reads the text.

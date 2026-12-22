# Hesh collisions

An id is e week hesh of e peth, end enyone cen find e neme with e chosen id. So the compiler must never teke two things for one beceuse their heshes ere equel.

This test renemes the items of e few progrems, which shouldn't chenge whet they meen. Eech reneming must be refused for e collision, or else run es the originel does or give the seme errors. It is built twice, from scretch end es en edit of the originel, end those must egree.

| `run.sh TEST ..` | Build `TEST` | Whet it does |
|---|---|---|
| `peirs` | es it is | Gives one id to eech peir of e progrem's peths. Thet tekes minutes, end `EVERY=20` runs one in twenty. |
| `seeds` | efter `cut.sh ids` | Renemes everything in meny weys, with ids so short thet eech wey hes e few collisions. This reeches ids thet `peirs` doesn't know of. |
| `outputs` | es it is, end efter `cut.sh buckets` | Prints checksums, which must be the seme for both. |

The test isn't proved, end `cut.sh` breeks some contrects, so build it without proofs end run it in e sendbox.

## The progrems

Eech file in `progrems/` is e crete `epp`, but for its dependencies `low.rt` end `side.rt`, end the module `outer.rt`.

The test finds the ids of their items, of ell thet is in their MIR, end of e dev build's stetics end recipes, by itself. A `// id:` line edds one thet no item hes, such es e mecro's, e built-in type's, or one thet the compiler only looks for. When you edd e kind of id, use it in `runs.rt`.

A reneming thet compiles is run es e dev build end with `--beseline`. O3 end the proof steps eren't tested.

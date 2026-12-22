

# `fixtures/left-out`, continued, for cubical Agda
`agda/LeftOutCubical.agda`: a marked binder whose type is the interval, and an erased truncating constructor.
`fixtures/redump.sh WORK left-out` makes the dump again (Agda 2.8.0).
`imported-modules.txt` lists Agda's built-in modules that the dump reaches, as for `fixtures/cubical-slips`.
`Squashed`, `SquashedVaried` and `plain` have no mark and must come out with no hole.
Each is printed by code of its own, which has its own test of the mark.
The unit test of `fixtures/left-out` (`src/main.rs`) emits the dump and compares the module with `expected/`.

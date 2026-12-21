# fixtures/cycle-order: a helper whose type names a sibling that names a recursive call

One Agda module, written for this purpose, and its dumps made BY NEED (`agda2antt dump --own --closure`).

`CycleOrder.go` and its three where-helpers are one reference cycle in the dump.
`mid = go f n` only names a recursive call, `typed : mid ≡ mid` has it in its TYPE, and `step = pick mid typed` uses both.

The converter once kept the four as holes, each printed as its signature and `= ?`, and the fixture was about their order: AnTT reads a file from the top, so `mid` had to be declared before `typed`, and a dump made by need lists the definitions in the order the walk met them, here `typed` before `mid`.
That placing is still what a cycle kept as holes gets (`ordered_units` in `src/emit/mod.rs`); `a_cycle_s_members_are_placed_names_before_uses` there pins it, with the case where the needs go round.

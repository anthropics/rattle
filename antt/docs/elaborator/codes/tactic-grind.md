# The findings of `crates/antt-elab/src/elab/forms/grind/told.rs`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

What `grind`'s own code finds. `tactic`: `grind`, or `grind_qf`, which runs the same code on facts alone.
What the columns are: `README.md`.

| Code | Variant | Kind, class | What was found | Fields |
|---|---|---|---|---|
| `grind-count-met` | `CountMet` | `TacticRefused`, `BoundMet` | It stopped at a limit of its own. `lowered`: the call's `steps n` or `fits n` has lowered the limit. `too_deep`: with `Splits`: what was met is how deep a split stands in cases and binders, not how many were made. `so_far`: values at which the goal fails by the facts that it had used. `recurs`: with `Nesting`: a function in which it nests, if one is known. | `tactic: NamedItem`; `count: Count`; `lowered: bool`; `too_deep: bool`; `so_far: Option<Box<FailsAt>>`; `not_taken: Box<NotTaken>`; `recurs: Option<Box<Recurs>>` |

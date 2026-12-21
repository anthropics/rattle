# The findings of the kind `BoundaryMismatch`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/boundary_mismatch.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `boundary-condition-failed-after-waiting` | `BoundaryConditionFailedAfterWaiting` | A comparison that a boundary rests on, and of which its maker's description does not speak (there is none, or it is an equation of levels or of universes met under a described one), had to wait for a metavariable, and failed once that was solved. The error's place is where the comparison was made. `reason`: the solver's. | `pair: Box<PairThatWaited>`; `reason: Reason`; `waited: Box<Waited>` |
| `cap-of-a-pair-at-a-composite-type` | `CapOfAPairAtACompositeType` | In a pair that is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`, the cap is not a side coerced back along the type's tube. `face`: the side's face. | `face: ShownTerm`; `want: ShownTerm`; `got: ShownTerm`; `reason: Reason` |

# The findings of the kind `ExpectedDataType`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/expected_data_type.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `elim-with-a-motive-on-an-open-type` | `ElimWithAMotiveOnAnOpenType` | The type of what an `elim … as` matches on is not determined yet. The error's place is the whole `elim`. | `undetermined: Box<Undetermined>` |
| `elim-with-a-motive-on-no-data-type` | `ElimWithAMotiveOnNoDataType` | What an `elim … as` matches on is an element of no data type. The error's place is the whole `elim`. | `actual: ShownTerm`; `reason: Reason` |

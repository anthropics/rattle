# The findings of the kind `TypeMismatch`, codes from `t` to `z`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/type_mismatch.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `takes-no-level-arguments` | `TakesNoLevelArguments` | Level arguments are written after something that takes none. | `after: Unleveled` |
| `tcoe-begins-elsewhere` | `TcoeBeginsElsewhere` | What a `tcoe` moves has another type than the one at which the line begins. `expected`: where the line begins, at the indices of what is moved. | `actual: ShownTerm`; `expected: ShownTerm`; `reason: Reason` |
| `too-many-arguments-for-a-constructor` | `TooManyArgumentsForAConstructor` | A constructor that states its own type is written with more explicit arguments than it has explicit fields. | `constructor: NamedItem`; `explicit_fields: usize`; `written: usize` |
| `too-many-arguments-for-this-constructor` | `TooManyArgumentsForThisConstructor` | A constructor that is checked against its data type is written with arguments beyond its last field, the first of them not named. The error stands at that one. `fields`: its fields, implicit ones too. `implicit_left_out`: the implicit ones among them that the text leaves out. `written`: the places that are written, or left open by a section. | `fields: usize`; `implicit_left_out: usize`; `written: usize` |
| `tuple-at-a-composite-type` | `TupleAtACompositeType` | A tuple that is no pair is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`. | `components: usize` |

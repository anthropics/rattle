# The findings of the kind `TypeMismatch`, codes from `m` to `n`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/type_mismatch.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-constructor-pattern-at-a-decided-value` | `MatchConstructorPatternAtADecidedValue` | A constructor pattern stands where the match's equations have decided a value that has no constructor at its head (the matches specification, 4.7, 12.5). `slot`: the value that the equations have decided, with its type. | `of: Box<Of>`; `slot: Box<Valued>` |
| `match-pattern-at-a-dimension` | `MatchPatternAtADimension` | A constructor pattern or a tuple pattern stands at a dimension, which a pattern binds and does not match (the matches specification, 15.5). `entry`: the dimension at which the pattern stands. | `of: Box<Of>`; `entry: Box<Entry>` |
| `missing-field` | `MissingField` | A record value at a record type with no name lacks a field: `field` is the first, `fields` are all that the type has. | `field: NamedItem`; `of: ShownTerm`; `fields: Vec<NamedItem>`; `reason: Reason` |
| `missing-fields-of-a-record` | `MissingFieldsOfARecord` | A record value at a declared record lacks fields. All of them are named. (At a record type with no name: `Finding::MissingField`.) | `record: NamedItem`; `fields: Vec<NamedItem>` |
| `motive-gives-another-type` | `MotiveGivesAnotherType` | The motive of an `elim … as`, at what is matched on, gives another type than the one that is expected of the `elim`. The error's place is the motive. `actual`: what the motive gives. | `expected: ShownTerm`; `actual: ShownTerm`; `reason: Reason` |
| `motive-has-another-type` | `MotiveHasAnotherType` | The motive of an `elim … as` is a name, a projection or an application, and its type is not that of a motive for what is matched on. The error's place is the motive. | `expected: ShownTerm`; `actual: ShownTerm`; `reason: Reason` |
| `motives-are-not-one-for-each-type` | `MotivesAreNotOneForEachType` | An `elim … as` has several motives, and they are not as many as the types that are declared together with the type of what it matches on. The error's place is the motives after the first. `written`: how many motives are written. `types`: the types, in the order of their declaration: one, or those of a `mutual` block. | `written: usize`; `types: Vec<NamedItem>` |
| `mutual-data-differ-in-implicit-parameters` | `MutualDataDifferInImplicitParameters` | A `data` declaration of a `mutual` block makes other parameters implicit, or under other names, than the first. `first`: the first `data` declaration of the block. `nth`: the first parameter in which they differ, from 1, those of the enclosing `mod _` blocks counted. | `declared: NamedItem`; `first: Box<NamedItem>`; `nth: usize` |

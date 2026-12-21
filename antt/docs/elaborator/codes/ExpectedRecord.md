# The findings of the kind `ExpectedRecord`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/expected_record.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-argument-of-a-call-is-at-no-record-type` | `MatchArgumentOfACallIsAtNoRecordType` | Where the pattern has a tuple or a record, a recursive call passes something whose type is no record type with the pattern's field: so antt cannot go down into it, to see whether the call passes a part of the pattern (the matches specification, 11.8). The error's place is the call. `call`: the recursive call. `value`: what the call passes at that place, and its type. `head`: the head form of that type. `reason`: Where the type is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty. | `of: Box<Of>`; `call: Box<Call>`; `value: Box<Valued>`; `head: HeadKind`; `reason: Reason` |
| `match-records-pattern-at-no-record` | `MatchRecordsPatternAtNoRecord` | A record's pattern stands at a type that is no record type (the matches specification, 8.1, 4.7, 13.3). The fields are as of a tuple pattern's refusal. | `of: Box<Of>`; `matched: Option<Box<Entry>>`; `slot: Box<Valued>`; `head: HeadKind`; `reason: Reason` |
| `match-tuple-pattern-at-no-record` | `MatchTuplePatternAtNoRecord` | A tuple pattern stands at a type that is no `×` type: no record type at all, a declared record, or a record type with other labels (the matches specification, 8.1, 4.7, 13.3). `matched`: the argument or the field at which the pattern stands, where that is a variable of the match. `slot`: what stands at the pattern's place, with its type. `head`: the head form of that type. `reason`: Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty. | `of: Box<Of>`; `matched: Option<Box<Entry>>`; `slot: Box<Valued>`; `head: HeadKind`; `reason: Reason` |
| `open-at-no-record` | `OpenAtNoRecord` | An `open` line opens a value that is of no record type, or of another than a front end says. `opens`: the declared record that a front end names for the value; a text names none. | `opens: Option<NamedItem>`; `actual: ShownTerm`; `reason: Reason` |
| `opened-field-of-no-declared-record` | `OpenedFieldOfNoDeclaredRecord` | A record opens a field whose type is no declared record. | `actual: ShownTerm`; `reason: Reason` |

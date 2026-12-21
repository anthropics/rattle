# The findings of the kind `ExpectedFunctionType`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/expected_function_type.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `applied-at-an-open-type` | `AppliedAtAnOpenType` | Something is applied to an argument, and its type is not determined yet. | `undetermined: Box<Undetermined>` |
| `applied-at-no-function-type` | `AppliedAtNoFunctionType` | Something is applied to an argument, and its type is no function type and no extension type. `left_over`: where that type takes no argument whatever comes, and the call's head has a name. | `actual: ShownTerm`; `left_over: Option<LeftOver>`; `reason: Reason` |
| `clause-binds-too-few-dimensions` | `ClauseBindsTooFewDimensions` | A clause writes patterns for some of the dimensions of an extension type in its function's signature, and not for all. `expected`: the signature from the first of those patterns on. `in_the_match`: of which match it is a refusal, where the compiler of matches finds it: in clauses that match. | `writes: usize`; `arity: usize`; `expected: ShownTerm`; `reason: Reason`; `in_the_match: Option<Box<Of>>` |
| `cube-applied-to-too-few-dimensions` | `CubeAppliedToTooFewDimensions` | An element of an extension type is applied to fewer dimensions than the type has. | `given: usize`; `arity: usize`; `actual: ShownTerm`; `reason: Reason` |
| `declared-implicit-at-no-function-type` | `DeclaredImplicitAtNoFunctionType` | A head's declared type has an implicit argument at a position where, after the arguments before it, the head's type is no function type. | `head: Box<NamedItem>`; `implicit: Box<NamedItem>`; `actual: ShownTerm`; `reason: Reason` |

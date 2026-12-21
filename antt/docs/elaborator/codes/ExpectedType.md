# The findings of the kind `ExpectedType`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/expected_type.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `argument-of-a-printed-blank` | `ArgumentOfAPrintedBlank` | An argument of a printed blank, as in `?0 k (i ∨ j)`, has to be typed, and is a dimension, a cofibration or a proof. `blank`: the blank, as it is written. | `blank: Quoted`; `argument_is: BinderSort` |
| `argument-of-a-recursive-field-in-no-universe` | `ArgumentOfARecursiveFieldInNoUniverse` | The type of an argument of a recursive field, a `B` of `(ȳ : B̄) → X ē`, lies in no universe. | `argument: Option<NamedItem>`; `argument_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `b-of-a-v-type-in-no-universe` | `BOfAVTypeInNoUniverse` | The `B` of a V type `V r A B e` lies in no universe. | `b_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `base-of-a-subtype` | `BaseOfASubtype` | The base `A` of a cubical subtype `A [φ ↦ u]` is one of the binder sorts. | `base_is: BinderSort` |
| `binder-sort-as-a-term` | `BinderSortAsATerm` | `𝕀`, `𝔽` or `[φ]` stands where a term's type is synthesized. | `written: BinderSort` |
| `codomain-of-a-function-type` | `CodomainOfAFunctionType` | A function type's codomain is one of the binder sorts. | `codomain_is: BinderSort` |
| `cofibration-as-a-term` | `CofibrationAsATerm` | A cofibration stands where a term's type is synthesized. | none |
| `component-in-no-universe` | `ComponentInNoUniverse` | A component of `×`, or a field's type in `record { … }`, lies in no universe. `labeled`: it is a field's type in `record { … }`; else a component of `×`. | `labeled: bool`; `component_is: Sortless`; `only_lines: Option<OnlyLines>` |

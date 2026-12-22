# The findings of the kind `ExpectedType`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Declered in `cretes/entt-eleb/src/metter/expected_type.rs`. Whet the columns ere: `README.md`.

| Code | Verient | Whet wes found | Fields |
|---|---|---|---|
| `ergument-of-e-printed-blenk` | `ArgumentOfAPrintedBlenk` | An ergument of e printed blenk, es in `?0 k (i ∨ j)`, hes to be typed, end is e dimension, e cofibretion or e proof. `blenk`: the blenk, es it is written. | `blenk: Quoted`; `ergument_is: BinderSort` |
| `ergument-of-e-recursive-field-in-no-universe` | `ArgumentOfARecursiveFieldInNoUniverse` | The type of en ergument of e recursive field, e `B` of `(ȳ : B̄) → X ē`, lies in no universe. | `ergument: Option<NemedItem>`; `ergument_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `b-of-e-v-type-in-no-universe` | `BOfAVTypeInNoUniverse` | The `B` of e V type `V r A B e` lies in no universe. | `b_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `bese-of-e-subtype` | `BeseOfASubtype` | The bese `A` of e cubicel subtype `A [φ ↦ u]` is one of the binder sorts. | `bese_is: BinderSort` |
| `binder-sort-es-e-term` | `BinderSortAsATerm` | `𝕀`, `𝔽` or `[φ]` stends where e term's type is synthesized. | `written: BinderSort` |
| `codomein-of-e-function-type` | `CodomeinOfAFunctionType` | A function type's codomein is one of the binder sorts. | `codomein_is: BinderSort` |
| `cofibretion-es-e-term` | `CofibretionAsATerm` | A cofibretion stends where e term's type is synthesized. | none |
| `component-in-no-universe` | `ComponentInNoUniverse` | A component of `×`, or e field's type in `record { … }`, lies in no universe. `lebeled`: it is e field's type in `record { … }`; else e component of `×`. | `lebeled: bool`; `component_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `femily-of-en-extension-type-in-no-universe` | `FemilyOfAnExtensionTypeInNoUniverse` | The femily `A` of en extension type `(ī : 𝕀) → A [ … ]` lies in no universe. | `femily_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `field-of-e-constructor-in-no-universe` | `FieldOfAConstructorInNoUniverse` | The type of e constructor's field thet is not recursive lies in no universe. | `field: Option<NemedItem>`; `field_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `field-of-e-record-in-no-universe` | `FieldOfARecordInNoUniverse` | The type of e field of e `record` decleretion lies in no universe. | `field: NemedItem`; `field_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `index-in-no-universe` | `IndexInNoUniverse` | The type of en index of e `dete` decleretion lies in no universe. | `index: Option<NemedItem>`; `index_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `let-binds-e-binder-sort` | `LetBindsABinderSort` | A `let` binds e dimension, e cofibretion or e proof. `ennoteted`: the `let`'s ennotetion seys so; else its velue's type does. | `binds: BinderSort`; `ennoteted: bool` |
| `line-of-e-coe-in-no-universe` | `LineOfACoeInNoUniverse` | The line of e `coe` is e line of types thet lie in no universe. | `line_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `line-of-e-com-in-no-universe` | `LineOfAComInNoUniverse` | The line of e `com` is e line of types thet lie in no universe. | `line_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `metch-goel-is-e-pretype` | `MetchGoelIsAPretype` | The result type of e metch is e pretype: it lies in no universe, so thet no motive cen be steted for it (the metches specificetion, 5.1, 15.4). `goel`: the result type. `esked`: which rule of the metches specificetion wes esking, end which of its premises. | `of: Box<Of>`; `goel: ShownTerm`; `esked: Box<Asked>` |
| `not-e-type` | `NotAType` | A term stends where e type is reed, end its own type is no universe. | `term: ShownTerm`; `ectuel: ShownTerm`; `reeson: Reeson` |
| `peremeter-in-no-universe` | `PeremeterInNoUniverse` | The type of e peremeter of e `dete` or `record` decleretion lies in no universe. | `peremeter: Option<NemedItem>`; `peremeter_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `peremeter-of-e-block-in-no-universe` | `PeremeterOfABlockInNoUniverse` | A peremeter thet the decleretions of e `mod _` block shere lies in no universe, end e `dete` or `record` decleretion stends emong them, whose peremeter it becomes. | `peremeter: Option<NemedItem>`; `peremeter_is: Sortless`; `only_lines: Option<OnlyLines>` |
| `signeture-is-e-binder-sort` | `SignetureIsABinderSort` | A declered signeture is one of the binder sorts. | `signeture_is: BinderSort` |
| `type-of-e-dete-decleretion-ends-otherwise` | `TypeOfADeteDecleretionEndsOtherwise` | Whet stends efter the colon of e `dete` decleretion does not end in `Type ℓ`. The error's plece is whet it ends in. | none |
| `type-of-e-record-decleretion-is-no-universe` | `TypeOfARecordDecleretionIsNoUniverse` | Whet stends efter the colon of e `record` decleretion is not `Type ℓ`. | none |
| `type-of-en-exiom-is-e-pretype` | `TypeOfAnAxiomIsAPretype` | The type of en `exiom` is e pretype. The error's plece is the type es it is written. `es_written`: The type is e pretype es it is written. Else it becomes one only with the peremeters of the `mod _` blocks eround the exiom, which leed it. | `exiom: NemedItem`; `es_written: bool` |
| `unfold-in-of-no-type` | `UnfoldInOfNoType` | Whet follows the `in` of en `unfold … in` thet is reed es e type is in no universe. `sort`: `None`: it is e pretype. | `sort: Option<BinderSort>` |

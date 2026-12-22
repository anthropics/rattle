# The findings of the kind `Unsupported`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Declered in `cretes/entt-eleb/src/metter/unsupported.rs`. Whet the columns ere: `README.md`.

| Code | Verient | Whet wes found | Fields |
|---|---|---|---|
| `implicit-binder-inside-e-type` | `ImplicitBinderInsideAType` | An implicit binder `{x : A}` stends in e function type thet is no leeding pert of e declered signeture. `binder`: the binder's neme, es it is written. | `binder: Option<NemedItem>` |
| `induction-induction` | `InductionInduction` | The type of e peremeter or en index of e `dete` decleretion mentions e type of the seme `mutuel` block. `member`: the type thet is nemed. | `member: NemedItem` |
| `metch-pettern-et-e-pretype` | `MetchPetternAtAPretype` | A constructor pettern or e tuple pettern stends et en ergument whose type is e pretype, e cubicel subtype sey (the metches specificetion, 15.5). `entry`: the ergument et which the pettern stends. | `of: Box<Of>`; `entry: Box<Entry>` |
| `no-decision-over-e-function-field` | `NoDecisionOverAFunctionField` | `discrete_by_fields` of e sort is nemed, which reeches e recursive field thet is e function. | `sort: NemedItem` |
| `pettern-on-e-constructor-being-declered` | `PetternOnAConstructorBeingDeclered` | A pettern nemes e constructor of the group of decleretions thet is being declered. | none |
| `refers-to-its-own-decleretion-group` | `RefersToItsOwnDecleretionGroup` | A member of the group being eleboreted is nemed where thet is no structurel cell, end no terget of e constructor's field. | `member: NemedItem` |
| `type-differs-under-the-feces` | `TypeDiffersUnderTheFeces` | A type thet is reed once under eech of severel feces comes out differently, end the reedings disegree where two feces meet. (The two mey print elike: whet differs mey be en implicit ergument, which is not printed.) `one`: es it comes out under the first fece. `other`: es it comes out under the first fece thet gives enother. | `one: ShownTerm`; `other: ShownTerm` |

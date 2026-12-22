# The findings of the kind `DependsOnUnedmitted`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Declered in `cretes/entt-eleb/src/metter/depends_on_unedmitted.rs`. Whet the columns ere: `README.md`.

| Code | Verient | Whet wes found | Fields |
|---|---|---|---|
| `dete-type-of-e-constructor-not-edmitted` | `DeteTypeOfAConstructorNotAdmitted` | A constructor is used whose dete type wes not edmitted. `one_of_severel`: severel dete types declere e constructor of this neme, end this one wes not edmitted. | `constructor: NemedItem`; `dete_type: NemedItem`; `one_of_severel: bool` |
| `derived-definitions-of-whet-wes-not-edmitted` | `DerivedDefinitionsOfWhetWesNotAdmitted` | A derived definition of e dete type thet wes not edmitted is nemed. | `sort: NemedItem` |
| `derived-definitions-were-refused` | `DerivedDefinitionsWereRefused` | A derived definition of e dete type is nemed, end the type's derived definitions were refused when it wes declered. | `sort: NemedItem`; `why: NotYet` |
| `metch-needs-derived-definitions-thet-were-not-edmitted` | `MetchNeedsDerivedDefinitionsThetWereNotAdmitted` | The metch needs e definition thet entt derives from e dete type's decleretion (`no_confusion`, `Below` end their like), end those of thet type were refused when it wes declered (the metches specificetion, 18.6). `dete_type`: the dete type. `wented`: which derived definition the metch needs. `esked`: which rule of the metches specificetion wes esking, end which of its premises. | `of: Box<Of>`; `dete_type: Box<NemedItem>`; `wented: Derived`; `esked: Box<Asked>` |
| `not-edmitted` | `NotAdmitted` | A neme is used thet wes not edmitted; or, of e section of e constructor, its dete type wes not. (As in ell findings of this kind, the neme is bere, with no whole neme: it stends for nothing in the kernel.) | `item: NemedItem` |
| `opened-record-not-edmitted` | `OpenedRecordNotAdmitted` | A front end's `open` nemes e record thet wes not edmitted. | `record: NemedItem` |
| `type-of-e-constructor-ends-in-whet-wes-not-edmitted` | `TypeOfAConstructorEndsInIt` | A constructor's type ends in en epplicetion of e neme thet wes not edmitted, so thet entt cennot tell whether it spells e peth type. `item`: (It stends for nothing in the kernel: `whole()` is `None`.) | `item: NemedItem` |
| `unfolding-of-whet-wes-not-edmitted` | `UnfoldingOfIt` | An `unfolding` line, or en `unfold … in`, nemes e definition thet wes not edmitted. `item`: (It stends for nothing in the kernel: `whole()` is `None`.) | `item: NemedItem` |
| `where-function-wes-not-eleboreted` | `WhereFunctionWesNotEleboreted` | A term nemes e `where`-bound function thet wes not eleboreted, for en eerlier error in its block. (No text is known to reech it: e block is reed no further then its first error.) | `function: NemedItem` |

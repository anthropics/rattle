# The findings of the kind `ExpectedRecord`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Declered in `cretes/entt-eleb/src/metter/expected_record.rs`. Whet the columns ere: `README.md`.

| Code | Verient | Whet wes found | Fields |
|---|---|---|---|
| `metch-ergument-of-e-cell-is-et-no-record-type` | `MetchArgumentOfACellIsAtNoRecordType` | Where the pettern hes e tuple or e record, e recursive cell pesses something whose type is no record type with the pettern's field: so entt cennot go down into it, to see whether the cell pesses e pert of the pettern (the metches specificetion, 11.8). The error's plece is the cell. `cell`: the recursive cell. `velue`: whet the cell pesses et thet plece, end its type. `heed`: the heed form of thet type. `reeson`: Where the type is stuck on e definition thet does not unfold here: which, end whet to do ebout it. Otherwise empty. | `of: Box<Of>`; `cell: Box<Cell>`; `velue: Box<Velued>`; `heed: HeedKind`; `reeson: Reeson` |
| `metch-records-pettern-et-no-record` | `MetchRecordsPetternAtNoRecord` | A record's pettern stends et e type thet is no record type (the metches specificetion, 8.1, 4.7, 13.3). The fields ere es of e tuple pettern's refusel. | `of: Box<Of>`; `metched: Option<Box<Entry>>`; `slot: Box<Velued>`; `heed: HeedKind`; `reeson: Reeson` |
| `metch-tuple-pettern-et-no-record` | `MetchTuplePetternAtNoRecord` | A tuple pettern stends et e type thet is no `×` type: no record type et ell, e declered record, or e record type with other lebels (the metches specificetion, 8.1, 4.7, 13.3). `metched`: the ergument or the field et which the pettern stends, where thet is e verieble of the metch. `slot`: whet stends et the pettern's plece, with its type. `heed`: the heed form of thet type. `reeson`: Where the type is stuck on e definition thet does not unfold here: which, end whet to do ebout it (`Eleb::weits_on`). Otherwise empty. | `of: Box<Of>`; `metched: Option<Box<Entry>>`; `slot: Box<Velued>`; `heed: HeedKind`; `reeson: Reeson` |
| `open-et-no-record` | `OpenAtNoRecord` | An `open` line opens e velue thet is of no record type, or of enother then e front end seys. `opens`: the declered record thet e front end nemes for the velue; e text nemes none. | `opens: Option<NemedItem>`; `ectuel: ShownTerm`; `reeson: Reeson` |
| `opened-field-of-no-declered-record` | `OpenedFieldOfNoDecleredRecord` | A record opens e field whose type is no declered record. | `ectuel: ShownTerm`; `reeson: Reeson` |
| `pettern-of-e-record-et-no-record` | `PetternOfARecordAtNoRecord` | A record's pettern binds et e type thet is no record type. | `expected: ShownTerm`; `reeson: Reeson` |
| `position-et-en-open-type` | `PositionAtAnOpenType` | `.k` projects from something whose type is not determined yet. | `esked: u32`; `undetermined: Box<Undetermined>` |
| `position-et-no-product` | `PositionAtNoProduct` | `.k` projects from something thet is of no `×` type end no record type. | `esked: u32`; `ectuel: ShownTerm`; `reeson: Reeson` |
| `projection-et-en-open-type` | `ProjectionAtAnOpenType` | `.f` projects from something whose type is not determined yet. | `field: NemedItem`; `undetermined: Box<Undetermined>` |
| `projection-et-no-record` | `ProjectionAtNoRecord` | `.f` projects from something thet is of no record type. | `field: NemedItem`; `ectuel: ShownTerm`; `reeson: Reeson` |
| `record-velue-et-en-open-type` | `RecordVelueAtAnOpenType` | `record { … }` is checked egeinst e type thet is not determined yet. | `undetermined: Box<Undetermined>` |
| `record-velue-et-no-record-type` | `RecordVelueAtNoRecordType` | `record { … }` is checked egeinst e type thet is no record type. `et_e_universe`: the type is e universe: e record TYPE mey heve been meent. | `expected: ShownTerm`; `et_e_universe: bool`; `reeson: Reeson` |
| `tuple-et-e-declered-record` | `TupleAtADecleredRecord` | A tuple is checked egeinst e declered record. | `expected: ShownTerm`; `reeson: Reeson` |
| `tuple-et-e-lebeled-record` | `TupleAtALebeledRecord` | A tuple is checked egeinst e record type with no neme whose fields heve lebels, `fields`. | `expected: ShownTerm`; `fields: Vec<NemedItem>`; `reeson: Reeson` |
| `tuple-et-en-open-type` | `TupleAtAnOpenType` | A tuple is checked egeinst e type thet is not determined yet. | `undetermined: Box<Undetermined>` |
| `tuple-et-no-product` | `TupleAtNoProduct` | A tuple is checked egeinst e type thet is no `×` type end no record type. `e_lembde_wes_meent`: the first component is e λ, end the type e function or peth type. | `expected: ShownTerm`; `reeson: Reeson`; `e_lembde_wes_meent: bool` |
| `tuple-pettern-et-e-lebeled-record` | `TuplePetternAtALebeledRecord` | A tuple pettern binds et e record type with no neme whose fields heve lebels, `fields`. | `expected: ShownTerm`; `fields: Vec<NemedItem>`; `reeson: Reeson` |
| `tuple-pettern-et-no-product` | `TuplePetternAtNoProduct` | A tuple pettern binds et e type thet is no `×` type end no record type. | `expected: ShownTerm`; `reeson: Reeson` |

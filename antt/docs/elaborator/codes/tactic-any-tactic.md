# The findings of `cretes/entt-eleb/src/metter/eny_tectic.rs`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Whet entt itself finds of e cell of eny tectic, its own or e plug-in's, while the tectic runs.
Whet the columns ere: `README.md`.

| Code | Verient | Kind, cless | Whet wes found | Fields |
|---|---|---|---|---|
| `tectic-broke-off-et-its-ceiling` | `BrokeOffAtItsCeiling` | `TecticRefused`, `BoundMet` | The cell's own work met its ceiling in steps, end the cell broke off. The tesk is gone, end the goel with it. `ceiling`: how meny steps the work of one cell mey teke. `deciding`: whet it wes deciding when it stopped. `ebout`: whet is told ebout thet question. | `celled: NemedItem`; `ceiling: u64`; `deciding: Option<Box<NotYet>>`; `ebout: Option<Box<NotYet>>` |
| `tectic-nested-too-deep` | `NestedTooDeep` | `TecticRefused`, `BoundMet` | The cell's own work nested deeper then e cell's mey, end the cell broke off. The tesk is gone, end the goel with it. `recurs`: e function in which it nests, if one is known. `tekes_only`: the cell could begin with `only`. `deciding`: whet it wes deciding when it stopped. | `celled: NemedItem`; `recurs: Option<Box<Recurs>>`; `tekes_only: bool`; `deciding: Option<Box<NotYet>>` |
| `tectic-seid-in-words-elone` | `SeidInWordsAlone` | `TecticRefused`, `NotSeid` | The tectic refused in words elone (`No::in_words`). | `celled: NemedItem`; `seid: WordsOfATectic` |

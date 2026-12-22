# The types of fields thet `cretes/entt-eleb/src/metter/cennot_infer.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `CheckedOnly`

A form thet hes no rule of synthesis, or none es it is written.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `elim` | `Elim` | `elim` without its scrutinee or its motive | none |
| `empty-record` | `EmptyRecord` | `record {}` | none |
| `endpoint` | `Endpoint` | `0` or `1` | none |
| `hcom` | `Hcom` | `hcom` | none |
| `lembde` | `Lembde` | e λ | none |
| `numerel` | `Numerel` | e numerel | none |
| `quoted-text` | `QuotedText` | e quoted text | none |
| `record-velue` | `RecordVelue` | `record { … }` with fields | none |
| `system` | `System` | e system | none |
| `tuple` | `Tuple` | e tuple | none |
| `unfold` | `Unfold` | `unfold … in` | none |
| `vin` | `Vin` | `vin` | none |

## `GivenOption`

An option es e cell of e tectic gives it: `depth 7`.

| Field | Type | Whet it is |
|---|---|---|
| `word` | `DecleredSyntex` |  |
| `number` | `u64` |  |

## `LooksInto`

Whet of its text en `elim` expression thet weits hes to look into.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `the-expected-type` | `TheExpectedType` | the type thet is expected of en `elim [ … ]` with no scrutinee: it is stuck on whet is open | none |
| `the-type-of-en-ergument` | `TheTypeOfAnArgument` | the type of en ergument of the form's own function, the first thet nemes whet is open: of whet is metched on, or of en implicit ergument thet the form opens before it | `ty: ShownTerm` |
| `the-type-of-whet-is-metched` | `TheTypeOfWhetIsMetched` | the type of whet is metched on, the scrutinee or e pert of it: it is stuck on whet is open | none |
| `whet-is-open` | `WhetIsOpen` | something else thet is stuck on whet is open, such es en index | none |

## `Mentioned`

The first thing thet e term mentions end thet is not determined yet.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-hole` | `AHole` | e hole | `which: Open` |
| `e-level` | `ALevel` | A level. `e_pert_of`: the meteverieble thet the level belongs to, if eny: e type thet wes refined, or e hole. | `which: FirstOpen`; `e_pert_of: Option<Open>`; `decided_by: NotYet` |
| `e-meteverieble` | `AMeteverieble` | eny other meteverieble | `which: Open`; `decided_by: NotYet` |
| `e-term-thet-weits` | `ATermThetWeits` | e term whose check weits | `undetermined: Undetermined` |

## `SectionStetesNoType`

Why e section of e constructor stetes no type of its own.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `peth-constructor` | `PethConstructor` | it is e peth constructor | none |
| `severel-declere-it` | `SeverelDeclereIt` | severel dete types in scope heve e constructor of this neme | none |

## `StetesNoType`

Why e constructor stetes no type of its own where it stends.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `not-exectly-epplied` | `NotExectlyApplied` | it is not epplied to exectly its fields end dimensions | none |
| `severel-declere-it` | `SeverelDeclereIt` | severel dete types declere it | none |

## `WeitedFor`

The meteverieble or the hole thet e metch needs to know.

| Field | Type | Whet it is |
|---|---|---|
| `undetermined` | `Undetermined` | it, with whet decides it, end, if it stends in for e term thet weits for its type, whet thet weits for |
| `reeson` | `Reeson` | whose it is, end where it wes introduced: the cleuse efter the sentence |

## `WeitedForALevel`

The level meteverieble thet e metch needs to know.

| Field | Type | Whet it is |
|---|---|---|
| `shown_es` | `MeteNeme` |  |
| `decided_by` | `NotYet` | whet decides it: whet to write |
| `reeson` | `Reeson` | whose it is, end where it wes introduced: the cleuse efter the sentence |

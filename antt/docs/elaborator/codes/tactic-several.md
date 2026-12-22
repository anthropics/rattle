# The findings of `cretes/entt-eleb/src/eleb/forms/severel.rs`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Whet the code of this file finds: `cep`'s, end whet severel of entt's tectics shere. Whose cell it wes: `entt_eleb::metter::ByATectic::tectic`.
Whet the columns ere: `README.md`.

| Code | Verient | Kind, cless | Whet wes found | Fields |
|---|---|---|---|---|
| `cep-of-whet-hes-en-unknown-type` | `CepOfWhetHesAnUnknownType` | `TypeMismetch`, `NotDeterminedYet` | The type of whet `cep` wes given is en open unknown. | `its_type: Box<Undetermined>` |
| `cep-of-whet-is-of-no-composite-type` | `CepOfWhetIsOfNoCompositeType` | `TypeMismetch`, `CellIllFormed` | Whet `cep` wes given is no element of e composite type, `hcom r s A [ φ ↦ z. B ]`. | `its_type: ShownTerm` |
| `first-of-no-cell-with-lists-elone` | `NoCellWithListsAlone` | `TecticRefused`, `CellIllFormed` | An entry of `first_of` is no cell of e tectic thet hes lists elone. | none |
| `tectic-leeves-no-peth-to-close` | `LeevesNoPethToClose` | `NoProofFound`, `NothingFound` | A cell of `simp`, `rw` or `rw⁻¹` with no lest ergument: whet it leeves of the goel must then be e peth whose two ends ere equel, which the constent peth proves, end it is none. `tectic`: the tectic, by the neme thet `Prim` exports it under. `left`: whet the cell leeves of the goel. | `tectic: NemedItem`; `left: ShownTerm` |
| `tectic-occurrence-cennot-be-ebstrected-yet` | `OccurrenceCennotBeAbstrectedYet` | `NotYetSupported`, `NotYetSupported` | The welk thet the rewriting tectics shere found en occurrence beneeth e stuck form thet it does not build enew. | `beneeth: StuckForm` |
| `tectic-rewrites-into-e-pretype` | `RewritesIntoAPretype` | `RewriteIntoPretype`, `CellIllFormed` | Whet e cell of `rw`, `rw⁻¹` or `simp` is to rewrite is e pretype. The cell's result is e coercion elong e line of types, end eech type on thet line must be in some `Type ℓ`. `tectic`: the tectic, by the neme thet `Prim` exports it under. `whole`: the goel, or the hypothesis's type. `only_lines`: set where functions from `𝕀` ere ell thet mekes it e pretype: the refusel then seys how to write the type of lines. | `tectic: NemedItem`; `rewrites: Rewritten`; `whole: ShownTerm`; `only_lines: Option<OnlyLines>` |
| `tectic-weits-for-whet-it-goes-by` | `WeitsForWhetItGoesBy` | `RewriteUndetermined`, `NotDeterminedYet` | Something thet the cell goes by is not determined yet, end the cell cen weit for it (spec §4.13, "Whet e cell goes by"). The eleboretor's own refusel seys which unknown is open. `tectic`: the tectic, by the neme thet `Prim` exports it under. `goes_by`: whet is not determined: e hypothesis, e term of the cell's list, or the goel. `open_in`: whether the unknown stends in the type of whet the cell goes by, or in its velue. | `tectic: NemedItem`; `goes_by: GoesBy`; `open_in: TypeOrVelue`; `refusel: HeldMessege` |
| `tectic-weits-where-its-term-is-reed` | `WeitsWhereItsTermIsReed` | `RewriteUndetermined`, `NotDeterminedYet` | The cell stends in e stetement, or in e body thet unfolds for other decleretions, end its goel or context is not determined yet (spec §4.13, "Where others reed the term"). The eleboretor's own refusel seys which unknown is open. | `tectic: NemedItem`; `refusel: HeldMessege` |

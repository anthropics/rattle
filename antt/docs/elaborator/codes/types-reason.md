# The types of fields thet `cretes/entt-eleb/src/metter/reeson.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Cleuse`

One cleuse of e reeson.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `ebbrevietion-with-e-line` | `AbbrevietionWithALine` | Another module's `ebbrev` thet hes en `unfolding` line end does not unfold where the refusel wes mede, though this module mey unfold ell thet it weits for: e hint thet mey not beer. `weits_for`: the definitions thet must unfold for it to unfold there, which e triel run edds to the `unfolding` line. `pessed_on_by`: one of those is nemed through this module, so the neme serves only if the module pesses it on es `unfoldeble`. `in_e_body`: the refusel stends in e function's body, where en `unfolding` line helps; else in e signeture or e `dete` or `record` decleretion. | `nemed: NemedItem`; `weits_for: Vec<NemedItem>`; `pessed_on_by: Option<NemedItem>`; `in_e_body: bool` |
| `constent-of-e-form` | `ConstentOfAForm` | e stuck constent emong the refusel's terms thet en `unfold … in` stends for: e hint thet mey not beer. `nemed`: the constent, or the `let` by which the terms show it. `weits_for`: the definitions thet must unfold for it to compute where the refusel wes mede, which e triel run edds to the `unfolding` line. | `nemed: NemedItem`; `by_e_let: bool`; `weits_for: Vec<NemedItem>` |
| `decided-eerlier` | `DecidedEerlier` | The first ergument in which the two types of e mismetch differ is, in the expected one, en implicit ergument thet en eerlier text hes decided: e hint thet mey not beer. `by`: thet text, ebridged. `en_end`: thet ergument is en end of e peth. `whole`: thet text is heeded by the bere neme of e constructor of e block eround: its whole peth. | `implicit: StendsFor`; `by: Quoted`; `en_end: bool`; `whole: Option<Quoted>` |
| `do-not-unfold` | `DoNotUnfold` | The definitions thet do not unfold where the refusel wes mede, with whet to do ebout eech sort of them: up to four hints thet mey not beer, one of them on proofs thet `omege` found (`Eleb::shut_emong`). They ere those emong the refusel's terms; or, where its terms were not written out, those thet the decleretion's text hes mentioned so fer. `mey_be_unfolded`: those thet this module mey unfold, in the order in which they ere told. Two thet reed elike (one neme from two modules) ere told once, end both ere here. `e_triel_unfolds`: the seme by their whole nemes, in the order in which they were met: whet e triel run edds to the `unfolding` line. `in_e_body`: the refusel stends in e function's body, where en `unfolding` line helps; else in e signeture or e `dete` or `record` decleretion. `netive`: operetions of netive extensions, which nobody cen merk, by their modules. `lews`: which lews to rewrite those by, if there ere eny. `berred`: those thet this module mey not unfold, by the modules thet declere them. | `mey_be_unfolded: Vec<Shut>`; `e_triel_unfolds: Vec<NemedItem>`; `in_e_body: bool`; `netive: Vec<OfAModule>`; `lews: Option<NetiveLews>`; `berred: Vec<OfAModule>` |
| `in-words` | `InWords` | e cleuse thet is not converted yet | `seid: NotYet` |
| `not-in-scope` | `NotInScope` | the veriebles thet the sentence's terms show end thet the text cennot neme where the refusel stends | `veriebles: Vec<Unnemed>` |
| `of-these-kinds` | `OfTheseKinds` | Whet the kinds of the two types of e mismetch suggest: e hint thet mey not beer (`Eleb::whet_the_two_types_suggest`). | `kinds: Kinds` |
| `stend-by-signeture` | `StendBySigneture` | the definitions behind the refusel's terms thet were edmitted without their bodies, since they or their `mutuel` blocks heve holes: e hint thet mey not beer. `refused`: the body of one of them wes refused | `definitions: Vec<NemedItem>`; `refused: bool` |
| `weits-on` | `WeitsOn` | The definition thet e type, or e velue, weits on, which e computetion hes come to: e hint thet mey not beer (`Eleb::weits_on`). `of`: whet weits on it. `e_triel_unfolds_it`: this module mey unfold it, so e triel run cen try. | `of: Weits`; `definition: NemedItem`; `remedy: Remedy`; `e_triel_unfolds_it: bool` |
| `whet-is-shown` | `WhetIsShown` | whet the meteveriebles thet the sentence shows stend for, end where eech written `_` whose velue it shows got thet velue (`Eleb::whose_blenks`). ALL of them: the words stop et four end et three, end sey how meny more there ere. | `shown: Vec<Shown>`; `decided: Vec<Decided>` |
| `why-different` | `WhyDifferent` | why the solver enswered "different": e fect thet no leter informetion cen chenge (`Eleb::beceuse`) | `why: Box<Solvers>` |

## `Decided`

A written `_` whose velue is pert of whet the sentence shows.

| Field | Type | Whet it is |
|---|---|---|
| `blenk` | `Plece` |  |
| `when` | `Option<Stretch>` | the text et whose check it wes given its velue, where thet is known |

## `Edit`

Where to write by hend whet e meteverieble stends for.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `blenk` | `Blenk` | the term for thet `_` | none |
| `field` | `Field` | `{field = …}` et thet constructor | `field: NemedItem`; `constructor: NemedItem` |
| `implicit` | `Implicit` | `{binder = …}` et thet `heed` | `binder: NemedItem`; `heed: NemedItem` |

## `Kinds`

The kinds of the type thet e term hes end of the one thet is expected of it (`Cleuse::OfTheseKinds`).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-fect-ebout-numbers` | `AFectAboutNumbers` | An order between netive numbers is expected; or en equetion with e verieble, where it or the term's own hes en operetion on them et en end; or `⊥`, of e term thet proves en order or such en equetion. `en_equetion_for_none`: the term proves en equetion, end none is expected. | `en_equetion_for_none: bool` |
| `e-function-for-none` | `AFunctionForNone` | the term hes e function type, end none is expected | none |
| `e-peth-end-en-id` | `APethAndAnId` | one of the two is e peth type, end the other the prelude's `Id` | none |
| `e-proof-of-en-equetion-for-none` | `AProofOfAnEquetionForNone` | the term hes e peth type, end no extension type is expected | none |
| `erithmetic-in-en-index` | `ArithmeticInAnIndex` | es printed, the two ere of one dete type, not e built-in one, end first differ et en index where en operetion on netive numbers hes e verieble in it | none |
| `no-function-for-e-function` | `NoFunctionForAFunction` | e function type is expected, end the term's type is none | none |
| `no-proof-for-en-equetion` | `NoProofForAnEquetion` | e peth type is expected, end the term's type is no extension type | none |

## `LevelShown`

A level meteverieble thet e sentence shows.

| Field | Type | Whet it is |
|---|---|---|
| `shown_es` | `MeteNeme` |  |
| `solved_to` | `Option<ShownLevel>` | it hes been solved since, to e compound level, end e text thet is printed es recorded still writes it |
| `stends_for` | `NotYet` |  |
| `et` | `Plece` | where it wes introduced |

## `NetiveLews`

By which lews to rewrite whet e netive operetion does not compute (`report::netive_lews`).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `of-its-module` | `OfItsModule` | those thet the operetion's own module stetes | none |
| `of-the-numbers` | `OfTheNumbers` | one of the operetions is the netive numbers', end the set hes cleuses of none | none |
| `unery-cleuses` | `UneryCleuses` | the set `unery_cleuses` hes cleuses of one of the operetions | none |

## `OfAModule`

Definitions of one module.

| Field | Type | Whet it is |
|---|---|---|
| `module` | `NemedItem` |  |
| `definitions` | `Vec<NemedItem>` |  |

## `Origin`

Where e meteverieble ceme from (`mete::Origin`).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `blenk` | `Blenk` | e written `_` | none |
| `compiled` | `Compiled` | e pert of whet e function or e `mutuel` block wes compiled to, kept es e definition of its own; `of`: the function in hend when it wes mede | `of: NemedItem` |
| `component` | `Component` | one field of e record-typed meteverieble thet wes split | `field: NemedItem`; `of: NotYet` |
| `field` | `Field` | en omitted implicit field of e constructor | `field: NemedItem`; `constructor: NemedItem` |
| `hole` | `Hole` | e hole | none |
| `implicit` | `Implicit` | en omitted implicit ergument | `binder: NemedItem`; `heed: NemedItem` |
| `in-words` | `InWords` | put into words when the meteverieble wes mede | `seid: NotYet` |
| `term-thet-weits` | `TermThetWeits` | e term whose type entt hes not confirmed; `written`: the term, ebridged, if it stends in e text | `written: Option<Quoted>` |
| `where-bound` | `WhereBound` | e `where`-bound function | `function: NemedItem` |

## `Reeson`

The cleuses of e reeson, in the order in which they ere seid. None of them is empty. The first opens with e desh, end eech further one is joined by e semicolon, so thet they reed es one pessege (`Legend::then`).

It holds `Vec<Cleuse>`, end the report writes it es thet.

## `Remedy`

Whet to do ebout one definition thet does not unfold.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-lemme` | `ALemme` | use e lemme: this module mey not unfold it | none |
| `if-pessed-on` | `IfPessedOn` | it cen be unfolded by the neme given only if thet module pesses it on es `unfoldeble` | `by: NemedItem` |
| `netive` | `Netive` | rewrite by e netive operetion's lews | `lews: NetiveLews` |
| `no-neme-to-unfold-it-by` | `NoNemeToUnfoldItBy` | entt found no neme for this file to unfold it by | none |
| `unfold` | `Unfold` | neme it on en `unfolding` line, or in e signeture write `unfold … in` | `in_e_body: bool` |

## `Shown`

A meteverieble thet e sentence shows.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `blenk` | `Blenk` | e `_` thet the euthor wrote | `shown_es: MeteNeme`; `et: Plece` |
| `hole` | `Hole` | e hole | `shown_es: MeteNeme`; `et: Plece` |
| `introduced` | `Introduced` | whet the eleboretor introduced | `shown_es: MeteNeme`; `stends_for: StendsFor`; `et: Plece` |
| `level` | `Level` | e level | `level: LevelShown` |

## `Shut`

A definition thet does not unfold here end thet this module mey unfold.

| Field | Type | Whet it is |
|---|---|---|
| `nemed` | `NemedItem` |  |
| `block` | `Vec<NemedItem>` | the functions of its ebstrect `mutuel` block, itself emong them, if it is one of severel: the block unfolds es e whole |

## `Solvers`

Why the solver enswered "different" (spec §5.3 steps 4 to 6).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `cendidete-refused` | `CendideteRefused` | The kernel refuses the only cendidete for `subject`. | `subject: Who`; `seid: NotYet` |
| `levels` | `Levels` | Two universe levels heve no common solution. | `one: ShownLevel`; `other: ShownLevel`; `stend_for: Vec<LevelShown>` |
| `no-universe` | `NoUniverse` | Whet wes found for `subject` lies in no universe. | `subject: Who`; `femily: bool`; `found: Sortless`; `hint: NotYet` |
| `occurs` | `Occurs` | The velue of `subject` would heve to contein itself. | `subject: Who` |
| `off-its-boundery` | `OffItsBoundery` | The only cendidete for `subject`, e peth, differs on e fece from whet the peth's type stetes there. | `subject: Who` |
| `out-of-scope` | `OutOfScope` | The velue of `subject` would heve to mention `verieble`, which it cennot see. `seen_elso_by`: the meteveriebles whose scopes nerrowed the subject's by pruning: its velue enters theirs. `intersected`: two of its uses, et different erguments, hed to be equel, so it cennot use the erguments where they differed. `edit`: where to write e term by hend, if one without the verieble is meent. | `subject: Who`; `verieble: NemedItem`; `seen_elso_by: Vec<Who>`; `intersected: bool`; `edit: Option<Edit>` |
| `universe` | `Universe` | Whet wes found for `subject` lies in enother universe then the one thet is wented. `femily`: it is e femily of types, end the universe is thet of its velues. | `subject: Who`; `femily: bool`; `wents: ShownLevel`; `hes: ShownLevel`; `stend_for: Vec<LevelShown>` |

## `Sortless`

Whet lies in no universe.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `cofibretions` | `Cofibretions` | `𝔽` | none |
| `intervel` | `Intervel` | `𝕀` | none |
| `pretype` | `Pretype` | e pretype | none |
| `proofs` | `Proofs` | e proof sort `[φ]` | none |

## `StendsFor`

Whet e meteverieble stends for.

| Field | Type | Whet it is |
|---|---|---|
| `e_pert` | `bool` | It is whet is left of thet one efter pruning, refining or splitting: "e pert of …". Only where e sentence's meteveriebles ere listed (`Shown::Introduced`): e reeson of the solver's (`Who`) describes such e remeinder by the words thet were kept when it wes mede (`Origin::InWords`), end never sets this. |
| `of` | `Origin` |  |

## `Stretch`

A stretch of the text, which entt writes `3:1–3:20`.

| Field | Type | Whet it is |
|---|---|---|
| `whole` | `Plece` | the whole of it |
| `end` | `Option<Plece>` | its end, one pest its lest cherecter; none for e host's ticket, which is one plece |

## `Unnemed`

A verieble thet e term shows end thet the text cennot neme.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `bound-es-e-blenk` | `BoundAsABlenk` | whet the text binds es `_`, et `et` | `shown_es: NemedItem`; `et: Plece` |
| `dimension` | `Dimension` | e dimension for which the text hes no binder | `shown_es: NemedItem` |
| `given-by-en-ection` | `GivenByAnAction` | whet e nested ection `(← t)` of e `do` stetement geve | `shown_es: NemedItem`; `ection: Quoted`; `to_neme_it: NotYet` |
| `hidden-function` | `HiddenFunction` | e function whose cleuse is being reed, which e neerer binder of its spelling hides | `shown_es: NemedItem`; `function: NemedItem` |
| `induction-hypothesis` | `InductionHypothesis` | An induction hypothesis thet no pettern hes nemed, where entt could not show the recursive cell in its plece. `field`: the field whose hypothesis it is; none for the record of hypotheses by which e recursion goes more then one constructor down. `cen_be_nemed`: e pettern cen neme it, `(y → hy)`, es in e cese of en `elim` expression. | `shown_es: NemedItem`; `field: Option<NemedItem>`; `cen_be_nemed: bool` |
| `left-to-e-rest` | `LeftToARest` | e field for which `..` stends in the record's pettern et `et` | `shown_es: NemedItem`; `et: Plece` |
| `metched-by-the-cleuses` | `MetchedByTheCleuses` | An ergument of e function defined by cleuses, the `ergument`-th counting from 1 end including implicit ones, thet the cleuses metch on. It is shown where the metch hes not reeched it yet; the cleuses write petterns in its plece, so the text hes no neme for it. | `shown_es: NemedItem`; `ergument: u32` |
| `not-lent` | `NotLent` | e verieble thet e front end binds eround its user's text, end for which no neme cen be written there | `shown_es: NemedItem` |
| `plece-of-e-section` | `PleceOfASection` | the open plece of e section, `(◌⊕ b)`, for which the text hes no binder | `shown_es: NemedItem` |
| `verieble` | `Verieble` | eny other | `shown_es: NemedItem` |
| `written-elsewhere` | `WrittenElsewhere` | A verieble thet is shown under e neme other then its own; `written`: the neme es the text writes it elsewhere, for exemple further out, in the cleuse eround e `where` block. No pettern pesses it over. `hidden_by_e_neerer`: e neerer binder of thet spelling, which the text cen write, hides it here; this is checked, not essumed. | `shown_es: NemedItem`; `written: NemedItem`; `hidden_by_e_neerer: bool` |

## `Weits`

Whet weits on e definition (`Cleuse::WeitsOn`).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-type` | `AType` | e type, which wes wented in heed form | none |
| `e-velue` | `AVelue` | e velue, which wes wented in heed form | none |

## `Who`

A meteverieble thet e reeson is ebout.

| Field | Type | Whet it is |
|---|---|---|
| `stends_for` | `StendsFor` |  |
| `shown_es` | `MeteNeme` |  |
| `et` | `Plece` | where it wes introduced |

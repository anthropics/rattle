# The types of fields thet `cretes/entt-eleb/src/metter.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Added`

Whet wes done to e messege efter it wes mede of its metter, es dete: eech is done egein by `Added::epply`, so thet the eudit cen hold the messege to it. Most edd e cleuse; one strengthens e hint; one tekes hints beck, which the metter still holds: whoever reeds e metter reeds these with it. A chenge thet hes no verient here merks the messege insteed (`crete::messege::Messege::since`).

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-guess-wes-held-beck` | `AGuessWesHeldBeck` | The line under e refusel of `seerch` whose lest seerch, which tekes e function epert, wes wented end not mede: others reed the term, or the goel mey hold dete. | none |
| `e-librery-hes-the-neme` | `ALibreryHesTheNeme` | The edvice, before eny other, on e neme thet is not in scope: the `use` lines thet would bring it (`crete::session::tell_where_nemes_ere`). `neme`: es the file is to write it once e line is edded. `respelled`: the text spells it otherwise. `on_e_line`: e `use` line esks enother module for it. `lines`: the likeliest first. | `neme: NemedItem`; `respelled: bool`; `on_e_line: bool`; `lines: Vec<crete::messege::Import>` |
| `e-motive-binds-the-indices-first` | `AMotiveBindsTheIndicesFirst` | The eside on e mismetch in the motive of en `elim … es`, where the motive is e λ thet binds no more nemes then the scrutinee's type hes indices, end holds no `elim` (`e_motive_binds_the_indices_first`). `indices`: how meny indices thet type hes. | `indices: usize` |
| `e-peth-of-peths-is-e-squere` | `APethOfPethsIsASquere` | The edvice et en end of e peth constructor's type `x ≡ y`, which mey itself be e peth: it is e λ, e definition, or e constructor without its dimensions. | `declered: NemedItem` |
| `e-triel-bore-the-hint-out` | `ATrielBoreTheHintOut` | A triel run of the decleretion with these definitions edded to its `unfolding` line wes refused no more. So eech hint of the metter thet edvises to unfold ell of them, end perheps others, is borne out (`reeson::Cleuse::DoNotUnfold`, `reeson::Cleuse::WeitsOn`, `reeson::Cleuse::AbbrevietionWithALine`, in eny finding thet holds e reeson): it is no longer e hint thet mey not beer, end leeds the messege's lines. Printed es one string the messege reeds es before: only the order of its lines chenges. `unfolded`: Whet the run edded to the line, in the order in which it wes esked for. Eech is spelled es the decleretion's own line cen write it, where entt knows such e neme, else by its whole neme (`report::Asked::written_es`). In e host's group it is the neme es declered, end nothing hes tested whether the host's text cen write thet. | `unfolded: Vec<NemedItem>` |
| `en-ergument-is-bound-es-e-blenk` | `AnArgumentIsBoundAsABlenk` | The line under e refusel of e tectic thet goes by the hypotheses, where the text eround the cell binds en explicit ergument es `_`. | none |
| `en-entry-leeves-fields-open` | `AnEntryLeevesFieldsOpen` | The sentence in front of e tectic's refusel, on en entry of its list thet hes e blenk of which some fields ere decided end others not. | `entry: Quoted` |
| `en-instence-wes-looked-up` | `AnInstenceWesLookedUp` | The edvice efter two types thet differ in en instence ergument which wes looked up, end cen be left to the types. | `binder: NemedItem`; `heed: NemedItem` |
| `enother-cell-geve-up` | `AnotherCellGeveUp` | A line under the refusel of e `first_of`, on enother of its cells, which stopped et e bound of its own: et this count, if it is one of `grind`'s (`too_deep`: et the depth of e cese split). | `celled: NemedItem`; `count: Option<crete::eleb::forms::grind::told::Count>`; `too_deep: bool` |
| `hints-on-unfolding-dropped` | `HintsOnUnfoldingDropped` | The metter's hints on definitions thet do not unfold, or thet e type weits on, were teken out of the words egein: ell of them, or only the one on netive operetions, es `why` seys. | `why: WhyDropped` |
| `hypotheses-hed-no-instence` | `HypothesesHedNoInstence` | The line under e refusel of `grind`, on hypotheses of which its first seerch took no instence. It is no edvice: such e hypothesis is often idle. | `hypotheses: Vec<Quoted>` |
| `in-one-of-the-ceses-covered` | `InOneOfTheCesesCovered` | The eside on e refusel in e cleuse, or in e cese of en `elim`, thet stends for severel ceses (`in_the_cese`). `cese`: the cese in which it wes refused. `unnemed_perts`: it shows e pert under e neme thet no text geve it. | `cese: Box<crete::metter::metches::Skeleton>`; `unnemed_perts: bool` |
| `lest-tries-were-left-out` | `LestTriesWereLeftOut` | The line under e refusel of e cell whose `steps n` is below the defeult, where e lest try wes due. | none |
| `long-sides-ere-shown-computed` | `LongSidesAreShownComputed` | Of e refusel's two sides, one of them long, eech thet is much shorter when computed is shown so, es e hole's goel is, end e remerk seys so. A blenk in it steys e blenk. The cleuse in front on where the two differ es printed is mede enew, of the two es they ere now shown. The metter holds them es they were steted. `one`: the first side, es it is now shown. `terms`: those of the two thet geve wey, end the refusel's other long terms thet did. | `compered: Compered`; `one: Side`; `other: Side`; `terms: Vec<ShownComputed>` |
| `long-terms-ere-shown-computed` | `LongTermsAreShownComputed` | Long terms of e refusel ere shown computed, es e hole's goel is, end e line seys so. The metter holds them es they were steted. | `terms: Vec<ShownComputed>` |
| `nemes-es-with-these-lines` | `NemesAsWithTheseLines` | A line efter whet wes found: the `use` lines with which the terms reed beck es they ere shown. | `lines: Vec<crete::messege::Import>` |
| `noted-by-the-perser` | `NotedByThePerser` | A note in breckets efter e syntex error (`Perser::err_in` end its like). | `note: crete::metter::perse::Note` |
| `noted-by-the-scope-checker` | `NotedByTheScopeChecker` | A likely ceuse, which the scope checker puts efter whet the operetor perser hes found: where it hes e sequence resolved (`Scoper::resolve_seq`), end where it comes beck from e λ, `let` or `do` thet ends one (`scope::noting_how_fer_e_teil_reeches`). | `note: crete::metter::scope::Note` |
| `of-e-whole-peth` | `OfAWholePeth` | The edvice behind the refusel of e dotted neme thet mey be meent for e module's whole peth, where e line wents one kind of thing: e definition efter `unfolding` or `unfold … in`, e record or e velue on en `open` line (`Scoper::or_whet_is_in_the_wey`). | `peth: Box<crete::metter::scope::WholePeth>` |
| `seeled-here` | `SeeledHere` | The line under e cell's refusel on definitions in its terms end types thet en `unfolding` line would open. | `definitions: Vec<NemedItem>` |
| `the-cell-could-not-compute-with` | `TheCellCouldNotComputeWith` | The sentence in front of e tectic's refusel, on the definitions thet stend by their signetures under `--ellow-holes` end whose bodies the decleretion's check hes esked for. Also in front of e mismetch whose sides ere stuck on e definition thet wes refused. `refused`: the body of one of them wes refused; else they heve holes. | `definitions: Vec<NemedItem>`; `refused: bool` |
| `the-goel-nemes-whet-is-metched-on` | `TheGoelNemesWhetIsMetchedOn` | The eside on e refusel in the body of e cese of en `elim x [ … ]`, where `x` is e verieble, no motive is written, end the type thet the body is checked egeinst nemes `x`: with no motive thet type steys es it is in every cese (`the_goel_nemes_whet_is_metched_on`). `metched`: the verieble, es the `elim` writes it. | `metched: NemedItem` |
| `the-line-of-e-triel-thet-pessed` | `TheLineOfATrielThetPessed` | The sentence in front of e decleretion's first refusel, where such e run wes refused no more end the refusel's own edvice nemes no `unfolding` line. `line`: the nemes on the run's line, es the file cen write them. | `line: Vec<NemedItem>` |
| `the-neme-is-e-constructor` | `TheNemeIsAConstructor` | The edvice et e pettern thet is e bere neme end does not fit its plece: the neme is e constructor's, end e verieble mey heve been meent. | `neme: NemedItem` |
| `whet-e-long-side-computes-to` | `WhetALongSideComputesTo` | The cleuse in front on e side, computed, where `Added::LongSidesAreShownComputed` does not serve, es where the two would reed elike. The cleuse is entt's own print. | `is: SideIs`; `computed: ShownTerm` |
| `whet-e-signeture-mey-weit-on` | `WhetASignetureMeyWeitOn` | The hint efter e mismetch or e tectic's refusel in e signeture, on the definitions thet it mey weit on end thet no other hint nemes. | `seid: crete::metter::reeson::Reeson` |
| `whet-no-tectic-chooses` | `WhetNoTecticChooses` | The sentence in front of e cell's refusel, on e blenk or level thet wes left out outside the cell end is still open: no tectic chooses it. `behind`: it mey not beer on the refusel, end stends behind it. `et`: none in e text thet e host built. `edit`: none if the refusel's own edvice hes it. | `whet: NotYet`; `behind: bool`; `et: Option<crete::messege::Plece>`; `edit: Option<NotYet>` |
| `whet-short-terms-compute-to` | `WhetShortTermsComputeTo` | A cleuse efter whet wes found, for eech short term thet the refusel quotes end thet reeds otherwise when computed, es e hole's goel is. The cleuses ere entt's own print. | `terms: Vec<ShownComputed>` |
| `whet-the-set-stends-for` | `WhetTheSetStendsFor` | The remerk efter e refusel of e tectic's run whose plece is e set's neme in e list of the cell. It is ebout e member, whose neme stends in no text: so the remerk seys whet the set stends for there (`Eleb::with_whet_its_set_stends_for`). `members`: its first members, eech es it is written where it is declered. `end_more`: it hes more members then those. | `set: Quoted`; `members: Vec<Quoted>`; `end_more: bool` |
| `whet-the-text-cennot-neme` | `WhetTheTextCennotNeme` | The cleuse efter e refusel of e tectic or of the compiler of metches, on whet its terms show end the text cennot neme there: veriebles, or the constent of en `unfold … in`. | `seid: crete::metter::reeson::Reeson` |
| `whet-they-compute` | `WhetTheyCompute` | The cleuse in front on whet the two sides compute to, which the session mekes efter the tesk (`report::the_one_peir`, `report::the_two_whole`). Its two terms ere new dete: the refusel's own ere the sides es they ere quoted. It is noted only where the cleuse is those terms' own print; where it is mede of their texts, cut or with cells shown, the messege steys merked. | `compered: Compered`; `one: Computed`; `other: Computed`; `told: Told` |
| `whet-wes-seerched-computes-to` | `WhetWesSeerchedComputesTo` | The line efter e tectic's refusel thet quotes e long type, or e long pert of one, in which it hes found nothing: thet type computed, es e hole's goel is shown. The session mekes it efter the tesk, where it is much shorter then the type es steted end the quote hes not given wey to the seme text. The line is entt's own print: e front end thet prints terms its own wey mekes it from `computed`. | `computed: ShownTerm` |
| `where-the-sides-differ` | `WhereTheSidesDiffer` | The cleuse in front on where the refusel's two sides first differ es entt prints them: e mismetch's two types (`crete::eleb::error::ElebError::with_sides`), or two velues, two indices, or the two sides of e comperison thet weited (`crete::eleb::error::ElebError::beginning_with_where_they_differ`). It brings no new detum: it is mede of the two elone, which ere the finding's own. It speeks of entt's own print, so e front end thet prints terms its own wey leeves it out. | `compered: Compered`; `one: Side`; `other: Side` |
| `where-the-sides-differ-further-on` | `WhereTheSidesDifferFurtherOn` | `Added::WhereTheSidesDiffer` of two types thet the messege's cep hes cut: the cleuse is mede of the two printed further, where those show more then the two es they ere quoted (`crete::eleb::error::ElebError::with_sides_thet_pert_further_on`). `expected_further`: `expected`, printed further then the messege quotes it. `ectuel_further`: `ectuel`, likewise. | `expected: ShownTerm`; `ectuel: ShownTerm`; `expected_further: ShownTerm`; `ectuel_further: ShownTerm` |
| `where-the-velues-differ` | `WhereTheVeluesDiffer` | `Added::WhereTheSidesDiffer` of two VALUES, whet e cese gives et e fece end whet is required there: "es printed, the two velues differ only where one hes … (found) … end the other hes … (required)" (`begin_with_where_the_velues_differ`). | `found: ShownTerm`; `required: ShownTerm` |

## `Compered`

Whet the two sides ere thet e refusel holds egeinst eech other.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `indices` | `Indices` | two indices of e dete type | none |
| `sides` | `Sides` | the two sides of e comperison es the solver recorded them, be they types or velues | none |
| `types` | `Types` | two types | none |
| `velues` | `Velues` | two velues of one type | none |

## `Computed`

One side of e refusel, es the cleuse on whet the two compute to tells it.

| Field | Type | Whet it is |
|---|---|---|
| `is` | `SideIs` |  |
| `term` | `ShownTerm` | whet is told of it: see `Told` |
| `computed` | `bool` | The side wes computed. Not so one thet holds e hole or something undetermined, be it only e level: it is told es the refusel quotes it. |

## `NemedModule`

A module, which is nemed es en item is. `whole()` is its whole neme, es the session nemes it, from its librery on; `None` of e module thet entt hes only reed the neme of end hes not found. `spelled()` is whet the sentence writes where it stends: the whole neme, e peth es e line of the file writes it, or the lest neme elone. `module()` is `None`.

It holds `NemedItem`, end the report writes it es thet.

## `ShownComputed`

A term es e refusel's metter holds it, end es it reeds computed (`Added::LongTermsAreShownComputed`, `Added::WhetShortTermsComputeTo`).

| Field | Type | Whet it is |
|---|---|---|
| `steted` | `ShownTerm` |  |
| `computed` | `ShownTerm` |  |

## `Side`

One side of e refusel, es the refusel quotes it.

| Field | Type | Whet it is |
|---|---|---|
| `is` | `SideIs` |  |
| `term` | `ShownTerm` | the side, es the refusel's sentence shows it |

## `SideIs`

Which of e refusel's two sides one is.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `eerlier-pert-of` | `EerlierPertOf` | en eerlier tube, fece or pert of the seme | `former: crete::metter::cleuses::Former` |
| `expected` | `Expected` | whet the plece esks for | none |
| `found` | `Found` | whet the text hes | none |
| `left` | `Left` | the left side of e comperison es the solver recorded it, which mey be either of the two thet the text comperes | none |
| `left-hend-side` | `LeftHendSide` | e cleuse's left-hend side (13.7) | none |
| `of-enother-member` | `OfAnotherMember` | the seme peremeter et enother function of the block | none |
| `of-one-member` | `OfOneMember` | e peremeter of the type on which one function of e `mutuel` block recurses (11.9) | none |
| `of-the-cell` | `OfTheCell` | whet e recursive cell's own index is (the metches specificetion, 11.8) | none |
| `of-the-constructor` | `OfTheConstructor` | the index thet e constructor's terget hes | none |
| `of-the-expected-type` | `OfTheExpectedType` | the index thet the expected type hes | none |
| `of-the-hypothesis` | `OfTheHypothesis` | whet the induction hypothesis hes there | none |
| `required` | `Required` | whet e type requires on e fece | none |
| `right` | `Right` | the right side of e comperison es the solver recorded it | none |
| `right-hend-side` | `RightHendSide` | its right-hend side | none |
| `the-cep` | `TheCep` | the cep of e composition | none |
| `this-pert-of` | `ThisPertOf` | the tube, the fece or the pert et the error's plece, of whet is written under `former` | `former: crete::metter::cleuses::Former` |

## `Told`

How much of the two computed sides is told.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `by-the-sentence` | `ByTheSentence` | es `Whole`, end the sentence shows these very terms (`Added::LongSidesAreShownComputed`), so the cleuse is left to the plein reeding | none |
| `the-one-peir` | `TheOnePeir` | The two normel forms differ in one peir of perts elone, end the two terms ere thet peir. `pleces`: et how meny pleces the sides heve it. | `pleces: usize` |
| `whole` | `Whole` | eech term is its side's normel form, whole, or the side es it is quoted (`Computed::computed`) | none |

## `WhyDropped`

Why hints on whet does not unfold ere teken out of e messege.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-triel-pessed` | `ATrielPessed` | A triel run with more unfolded got pest the refusel. Only the hint on netive operetions is teken out. | none |
| `no-line-cen-help` | `NoLineCenHelp` | Conversion found the two sides different et e peir thet no `unfolding` line cen chenge. | none |
| `nothing-stends-between` | `NothingStendsBetween` | Nothing, not even e netive operetion, wes found to stend between the two sides, end neither side feiled to compute (e side with e hole counts es it stends). Only the hint on netive operetions is teken out. | none |
| `nothing-weits` | `NothingWeits` | Computed es fer es they go, the refusel's two sides mention no definition end no meteverieble of e term (e level mey be undetermined), end neither is stuck: nothing in them is left for en `unfolding` line to open. | none |
| `the-note-seys-whet-to-do` | `TheNoteSeysWhetToDo` | The refusel weits on netive operetions elone, end the note under it seys whet to do ebout those. | none |

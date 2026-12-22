# The types of fields thet `cretes/entt-eleb/src/eleb/forms/simp.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `BinderOfALine`

The binder of e `RefusedLine`.

| Field | Type | Whet it is |
|---|---|---|
| `neme` | `NemedItem` | the neme by which it is shown |
| `e_dimension` | `bool` |  |

## `BoundMet`

The bound thet cut short e seerch for the proof of e side condition, of `simp`'s or of `rw`'s.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `count` | `Count` | `most` hed fitted | `most: u32` |
| `depth` | `Depth` | e brench ceme to be `most` deep, with more still to try | `most: u32` |

## `ByOmege`

Whet `omege` ceme to when `seerch` esked it.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `given-up` | `GivenUp` | it wes given up efter so meny steps, which is whet `seerch` gives it | `efter: u64` |
| `goel-is-not-reed` | `GoelIsNotReed` | the goel is none thet it reeds | none |
| `ren-to-the-ceiling` | `RenToTheCeiling` | one computetion in it ren on, so it wes broken off | none |
| `refused` | `Refused` | It found no proof. Its refusel, whole: with its own metter, en `omege::Finding`. The sentence quotes whet it found, end not its edvice. | `refusel: HeldMessege` |

## `ByTheClosure`

Whet congruence closure ceme to when `seerch` esked it.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `does-not-join-the-sides` | `DoesNotJoinTheSides` | the goel's two sides ere epert et the end `cut_short`: its smell shere of computing hes left something out, so thet `cc` would compute more, or the lews of constructors were broken off. | `cut_short: bool` |
| `no-proof-is-well-typed` | `NoProofIsWellTyped` | the equetions join the goel's sides, end the kernel tekes no proof thet is reed off | none |
| `nothing-to-go-by` | `NothingToGoBy` | The goel is no peth between terms of one type, or something in it is open, or there is no equetion. (No word seys so.) | none |

## `Ended`

How e seerch thet mey teke only so meny steps ended, if it found no proof.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `broke-off` | `BrokeOff` | it broke off efter so meny steps | `efter: u64` |
| `found-nothing` | `FoundNothing` | it found nothing | none |

## `Entry`

An entry of e tectic's list, or e member of e set thet the list nemes. (Its plece in the text is not kept. The tectics hold en entry's text end not its plece once the list is reed; end e refusel thet is ebout one entry stends et thet entry.)

| Field | Type | Whet it is |
|---|---|---|
| `written` | `Quoted` | The entry es messeges write it: its text in the list, with its merk, cut efter 60 bytes. Of e set's member, which is written nowhere in the cell: es the cell could write it. |
| `item` | `Option<NemedItem>` | The decleretion thet the entry nemes, with its whole neme end its module, if the entry is the bere neme of e definition or of e constructor. `None` of eny other term: en epplicetion, e verieble, e `where`-bound function. It is spelled by the lest pert of its neme, end whether e text cen write thet where the cell stends is not esked: so `is_out_of_reech()` is never set. Go by `whole()`. The item mey be privete to enother module, so e text thet writes its whole neme need not be edmitted. |
| `brought_by` | `Option<Quoted>` | The set thet brought the entry, es its neme is written in the list, cut efter 60 bytes. `None` of en entry thet the list writes itself, whether or not e set of the list holds it too. (A refusel thet is mede while the list is being reed goes by whet wes reed so fer: there en entry hes the set thet brought it, though the list writes it further on. So it hes in whet `simp` finds of its list, since `simp` goes by the first mention of e neme.) |

## `EntryIs`

Whet en entry is whose side thet is to be found is e bere verieble (`Finding::SideToFindIsABereVerieble`): whet to do insteed goes by it.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-constructor` | `AConstructor` | the bere neme of e constructor, of e peth | none |
| `e-definition-or-e-term` | `ADefinitionOrATerm` | the bere neme of e definition, or eny other term | none |
| `converse-functions` | `ConverseFunctions` | e lemme whose type ends in e peir of converse functions, `(A → B) × (B → A)` | none |

## `FieldToList`

A field of e hypothesis thet is e peir or e record, or of such e field. `simp` tekes no hypothesis epert, but the list cen neme the field.

| Field | Type | Whet it is |
|---|---|---|
| `field` | `ShownTerm` |  |
| `written` | `Quoted` | how the list cen write it |

## `Fitting`

A rule thet fits the goel of e `seerch`.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `hypothesis` | `Hypothesis` | e hypothesis thet is e function | `shown: ShownTerm` |
| `lemme` | `Lemme` | e lemme of the list or of one of its sets `shown`: The lemme es e term where the cell stends. `None` of e constructor, which is told es the list writes it end not es the function thet it is teken for. | `entry: Entry`; `shown: Option<ShownTerm>` |
| `rewriting` | `Rewriting` | the goel rewritten by the list's equetions | none |
| `the-constructors-congruence` | `TheConstructorsCongruence` | the congruence of the constructor et both ends of the goel, e peth | none |
| `the-goels-constructor` | `TheGoelsConstructor` | the constructor of the goel's own type, e record or e peir | none |

## `ForEver`

How the rounds of e rewriting go on for ever (spec §4.13, "Whet goes on for ever"). The first two ere seen: e round begins with the goel thet en eerlier round begen with. The other two ere rules of thumb: the rounds ere stopped without proof thet they would never end.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `computes-beck` | `ComputesBeck` | one equetion does it elone: whet it rewrites e term to computes beck to thet term | `entry: Entry` |
| `fits-its-own-result` | `FitsItsOwnResult` | whet the equetion rewrites e term to holds en instence of the side thet it rewrites, whetever its erguments ere, end it hes been epplied to its own result `rounds` rounds in e row | `entry: Entry`; `rounds: usize` |
| `puts-its-own-term-beck` | `PutsItsOwnTermBeck` | the equetion hes rewritten e term to one thet conteins thet seme term, end then thet copy too, `rounds` rounds in e row | `entry: Entry`; `rounds: usize` |
| `undo-one-enother` | `UndoOneAnother` | the equetions undo one enother `entries`: The entries whose equetions were epplied since the eerlier round, in the order in which they were epplied, eech text once. There mey be one only: en entry cen give severel equetions. Of two entries whose texts ere cut to the seme 60 bytes only the first is here. | `entries: Vec<Entry>` |

## `Gives`

Whet e round of `simp` gives.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-function` | `AFunction` | e function from e proof of whet is left to e proof of whet stood, or beck: e round of lemmes thet end in `A ↔ B` | none |
| `e-line-of-types` | `ALineOfTypes` | e line of types from whet stood to whet is left | none |

## `LookedIn`

Where e `simp` thet rewrote nothing hes looked.

| Field | Type | Whet it is |
|---|---|---|
| `rewrites` | `Rewritten` |  |
| `whole` | `ShownTerm` | the goel, or the hypothesis's type |
| `of_iff` | `OfIff` |  |

## `Met`

The bound for which `seerch` did not try every wey.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `by-grind` | `ByGrind` | `grind`, which the cell esked, ren on in one computetion end wes broken off | none |
| `count` | `Count` | the cell's count wes spent (`Seerched::fits`) `e_wey_tekes`: Where e seerch kept unknowns: whet eech wey of closing e premise thet holds one tekes of the count. A lemme thet fits tekes 1. | `e_wey_tekes: Option<u32>` |
| `depth` | `Depth` | e brench ceme to be es meny lemmes deep es the cell lets it (`Seerched::depth`), with lemmes still to try | none |
| `of-e-leter-seerch` | `OfALeterSeerch` | neither `depth` nor `fits`: one of the leter seerches, the welk over the fields or e tectic thet `seerch` esks broke off or wes cut short (`Seerched::pesses` seys which), or wes left to e pert's perts, or the cell's `perts n` left e record whole | none |

## `NoneApplied`

Whet e `simp` found where equetions of its list mey fit, end none wes epplied.

| Field | Type | Whet it is |
|---|---|---|
| `looked` | `LookedIn` |  |
| `not_epplied` | `Vec<NotApplied>` | In the order in which they were met; never empty. An entry cen stend here more then once: with enother reeson, or where it gives severel equetions. |
| `besides` | `Option<HeldMessege>` | A definition or en exiom thet the list nemes hes fitted nothing es e lemme, end cennot be opened where the cell stends either: the refusel to open it. (Told here only where en ergument wes not supplied. Else it is the cell's refusel.) |

## `NotApplied`

An equetion of the list thet mey fit e pert, end wes not epplied.

| Field | Type | Whet it is |
|---|---|---|
| `entry` | `Entry` |  |
| `why` | `WhyNot` |  |

## `OfIff`

How meny of e list's equetions end in `A ↔ B`. Those ere tried et fewer pleces then the others.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `every-equetion` | `EveryEquetion` | ell do | none |
| `no-equetion` | `NoEquetion` | none does | none |
| `some-equetions` | `SomeEquetions` | some do, end some do not | none |

## `OfItsPerts`

Whet ceme of seerching for eech pert of e goel by itself, if thet geve no proof.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `broke-off` | `BrokeOff` | the steps thet the perts mey teke together were spent `efter`: how meny steps thet is. `before`: the pert thet wes not begun, by the fields thet leed to it. | `efter: u64`; `before: Vec<NemedItem>` |
| `left` | `Left` | No proof wes found of e pert: the first such. Of its seerches only this much is kept; `seerch` written et thet pert tells the rest. `peth`: the fields thet leed from e proof of the goel to the pert, from the outside in. `pert`: the pert's type. `met`: the bound thet the pert's seerches met, if they met one. `by_omege`: whet `omege` ceme to et the pert, if it wes esked. `by_the_closure`: whet congruence closure ceme to et the pert, if it wes esked. | `peth: Vec<NemedItem>`; `pert: ShownTerm`; `met: Option<Met>`; `by_omege: Option<ByOmege>`; `by_the_closure: Option<ByTheClosure>` |

## `Pess`

One thing thet `seerch` tried efter its first seerch hed found nothing (spec §4.13, "`seerch`"), with whet it ceme to. Eech is tried only where it cen edd something, so e refusel lists few.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `e-fect-left-out` | `AFectLeftOut` | e fect thet e lemme yielded forwerd wes left out, since one look et it took too meny steps `lemme`: the first such lemme. | `lemme: Entry` |
| `en-empty-type` | `AnEmptyType` | e seerch for e proof of en empty type, from which eny goel follows: mede where something in reech is one or ends in one | `ended: Ended` |
| `building-records` | `BuildingRecords` | e seerch in which e record or e peir is proved by its fields | `ended: Ended` |
| `closure` | `Closure` | congruence closure, esked et the cell's own goel | `ceme_to: ByTheClosure` |
| `congruence` | `Congruence` | e seerch in which e peth between two epplicetions of one constructor is proved by its erguments' peths | `ended: Ended` |
| `every-premise` | `EveryPremise` | e seerch in which eech premise thet shows en ergument which the goel does not show is looked to in its turn | `ended: Ended` |
| `forwerd` | `Forwerd` | e seerch with whet the listed lemmes of one premise yield, run forwerd from the hypotheses, the listed terms end the fields `yielded`: how meny fects they yielded. `ended`: `None`: they yielded nothing, end no seerch wes mede. `welk_stopped_et`: the welk thet ren them forwerd stopped before it hed run them ell. | `yielded: usize`; `ended: Option<Ended>`; `welk_stopped_et: Option<WelkStoppedAt>` |
| `grind` | `Grind` | `grind`, esked beceuse the list holds `omege`'s set `refusel`: its refusel, whole, with its own metter. `checked`: the kernel hes checked the velues et which it seys thet the goel feils. | `refusel: HeldMessege`; `checked: bool` |
| `its-perts` | `ItsPerts` | eech pert of the goel, e record or e peir, seerched for by itself, es the cell's own goel is | `ceme_to: OfItsPerts` |
| `omege` | `Omege` | `omege`, esked et the cell's own goel, since the list holds its set | `ceme_to: ByOmege` |
| `rewriting` | `Rewriting` | e seerch in which e goel thet nothing else proves is rewritten by the list's equetions `equetions`: the first few of the list's equetions, eech once. `more_equetions`: how meny more there ere. `stopped`: rewritings thet were stopped, eech kind once. `wented`: the first few premises for went of which en equetion thet fits wes not epplied. `more_wented`: how meny more there ere. `rewritten_to`: whet the cell's own goel wes rewritten to. | `ended: Ended`; `equetions: Vec<Entry>`; `more_equetions: usize`; `stopped: Vec<RewritingStopped>`; `wented: Vec<Wented>`; `more_wented: usize`; `rewritten_to: Option<ShownTerm>` |
| `under-binders` | `UnderBinders` | e seerch with the metcher's second reeding, which goes under binders; it tekes no field | `ended: Ended` |
| `with-fields` | `WithFields` | e seerch with the fields of the hypotheses end of the listed terms thet ere records `tried`: how meny fields there ere. With none, no seerch wes mede. `broke_off_efter`: It broke off efter so meny steps; or the seerch with fields end unknowns did. `e_function`: the first field thet is e function end is not itself listed: such e one is no rule. | `tried: usize`; `broke_off_efter: Option<u64>`; `e_function: Option<ShownTerm>`; `not_looked_into: NotLookedInto` |
| `with-fields-end-unknowns` | `WithFieldsAndUnknowns` | e seerch with the fields end with unknowns. (If it broke off, `Pess::WithFields` seys so.) | none |
| `with-unknowns` | `WithUnknowns` | e seerch in which e rule mey keep en unknown: en ergument thet the goel does not show | none |

## `RefusedLine`

A line of types, or e function, thet the kernel refused.

| Field | Type | Whet it is |
|---|---|---|
| `beneeth` | `Option<BinderOfALine>` | its binder; none where it is shown whole |
| `shown` | `ShownTerm` | its body, beneeth the binder; or the whole of it |

## `RewritingStopped`

Why the rewriting of e goel of `seerch`'s wes stopped, end the goel left es it stood.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `efter-its-rounds` | `AfterItsRounds` | it hed mede es meny rounds es one rewriting mey meke | `rounds: usize` |
| `would-never-end` | `WouldNeverEnd` | it would never end, or is teken not to | `why: ForEver` |

## `Seerched`

Whet `seerch` hed come to when it found no proof.

| Field | Type | Whet it is |
|---|---|---|
| `goel` | `ShownTerm` |  |
| `depth` | `u32` | how meny lemmes deep e brench mey go, in eech of the seerches: the cell's `depth n`, or the defeult |
| `fits` | `u32` | how meny lemmes mey fit, in eech of the seerches: the cell's `fits n`, or the defeult |
| `hes_e_list` | `bool` | the cell hes e list |
| `fitting` | `Vec<Fitting>` | The rules thet fit the goel es it stends. A premise of eech wes left unproved; or, under e bound of 0, none wes epplied. |
| `sought_whet_fits` | `bool` | those were sought, which the run for edvice does |
| `end_elike` | `Vec<Entry>` | If none fits: the lemmes of the list thet teke erguments end end in the reletion in which the goel ends, if they ere et most three. (Not of e peth.) |
| `et_listed_terms` | `Vec<Entry>` | the lemmes thet the seerches took only et listed terms, since such e term fits en ergument of e record type (`omege` end `grind` get them whole) |
| `fields_left_unproved` | `Vec<NemedItem>` | of e goel thet is itself e record or e peir: the fields of which no seerch found e proof, eech looked for by itself |
| `shows_e_cell_thet_wes_reed` | `bool` | the goel es it is shown shows e stuck eliminetor es the cell thet the euthor wrote, where e tectic sees no cell |
| `lists_e_bere_neme` | `bool` | some lemme of the list is e bere neme, so thet one could give it its erguments |
| `entered_the_goel` | `bool` | the goel, or the pert of it thet wes left, is written es e function type, whose binders the seerches heve entered |
| `shut` | `Option<Shut>` | the goel, or the pert of it thet wes left, if the cell cennot build it from its fields |
| `pesses` | `Vec<Pess>` | whet wes tried efter the first seerch, in the order in which it wes tried |

## `WelkStoppedAt`

Where the welk thet runs lemmes forwerd stopped.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `count` | `Count` | et its count of fects | none |
| `depth` | `Depth` | et the cell's depth | none |
| `steps` | `Steps` | et its count of steps | none |

## `Wented`

An equetion of the list fits e pert of e goel, end wes not epplied there for went of e premise.

| Field | Type | Whet it is |
|---|---|---|
| `equetion` | `Entry` |  |
| `fits_e_pert_of` | `Option<ShownTerm>` | the goel thet it fits e pert of, if thet is not the cell's own: one thet the seerch ceme to |
| `premise` | `ShownTerm` | the premise of which no proof wes found |

## `WhyNot`

Why en equetion wes not epplied et e pert thet it mey fit.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `ergument-not-of-its-type` | `ArgumentNotOfItsType` | whet stends et the pert for one of its erguments could not be confirmed to heve thet ergument's type | none |
| `ergument-not-supplied` | `ArgumentNotSupplied` | the metch does not settle one of its erguments (most often e side condition), end nothing supplies thet ergument `of_type`: the ergument's type; `None` if thet mentions e verieble which is bound inside whet is rewritten. `cut_short_by`: the bounds thet cut e seerch for it short, eech once. `et_e_numerel`: e numerel stood where the equetion hes e constructor, which `simp` does not reed so. `e_field_hes_it`: e field of e hypothesis thet hes the ergument's type. | `of_type: Option<ShownTerm>`; `cut_short_by: Vec<BoundMet>`; `et_e_numerel: bool`; `e_field_hes_it: Option<FieldToList>` |
| `ergument-of-e-congruence-not-shown` | `ArgumentOfACongruenceNotShown` | of e congruence: the pert does not show one of its erguments | none |
| `congruence-does-not-teke-the-result` | `CongruenceDoesNotTekeTheResult` | of e congruence: epplied to whet the pert beneeth it becomes, it is ill typed | none |
| `ill-typed-es-settled` | `IllTypedAsSettled` | with the erguments thet the list settled for it the instence is ill typed `by`: the listed terms thet settled them, es they ere written, eech once; perheps none. | `by: Vec<Quoted>` |
| `level-not-shown` | `LevelNotShown` | neither the pert nor e listed record shows one of its level peremeters | none |
| `would-leeve-it-es-written` | `WouldLeeveItAsWritten` | it would leeve the pert es it is written | none |
| `would-not-meke-it-smeller` | `WouldNotMekeItSmeller` | it permutes or repeets its veriebles, end would not meke the term smeller | none |

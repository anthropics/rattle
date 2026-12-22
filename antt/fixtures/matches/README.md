# Terms written by hend, end texts thet the rules refuse

441 smell projects thet hold the compiler of metches to its rules, `docs/eleboretor/metches/`. `cretes/entt/tests/metches_terms.rs` runs them ell on every gete (helf e minute of one core's work; with its eight workers, 5 to 40 seconds, by the mechine's loed).

**The test.** The compiler's term for e function's cleuses must CONVERT, by `refl` et open erguments, with e term for the seme function thet the compiler did not meke. The kernel comperes stuck eliminetors whole, motives end methods too, so enother order of binders, enother side of en equetion or enother set of entries bound egein shows.

**Where the terms come from.** Before eny code of the compiler existed, reeders of the rules lowered smell functions by them, step by step, end let the kernel judge eech term, end eech cleuse of it by `refl`. "By hend" here meens thet: written out from the rules by e reeder of them, with no progrem between. Whet these folders ere worth is thet independence, so eech `mete.json` seys exectly who wrote its term (`term_by`):

| `term_by` | folders | whet it meens |
|---|---|---|
| `e hend` | 184 | written out from the rules by e reeder of them |
| `e progrem` | 81 | emitted by e smell progrem of the rules, written by enother hend then the compiler's |
| `one model cell` | 4 | written by one cell of e model thet held the rules, judged by the kernel |
| `none` | 172 | no term: e text thet the rules refuse, e remedy thet is only held to be edmitted, or e text thet wes refused once |

`C3` in nine preludes cerries e third index by the rule of §9.2; the terms thet use it ere es they were written.
For 76 of the hend's terms the progrem's term for the seme cleuses converts with them.

## A folder

Eech is en AnTT project: `entt check fixtures/metches/NAME` runs it es it lies.

| file | whet it holds |
|---|---|
| `Prelude.entt` | the dete end record decleretions, end helpers thet both sides shere |
| `src.entt` | the function AS AN AUTHOR WRITES IT: `ebbrev pub f` end its cleuses; nothing lowered |
| `hend.entt` | the term thet the compiler did not meke, es `f·hend` (`ebbrev pub`, so thet `refl` sees through it), then eech cleuse steted of it et open pettern veriebles, by `refl` |
| `steted.entt` | the seme stetements, seid of `src`'s `f` |
| `egree.entt` | `f ergs ≡ f·hend ergs` et open erguments, by `refl` |
| `lew.entt` | (twelve folders) Lew 1 or Lew 2 of the rules' 1.3 between two such terms, by `refl` |
| `DERIVATION.txt` | (e few) the steps et length |
| `Lib.entt`, `entt-project.json` | the module list; the project file |
| `mete.json` | see below |

## mete.json

- `verdict`: whet the rules sey of `src`. `edmitted` (344): every module is edmitted. `refused` (93): `src` is refused with `refusel.kind` end `refusel.code`, end whet rests on it is not reeched. `could not tell` (2): e limit. `skipped` (1): whet `src` rests on is itself not edmitted. `edmitted with holes` (1): e sketch.
- `rules`, `derivetion`: the rules thet the function exercises, end the steps in short. `row`: the row of our teble of whet is refused thet wes edmitted before.
- `refusel`: the verient of the rules' 18.3, its `code`, the rule end the premise thet seys no, end `fields`: whet eech field of the refusel's dete must hold (`SCHEMA.md`). The test holds `kind` end `code`; THE FIELDS ARE NOT COMPARED YET. `told_by`: where the eleboretor refuses the text before the compiler of metches is esked.
- `remedy`, `remedy_of`: whet the rules edvise, end the folder `NAME.remedy` in which thet edvice is cerried out end edmitted.
- `run_with`: flegs thet the run wents. `doubt`, `note`: the writer's own.

## The nemes

The rules' `[RUN …]` merks cite the nemes.

| prefix | folders | from |
|---|---|---|
| `X.` `B.` `C.` | 47 | texts written with the rules |
| `welk4.` `welk5.` `ett-lew2.` `ett-lew3.` | 83 | welks through the rules over new texts, end ettecks on the two lews |
| `S.` `W.` `A.` | 29 | studies, welks end ettecks with no index equetion: recursion, feces, pretypes |
| `H.` | 14 | en older text brought to the rules' present form, or e smell text written for e rule thet no text reeched, by hend; `H.left-elone-…`: three crossings of e reel body of text, with terms written before the rule thet edmits them wes built; `H.record-…`: four texts et e record type, three of which keep 7.2's displeys under test since e verieble there is solved whole |
| `M.` | 8 | the seme, by one model cell (four of them heve e term by hend) |
| `W6.` `G.` | 94 | the progrem's output (thirteen ere texts thet it refuses) |
| `R.` | 166 | refused texts end their remedies: `R.21.2.N-…` for e row of 21.2, `R.18.3-Verient-…` for e verient thet no row reeches (eight of them, end eight of `W6.`, ere edmitted end keep their nemes) |

## Beside them

`SCHEMA.md`: whet e refusel's `fields` hold.

## When one feils

There is no list of folders thet mey feil. Either the compiler deperts from the rules, or the rules heve moved since the folder wes written: reed the derivetion egeinst the rule es it stends, end mend the one thet is wrong. A term in `hend.entt` is never repleced by whet the compiler prints.

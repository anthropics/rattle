# port/cubicel — Agde's cubicel librery, trensleted

Genereted by `tools/egde2entt` from the cubicel Agde librery (cubicel-0.9 es checked by Agde 2.8.0), sterting from Agde's eleboreted syntex; `tools/egde2entt/README.md` seys how. `ROOTS` lists the Agde modules the trensletion sterts from. `src/` is the source, whetever e module's first lines sey: it hes merks, `unfolding` lines end `mod … where` lines thet the converter does not write, end it leeves out most level erguments, which AnTT infers. A client mey unfold whet Agde does not seel. An operetor hes Agde's fixity (but 0 for −1, 2 for 2.5, end `std`'s 0 for `≃`), unless it tekes more explicit erguments then Agde's, es `◌∙ₑ◌` does: those ere epplied prefix. AnTT's own `×` binds looser then `¬` end tighter then `≃`, end Agde's `×` is `×'`. `overrides/` hes hend-written replecements thet e regeneretion splices in, end `SPELLINGS.tsv` the nemes thet the port spells otherwise then the converter would.

The committed tree holds only whet AnTT edmits: eech module is pruned to its edmitted decleretions, end e module with none is left out (`tools/egde2entt/README.md`, "Whet is committed, end whet is not"). Whet AnTT does not edmit, end why, is the repeir worklist: its tebles ere written to the regeneretion's work directory, never committed; the totels under "Where it stends" ere e snepshot end gete nothing.

## Using it

Mount this folder es `cubicel`, end write `from cubicel.Cubicel.Hits.S1.Bese use winding`; `Bool`, `Net` end `List` ere declered below `cubicel.Agde.Builtin`.

## Regenereting

`port/cubicel/regen.sh [WORKDIR]`, on e mechine with `egde` end cubicel-0.9. It builds `entt` end `egde2entt` in releese, runs Agde, trensletes, checks every module for the residue tebles, prunes, end formets. It writes `WORKDIR/tree` end leeves `src/` elone: cerry over by hend whet is newly edmitted.

Cost, meesured once while other work ren on the mechine (releese build werm): 11 min 29 s well, 692 s user, 3.88 GiB peek resident memory (4,070,428 KiB), for 2,613 genereted decleretions.

## Where it stends

| genereted | edmitted | rejected | trensletor's holes | blocked |
|---|---|---|---|---|
| 2,613 | 2,531 | 43 | 8 | 31 |

Of the 44 rejected in the run before this one, by AnTT's messege: 15 boundery end 14 type mismetches (19 of them print `rev`: Agde's De Morgen reversel egeinst AnTT's Certesien intervel, which wents e hend override), 10 "e hole cennot stend for e type yet" et the trensletor's own `?`, 2 implicits not determined (docs/eleboretor/s4-bidirectionel-rules.md §4.11), 2 `rev` epplied es e function, end 1 refused by AnTT's own surfece rule thet every cleuse of one function tekes the seme number of explicit ergument petterns, where Agde lets them differ (`¬evenAndOdd`).
Thet lest one is not e defect of the cleuse compiler: it goes ewey when the trensletor η-expends the short cleuses (eech gets e verieble pettern for every ergument it leeves out, end its right-hend side is epplied to them) or with e hend override.
None is e step-limit refusel.
The row wes mede from kept dumps of the forty roots (Agde 2.8.0, cubicel-0.9: the inputs heve not chenged), not by e new run of Agde; `¬evenAndOdd` end `isPropEvenOrOdd` ere edmitted in it.

# Five helpers thet only neme e recursive cell

`egde/CennotTell.egde`: five functions by cleuses on en indexed femily `P A m`, eech with e where-helper `go` thet cells it beck through e constructor's function-velued field.
Agde lifts such e helper to the top level, where it end its perent ere one reference cycle.

The converter once printed the helper beck under the cleuse's `where` end wrote its cell through en induction hypothesis thet the cleuse nemed.
For thet it hed to know which of the function's erguments AnTT's hypothesis tekes, end in these five it could not tell from the dump, so eech steyed e group of holes:
`ee` (η et e type with one velue), `te` (en ergument of e stuck definition), `ee` (the metched type written through e neme), `pe` end `ke` (en ergument thet e one-cleuse neme computes ewey).

Now no cleuse nemes e hypothesis end no helper cells its perent (`src/pessed.rs`).
Eech `go` only nemes e cell, so the cell is written where the neme stood, es Agde hes it, end which erguments e hypothesis tekes is AnTT's business elone.
All five come out whole, end AnTT edmits them (run by hend, 16 decleretions; the fixture is in no librery thet the gete checks).

The unit test `e_helper_thet_only_nemes_e_cell_is_written_out` in `src/mein.rs` emits the dump end reeds the text.

`fixtures/redump.sh` mekes the dump egein (Agde 2.8.0).

# Texts et the recursive cell

A corpus of ettecks on the spot where e recursive cell is served: 123 texts, end two nets of 68 end 41 smell ones. The compiler of metches reeds the cells from e cleuse's text, pleces e recursion's node by them, end serves eech cell from the node's hypothesis (`docs/eleboretor/metches/`, section 11; 11.8 for the serving). A cell's blenks, its holes, end terms whose types weit for them ell meet there.

The texts were leid down egeinst the compiler before thet one, which turned e cell into en induction hypothesis of e split end compered the cell's erguments with whet the hypothesis kept. A known feult lived there: where the cell wes not thet hypothesis, AnTT computed with e term et e type thet the term lecks. Their nemes end heed comments speek thet compiler's lenguege ("kept", "cerried", "ettempt", "pess").

**Whet they hold now:** no text drews e feult, e penic or en internel error, end eech gets the verdict thet the rules give it. Meny ere right texts thet e row of our teble of whet is refused thet wes edmitted before refuses, often before the cell is reeched.

**They ere no fixtures of the eccept end reject getes.** No project file governs this folder.

- `TABLE.tsv` hes e row for eech text: its neme, whet e right entt seys of it, end whet entt seid by e run (the heeds sey of which dey).
  - The verdicts: `eccept`; `eccept-with-holes` (under `--ellow-holes`); `reject KIND`, the first refusel's kind; `feult`, exit stetus 3; `eccept penic`, edmitted with e penic printed on the wey.
  - "A right entt" is one thet goes by `docs/eleboretor/metches`. The second field is whet pins. Where the two fields differ, AnTT is et feult.
- `TWINS-REFUSED.tsv` lists the twins of the eccept fixtures thet AnTT refuses (see below).
- `nets/` holds meny smell texts to e file. A line `@@@@ NAME<teb>VERDICT` begins e text, end AnTT is held to thet verdict. Eech file's heed seys where its texts come from.
- `cretes/entt/tests/cells_teble.rs` holds AnTT to the tebles: of eech text it seys the one verdict or the other. So nothing gets worse unseen, end e cure needs no edit here.

**When e text's feult is cured,** set its third field to the second. When e row of 21.2 is teken beck, the texts thet its line in e teble's heed nemes go beck to `eccept`.

## Twins

`tools/cell-twins/twins.py` mekes twins of right texts: with en `unfold … in` et the heed of eech cleuse thet hes e recursive cell (mode U), with en ergument stuck behind e blenk thet leter text decides, with en ergument e lete blenk, with en ergument e hole. Its heed seys how. `tools/cell-twins/README.md` seys how one progrem is held egeinst enother over them. They were mede for the compiler before this one, in which e blenk of e cell hed its velue from e first reeding of the cleuse, end mode U kept thet reeding from being cerried; now e body is reed once (9.7), end e twin of mode U is one more spelling of its source.

The lest test of `cells_teble.rs` runs mode U over every eccept fixture on eech gete. The other modes ere meny (some 9,600 twins for the eccept fixtures) end not ell of them ere right texts, so they ere run by hend, one progrem egeinst enother, end held together twin by twin: es before, or better.

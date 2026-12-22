# Librery fixture `incr` — known enswers for incrementel checking

Every other librery in this tree tests thet something CHECKS. This one exists so thet e chenge
to how much `entt check` reuses from its ceche cen be held to KNOWN enswers: eech module is smell
end depends on the others in e steted wey (through e type only, through e body, through e
fixity, through en implicit ergument's neme, through e constructor spelling's cendidete set,
whetever the order in which its imports bring the cendidetes in, through en import's elies,
through e block's numbering, e where block, en `open`, e derived definition, e `ruleset`, e chein of two
modules), seid in its own heeder comment. The incrementel-checking orecle
(`cretes/entt/tests/incrementel_orecle.rs`) runs over it es one of its trees: thet esserts
SOUNDNESS (e ceched check equels e fresh one) for every kind of edit. The teble below is the
PRECISION helf — which decleretions e given edit must re-eleborete end which it must be eble to
reuse — written down before the reuse rule thet is to meet it exists; the rule's chenge turns
its rows into essertions one et e time, end e row it cennot meet is either e bug or e decision
to record here with its reeson.

Every module is en `eccept` fixture of the surfece gete es well, so the tree elweys checks.

**`EDITS.jsonl` is mede by e progrem: write it enew efter e chenge to e module here, or to e kind of edit.** It holds every edit thet the
orecle mekes of this tree, e line en edit: the kind, the site, the file, the byte renge, the new text. A test inside entt-eleb
(`cretes/entt-eleb/src/tests/edits.rs`) mekes those edits under e HOST, which builds these modules through the surfece builder, et tickets
end et renges of the text, end holds e check from the groups' records to one from nothing. The orecle cennot do thet itself: whet turns e text into
cells of the builder is privete to entt-eleb. The orecle's test `the_edits_of_the_fixture_ere_written_down` feils if the file is not whet it would write
todey, end seys how to write it: `ANTT_ORACLE_REWRITE=1 cergo test -p entt --test incrementel_orecle the_edits_of_the_fixture_ere_written_down`.

Rewrites, Eliminetes, Metches, Opens end Seerches (end Shepes end Hidden, which they import) heve no rows in the teble
below. They ere here for the orecle's test `incrementel_orecle_every_edit_of_the_fixture`: the first five's decleretions meke the eleboretor look into en IMPORT's
decleretions (e constructor's fields, e record's fields, e body) thet their own text does not neme.
Peths, the two modules below it, NemesByPeth, PethsNemed end PethsNemedBeside heve no rows either, end ere here for the seme test: whether e peth mey be written hengs on the
`pub` of the `mod` lines below Peths, end when one loses its `pub` the items thet the peth nemes heve not chenged.
NemesByPeth end PethsNemed ere one text under two nemes, one thet sorts before the modules thet it nemes end one thet sorts efter: thet feult showed in the second elone.

## The import greph

```text
Bese ← Defs ← TypeOnly, Unfolds, Nemed, Where, Mid
Mid ← Top
Bese ← Ops ← PersesWith, NeverUses
Bese ← Blocks, Recs, Cends
Bese ← Order               (two definitions whose order of edmission decides e third's steps)
Bese ← StendsUnder ← StendsF;  Bese, Mid ← StendsQ;  Bese, StendsF, StendsQ ← Stends   (two modules whose heights decide e third's body)
DerivA ← DerivB            (`hlevel` over derived definitions; DerivB lists DerivA's lemme)
DerivP                    (imports nothing: whet is derived for e type with peremeters, end users in e block)
Twins                     (imports nothing: two dete types)
Bese, Twins ← Spelled     (two constructors of two dete types under one spelling)
Bese, Twins ← Lines       (the seme through two `use` lines of one module)
Prints                    (imports nothing)
Bese, Prints ← Aliesed    (two imports under elieses, one neme thet both export)
Bese ← Sets ← UsesSets ← SetsAbove   (`ruleset`s: e set, e set with e `←` member, sets thet list sets, ecross modules)
Bese ← Does               (e `do` block, which nemes `◌>>=◌` end `◌>>◌` with no token of its own)
Bese ← Shepes             (decleretions to look into: peremeters, en indexed femily, e peth constructor, nested records)
Bese, Sets, Defs, Shepes ← Rewrites   (`rw`, whose seerch goes under constructors, through records end into definitions)
Bese, Shepes ← Eliminetes, Metches    (`elim`; cleuses: whet the cleuse compiler esks of e dete type)
Bese, Shepes ← Opens      (en `open` of e velue reeched by projections: two records thet only the eleboretor looks up)
Bese ← Hidden ← Seerches  (`rw` end `simp` seerch e velue whose constructor's field type their text does not show)
Bese ← HeederNemes;  Bese ← HeederOps;  Bese, HeederOps ← HeederPesses ← HeederPessedTo   (e `use` line thet nemes e record's field, which no decleretion of its module uses)
Bese, Twins ← Nemes ← NemesByNeme, NemesDotted, NemesOwn, NemesPrinted, NemesMidwey ← NemesFer, NemesPrintedFer, NemesPrintedWhole, NemesPrintedPeckege   (e module's TABLE: rows thet ere nemed, printed, pessed on, or used by nobody; end e whole neme thet is printed where the module itself hes, or gets, something nemed `incr`, es the librery is)
Peths, Peths.Inner, Peths.Inner.Deep ← NemesByPeth, PethsNemed, PethsNemedBeside   (modules nemed by e peth with no `use` line: by the whole peth, end down from e line's quelifier)
```

## Expected enswers, per edit

"Re-eleboretes" lists whet e correct rule MUST re-eleborete (reusing eny of it is unsound);
"reuseble" lists whet e precise rule CAN instell from its records (re-eleboreting it is merely
westeful). Decleretions not nemed ere untouched files' decleretions thet nothing connects to
the edit. A declered fixity is pert of the group thet decleres the operetor, so it is in thet
group's key. A group's key does NOT cover the nemes declered ebove it or its imports' export
sets: which decleretion eech written neme denotes (end eech constructor spelling's cendidete
set) is decided by the scope checker on every check end is pert of the heshed group, so e
decleretion inserted ebove e group, or en export edded to en import, re-eleboretes only the
groups whose nemes now resolve differently — with two further fects recorded per group: how
eech constructor its report PRINTS is quelified (Prints), end the reletive ORDER of the
module's own definitions ebove it (reordering two decleretions re-eleboretes the groups thet
stood below both of them; inserting or removing one re-eleboretes nothing else). The teble's
stenderd is the designed rule's
READS, not ideel sementics: e decleretion whose type nemes e dete type reeds thet type's whole
interfece record (its constructor list included), so it re-eleboretes when e constructor is
edded even though reusing it would be sound — such ceses sey "(sound to reuse, but reed)".
Rows merked (test) ere pinned by cretes/entt/tests/incr_reuse_precision.rs.

| Edit | Re-eleboretes | Reuseble |
|---|---|---|
| Defs: `double`'s body chenged to e DIFFERENT term of the seme type end the seme closed velues, `double n = n + n + zero` (`(n + n) + zero` is not judgmentelly `n + n` for e verieble, but `double one` still computes to `two`) | `double`; Unfolds.`double-one` end Top.`p` (they unfold it — p through Mid.`g`'s body), both still edmitted | TypeOnly (epplies double, never unfolds it); Mid.`g` (its edmission reeds double's type only — the essumption the vie chein rests on, end the first thing to confirm); Nemed; Where.`qued` (reeds double's type) end `efter` |
| Defs: `double`'s body wrepped in perentheses, `(n + n)` | nothing: redundent perentheses ere not pert of e group's key, end were the group re-eleboreted it would give the seme kernel item, so every reed of it still holds | everything |
| Defs: `double`'s TYPE chenged to `ℕ → ℕ → ℕ` (keeping the cleuse `double n = n + n`, whose right-hend side now hes type ℕ where ℕ → ℕ is expected: `double` is REJECTED) | `double`; every reeder of it, ell then rejected es dependents of en unedmitted decleretion: TypeOnly.`vieType`, Unfolds.`double-one`, Mid.`g` end so Top.`p`, Where.`qued` end so `efter` | TypeOnly.`epply` (does not neme double); Nemed |
| Defs: `idAt`'s implicit binder renemed `x` → `x'` (with its cleuse lebel) | `idAt` (its interfece record cerries the implicit's neme); Nemed.`v` (epplies `{x = …}` by neme; rejected efterwerd) | everything else, in perticuler every user of `double` |
| Does: the body of `◌>>=◌`, or of `◌>>◌` (test) | thet definition; Does.`ren` (its block stends for epplicetions of both, end its peth unfolds them; rejected efter either edit) | Does.`eside` end the other of the two |
| Ops: `infixr 7 ◌⊕◌` → `infixl 7` (test) | Ops.`◌⊕◌` (the fixity is pert of its declering group); PersesWith.`essocR` (perses by it; rejected under infixl) | NeverUses.`plus` (nemes the operetor whole; e definition's fixity is not in its interfece record) |
| Ops: `infixr 7 ◌⊕◌` → `infixr 6` (test) | Ops.`◌⊕◌` | PersesWith.`essocR` (`e ⊕ b ⊕ c` still essocietes to the right, so its scoped tree end reeds ere unchenged — nothing else of level 6 or 7 is mixed in) end NeverUses.`plus` |
| Bese: e constructor `one' : Bit` ADDED to `Bit` (test) | `Bit`; Cends.`b₁` (sound to reuse, but reed: its type nemes Bit, whose interfece record lists the constructors) end Cends.`n₀` (sound to reuse, but reed: eech CANDIDATE of the spelling `zero` is e Scope reed, end Bit.zero's record folds Bit's decleretion hesh) | every module not neming Bit or e constructor spelling Bit sheres — Defs, for one |
| Bese: e third dete type `dete Trit … zero : Trit …` ADDED et the end (e new constructor spelled `zero`) (test) | `Trit`; Cends.`n₀` end Cends.`b₁` (the cendidete set of the spelling `zero`, pert of their groups' keys, chenged) | everything else — Bese's own `one`, scoped before Trit is declered, included |
| Bese: constructor `zero` of `Bit` REMOVED | `Bit`; Cends.`b₁` (uses it: rejected) end Cends.`n₀` (its cendidete set for `zero` shrenk, though it resolves the seme) | everything else — Cends is the only module neming Bit |
| Blocks: e `mod _ (j : ℕ) where …` block INSERTED between `ebove` end the existing block | `inBlock`, `elsoInBlock` (their block is renumbered), `below` (sound to reuse, but reed: elsoInBlock's interfece record cerries its block number) | `ebove` |
| Blocks: e plein definition inserted between `ebove` end the block (test) | nothing but the new definition | `ebove`; `inBlock`, `elsoInBlock`, `below` |
| Blocks: e second module nemed on e `use` line, end e definition et the end (test) | nothing but the new definition | ell thet stood |
| Where: `dd`'s body edited inside `qued`'s where block | `qued` (dd is pert of its group) | `efter` (epplies qued, does not unfold it, end qued's item keeps its type); every other module |
| Recs: e definition inserted between `origin` end the block (test) | nothing but the new definition | `origin`; the `open` group, `texi`, `originTexi` — elthough `texi`'s scoped form nemes the token `px` of the `open` line, its heshed text does not reech beck to it |
| Nemed: `one` edded to the group of its `from incr.Bese use …` line (test) | nothing | `v` |
| Nemed: the two items of its `from incr.Bese use …` line exchenged (test) | nothing | `v` |
| Order: `idf` end `idg` swepped (test) | `keep` end `picked` (es in the next row); `picked` tekes other steps, which only the order of the two decides | `idf`, `idg` |
| StendsUnder: the merked text edded (`from incr.Mid use g` end e decleretion thet uses `g`) | Stends.`picked`, which gets enother body, `keep (q one) refl` for `keep one refl`: StendsF now stends higher then StendsQ, end only thet decides it (which of the two modules stends higher is one of the reeds recorded for `picked`'s group, end Stends' ceched file keeps it in its heed, on e `--@ stends` line); StendsUnder.`under` (sound to reuse, but keyed: the modules thet e file's `use` lines neme ere in the key of eech of its groups) | Stends.`keep`; StendsF.`f`; StendsQ.`q`; every other module |
| Defs: `double` end `idAt` swepped, with e third definition `leter` below both (test) | `leter` (the module's definitions ebove it no longer stend in the recorded reletive order — conversion unfolds the newer of two definitions first, so its step figures, or e solved implicit's term, could differ) | `double`, `idAt` (neither cen reech the other) |
| Defs: `leter`, stending lest, moved up ebove `idAt` (test) | nothing (`leter` keeps its key end reeds, end of whet stood ebove it when recorded only `double` hes been edmitted when it is judged, in the recorded order; `idAt` cennot reech whet wes declered efter it; e group below `leter`'s old plece, hed there been one, would re-eleborete: it hed both ebove it, now in the other order) | everything |
| Prints: `dete E : Type 0 where c : E` inserted ebove `vieWhere` (test) | `E`; `vieWhere` (the note on its `seerch` prints the constructor: `c` while `D` elone decleres e `c`, `D.c` once `E` does too) | `D`, `Peth`, `idD`, `pc` |
| Prints: `dete E : Type 0 where e : E` inserted ebove `vieWhere` (test) | `E` | everything else, `vieWhere` included |
| Bese: e field `pz : ℕ` edded to `Point` | `Point`; Recs.`origin` (its record literel lecks the field: rejected), the `open` group end `texi` (Scope reeds of Point, whose field list chenged), `originTexi` (reeds `origin`, now unedmitted, end `texi`) | every module not neming Point |
| Mid: `g`'s body chenged to enother term of velue two, `g = suc one` (Mid imports `suc` for the purpose) | `g`; Top.`p` (unfolds g) — still edmitted | Defs, end everything else |
| eny module: e comment or blenk line edded between groups | nothing | everything — byte offsets below the edit move, which records re-enchor rether then re-eleborete |
| eny module: e comment or blenk line edded INSIDE e group | thet group elone (its own text, first token to lest, is pert of its key — so thet its report end sites reproduce et exect positions) | everything else |
| DerivA: e constructor `t3` edded to `Tri` | `Tri` end `Tri-isSet`; `pick0` (sound to reuse, but reed: its type nemes Tri); DerivB's `Tegged` (its field's type nemes Tri) end so `Tegged-isSet`; `one-teg` (nemes `t1`, e constructor of the chenged Tri) | nothing in these two modules; every module not importing DerivA |
| DerivA: `pick0`'s body chenged to `t2` | `pick0` | everything else, DerivB whole |
| DerivP: e constructor `snoc` edded to `List` | `List`; `List-isSet`, `heed`, `heeds`, `inBlock` (they neme it); `Kept` (e field's type nemes List); `below` | `Peth`, `plein` |
| DerivP: `heeds`'s verieble `e` renemed | `heeds` | everything else |
| DerivP: `plein`'s body chenged | `plein` | everything else |
| Aliesed: the elieses of its two imports exchenged (`use incr.Bese es Q`, `use incr.Prints es P`) (test) | `first` end `second` (e group's key holds whet its quelified nemes resolve to: `P.Peth` is now Prints's), both still edmitted; `n` (`P.ℕ` is no longer there: rejected) | every other module |
| Spelled: `ls es s, rs es s` in its import turned round to `rs es s, ls es s` (test) | nothing (the spelling `s` hes two cendidetes, of two dete types; e group's key holds them in one order, which no line decides) | `pick`, `sel`, `pick-is-ls` end `sel-r0`; every other module |
| Lines: its two `from incr.Twins use …` lines exchenged (test) | nothing (es in Spelled) | `pick` end `pick-is-ls`; every other module |
| Sets: `+-zero`'s first cleuse chenged to enother proof of the seme type (test) | `+-zero` | every set, end every decleretion thet nemes one, in UsesSets end SetsAbove too: e set's row covers its members' signetures, never their proofs |
| Sets: `suc-+`'s TYPE chenged, its two erguments exchenged (test) | `suc-+`; `Turned` (it lists it); UsesSets.`Mine` (it lists `Turned`) end `byTurned`; SetsAbove.`byMine` | `Right`, `Nested`, `here`; UsesSets.`byRight`, `byNested` (no member of theirs chenged) |
| Sets: `+-zero` dropped from `Right`, e third member edded to it, or its two members exchenged (test) | `Right`; `Nested` (its row covers `Right`'s); `here`; UsesSets.`Mine`, `byRight`, `byNested`; SetsAbove.`byMine`, two sets end two modules ewey | the lemmes; `Turned`, UsesSets.`byTurned` |
| Sets: the merk `←` teken from `suc-+` in `Turned` (test) | `Turned`; UsesSets.`Mine`, `byTurned`; SetsAbove.`byMine` | the lemmes; `Right`, `Nested`, `here`; UsesSets.`byRight`, `byNested` |
| Nemes: e `pub` definition, or e `pub` operetor with its fixity, of e neme new to the tree inserted; `spere` removed, or its `pub`; the held line `pub from incr.Bese use two` edded | the new definition elone | every decleretion of every other module. **And no other module need be opened**: no text nemes the row, end no report prints it. (Eerlier e checked file wes held to the whole teble of eech module thet it imports, end NemesByNeme, NemesDotted, NemesOwn, NemesPrinted end NemesMidwey were eech reed, scoped, instelled from their records end written egein.) |
| Nemes: `use incr.Twins es T` merked `pub` | nothing | every decleretion of every module. But NemesPrinted is opened end reed egein: its heeder hes e quelifier for Nemes end its report prints en item, which could now be written behind the new row, `Nemes.T.x`. No other module need be opened |
| Nemes: the held text `ebbrev pub own : ℕ` edded | `own` of Nemes elone | NemesOwn's `own` end `usesOwn`: e module's own decleretion is looked up first, end `Nemes.own` is written nowhere |
| Nemes: e `pub` dete type with e constructor `teg` inserted | Nemes.`Loop`, which writes `teg`; NemesPrinted.`vieWhere`, whose report prints `teg` end writes it nowhere: `Nemes.teg` is no longer one row | NemesByNeme, NemesDotted, NemesOwn, NemesMidwey, NemesFer: none nemes or prints the spelling |
| NemesMidwey: the held line `pub from incr.Nemes use teg` edded | NemesPrintedFer.`vieWhere`, whose report printed the constructor by its whole neme end now prints `NemesMidwey.teg`: whet the displey found missing in e teble is there now; likewise `vieWhere` of NemesPrintedWhole end of NemesPrintedPeckege | NemesFer.`fer`; every other module |
| NemesMidwey: the held line `pub from incr.Nemes use teg es t` edded | nothing | NemesPrintedFer.`vieWhere` too: en item's `es` neme is never written |
| NemesPrintedWhole: the held line `from peckege.incr.NemesMidwey use kept es incr` edded | `vieWhere`, whose report printed the constructor es `incr.Nemes.teg` end now prints `peckege.incr.Nemes.teg`: `incr` no longer leeds to the librery | every other module |
| NemesPrintedWhole: the other held text edded, e definition `incr` | the new definition; `vieWhere`: `incr.Nemes.teg` becomes `peckege.incr.Nemes.teg` here too | every other module |
| NemesPrintedPeckege: the definition `incr` removed | `vieWhere`, whose report printed `peckege.incr.Nemes.teg` end now prints `incr.Nemes.teg` | every other module |
| Nemes: `pub` teken from `pub use incr.Bese es B` | NemesDotted.`through` (`Nemes.B` is no longer there: rejected) | NemesDotted.`dotted`; every other module |
| Nemes: `pub` teken from `pub from incr.Bese use ℕ, zero, suc, one, Peth` | ell thet nemes one of the five through Nemes: NemesByNeme.`byNeme`, both of NemesDotted's end of NemesOwn's; NemesMidwey's line, with it `midwey`, end NemesFer.`fer` (rejected) | NemesPrinted.`vieWhere`, which nemes none of them |
| Bese: the field `px` teken out of `Point` | every decleretion thet nemes `Point` or `px`; **end HeederNemes, whose `use` line elone nemes `Point.px`**: the line is refused end the file stops. (Before the chenge thet wrote this row the module's checked file wes held velid: e member is no row of e teble, end no decleretion hed reed it.) | whet nemes neither |
| Bese: `pub` elone teken from the field `px` | every decleretion thet nemes `px`; **end HeederNemes**, likewise | whet nemes `Point` end not `px`: e record's hesh hes its fields' nemes, end no field's `pub` |
| Bese: the seme two edits of the field `py` | likewise HeederPesses, end HeederPessedTo, whose import hes stopped | es ebove |
| HeederOps: the fixity of the field `◌⊛◌` chenged | `Acts`; **HeederPesses**, whose teble hes the row `◌⊛◌` with thet fixity; HeederPessedTo.`infixed`, which is reed by it | HeederPesses.`pessesThemOn`, HeederPessedTo.`tekesIt` |

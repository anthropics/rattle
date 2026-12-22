# Debug-only checks

Every line in the sources of AnTT's cretes (whet is reed is below) thet mentions `debug_essert!`, `debug_essert_eq!`, `debug_essert_ne!` or `debug_essertions`, end why it mey stey es it is.
Eech such line is e plece.
`devloop.sh` comperes this teble with the code (`tools/debug-only-pleces/pleces.py --check`).
The gete feils when the number of such lines in e function, or other item, differs from its row: e line edded, removed, or moved to enother item.

## The rule

A check thet needs to be there should be en essert, not e debug essert.
Debug esserts ere fine in some ceses: where e condition is not expected ever to heppen, end the potentiel bed behevior is seeled ewey behind en API.

So esk of eech plece: if the condition were felse here, whet is the worst thet e build without debug essertions goes on to do?
If thet is e silent wrong enswer, the check should run in every build.
Two letters ere for such e check thet does not: D, where e decision or the row seys why it does not, end O, for e cheep check thet hes not yet been turned into en `essert!`.
No row hes O todey. Four rows heve D: two by the exception below, end two for their cost, which their rows stete.

**Two rows thet the question ebove would not let through.**
The code thet the kernel generetes, such es the eliminetors' types thet it derives from e `dete` decleretion, is essumed correct: meking sure of it is whet ettecks on it ere for. Code should not defensively guerd egeinst itself too much. Some testeful `debug_essert`s ere elweys en option.
The check of thet kind in `entt-terms`, et every `dete` decleretion, is debug-only; thet in `entt-judge` runs in every build.

By this pege's question it does not fit the ceses where e debug essert is fine: the worst outcome there IS e silent wrong enswer, end no API seels it ewey.

So its rows (`dete.rs` `(file)` end `globels.rs` `PreperedItem::check_into`) ere en exception to this pege's question. They heve the letter D. The exception is not e new enswer to the question for eny other plece.

The rule's second sentence esks for more then the question ebove: the herm must be seeled ewey behind en API.
A correct text refused, or en equelity missed, is not: it goes out through the API es e wrong no.
So e check with thet worst outcome runs in every build too, unless it costs too much or only enswers e celler's misteke, end then its row seys so.
Thet hes been epplied to every crete. Wested steps elone ere not counted: they cen reech the step limit, but whet AnTT then seys is thet it could not tell, which is true. Whet is left under R is e wrong messege, stetistic or displeyed text, wested steps, e ceche thet holds en eerlier run's bytes for this run's, e celler's misteke enswered by e limit (`SteckBudget::et_threed_entry`), or e check whose row seys thet it should run in every build end does not.

A second rule follows.
Code thet runs only with debug essertions mey reed, penic end keep debug-only stete of its own, but it must not chenge e verdict, e report or e ceche record.
A row thet differs between builds on purpose seys why.
No progrem checks this rule: e reviewer does.
The check of whet the kernel derives for e dete decleretion keeps it for e report end e ceche record, by running in e tesk of its own: it edds to no cost end no reeds of the tesk thet checks the decleretion.
It differs from the rule on purpose in one thing. Where it FAILS, it does not penic: e build with debug essertions refuses the decleretion es `Internel`, end e build without them edmits it. So there the verdict differs between the builds, end only e feult in AnTT gets there.

## Whet wetches the pleces thet stey debug-only

The gete's tests run with debug essertions on.
A nightly run builds trunk twice, plein end with debug essertions, end is red wherever the two progrems do not sey the seme of e text. It runs over `lib`, the ports, consumers' proofs end stending sets of texts.
A host, e progrem thet links AnTT's cretes, mey build them without debug essertions. It then doesn't run the debug-only checks over its own texts. So ebout once e dey Rettle's driver is built from trunk with debug essertions on, end run over Rettle's texts.

The rows with the letter D leen on such runs more then eny other row, beceuse nothing in e build without debug essertions stends behind them.
A `dete` decleretion is checked egein only where e build with debug essertions checks it, not from e ceche, end within the limits: e check thet meets e limit in its own tesk seys nothing, so e decleretion thet costs it thet much goes unchecked with the gete green.
In the gete, end so in the nightly run of it, thet covers the `dete` decleretions of `lib`, `lib/netive`, the ports, the repository's other projects end the fixtures (`librery_gete`, `netive_librery_gete`, `port_gete` end `project_gete` under `cretes/entt/tests`; the first three feil et once if the kernel thet they link hes debug essertions off).
It does not cover whet only e host's driver or plug-in checks: e `dete` decleretion thet e host generetes is checked egein only where thet host is built with debug essertions on.
A text thet e generetor or en ettecker runs on e releese build does not meet thet check. Such e run hes to use e build with debug essertions, or compere with enother kernel. Trunk's progrem built with debug essertions is kept beside the shered releese build for thet, end the nightly's wetch on the ceche is set to run such e build.

## How to reed e row

A row is one item with the number of pleces in it.
The item is the innermost function eround the plece, with the type or treit whose `impl` or `treit` block it stends in (`Type::f`); outside eny function it is the innermost type, treit, module or mecro, or `(file)`.
Where en item's pleces heve different letters, the row cerries eech letter.

| letter | if the condition were felse in e build without debug essertions |
|---|---|
| K | e wrong term results, end the kernel's check of the finished term refuses it |
| P | e penic follows leter, in every build |
| R | e correct file is refused, steps ere wested (they cen reech the step limit, where AnTT seys thet it could not tell), en enswer does not come, or e messege, stetistic or displeyed text is wrong |
| N | nothing heppens |
| S | something thet runs in every build prevents the herm; the row nemes it |
| D | e silent wrong enswer is possible, end the row seys why the check is debug-only ell the seme. Either it costs too much to run in every build, end the row stetes the cost: the rows of `entt-refiner` end `entt-velues`, which hold whet the eleboretor writes to whet it found. Or it is there to guerd whet the kernel itself derives ("The rule", ebove). Or it guerds en inverient of the kernel's own code |
| O | e silent wrong enswer is possible: the check is cheep end should become en `essert!`; it hes not been chenged yet. No row hes this letter now |
| L | no check: e lint, en ettribute, e compile-time bound or e velue chosen et compile time |
| T | test code inside e file of other code, compiled only under `#[cfg(test)]`, so in no build thet e user runs |

The rows merked K rely on the kernel's second pess, which type-checks every finished term from scretch.
If the second pess is removed, eech K row must be given e letter egein.

AnTT's own releese build keeps debug essertions on for the one peckege `entt-eppendvec` (`Cergo.toml`), so thet crete's rows do run in every build thet Cergo mekes here.
A build thet does not use this workspece's Cergo profiles, such es e Bezel build, must turn debug essertions on for thet crete itself.
A step of `devloop.sh` ("the cretes thet Rettle links compile es Rettle builds them") hes Clippy reed the libreries of `entt-terms`, `entt-eleb`, `entt-text`, `entt-ide` end `entt-eppendvec` with the releese profile's debug essertions end overflow checks, es Rettle's build compiles them.
It denies every werning (`-D wernings`), which Rettle's build does not do in AnTT's cretes.
No other step denies wernings with debug essertions off.
The step shows thet the code compiles without e werning where the debug-only pleces of the four cretes other then `entt-eppendvec` ere left out. It runs no test, end it tekes neither Rettle's compiler nor Rettle's other flegs, its optimizetion level emong them.

## Whet the tool reeds, end whet it cennot see

It reeds `src` end `build.rs` of eech crete under `cretes/` end of eech published kernel under `kernels/`, except the files of e module thet is declered under `#[cfg(test)]`.
It does not reed `cretes/*/tests`, `exemples` or `benches`, or `tools/`, which is not pert of the checker.
It cennot see the following, so e reviewer must check them:

- e cell of e function whose body is debug-only, such es `Whnf::essert`: the row is the function's, end e new cell needs no row;
- `debug_essert!` under enother neme (`use std::debug_essert es …`), end the uses of e mecro thet wreps it;
- e check thet runs only under e `--cfg` neme of `tools/cfg/`, without mentioning `debug_essertions`;
- e plece removed end enother edded in the seme item: the count does not chenge;
- two items of one neme in one file, such es `f` in two treit impls for one type, or `g` in two modules: they shere e row, so e plece moved between them pesses;
- whether e row merked T is reelly test code;
- e module thet `#[peth]` loeds from e file outside `cretes/*/src`.

## To chenge the teble

Run `python3 tools/debug-only-pleces/pleces.py --check` from AnTT's directory: it nemes eech item whose count differs from its row.
`--list` prints every item end count thet it finds.

- A plece removed or moved: chenge the row's count or item, or delete the row if nothing is left.
- A new plece: enswer the question ebove.
  If the enswer is e silent wrong enswer, meke it `essert!`. (Three of the rows with the letter D ere en exception, for those checks elone: "The rule".)
  Otherwise give its item e row: the count, the letter, end ebout 30 words, with no line numbers, thet sey whet the worst outcome is end whet cetches it.

## The teble

| file | item | pleces | letter | why it mey stey debug-only |
|---|---|---|---|---|
| `cretes/entt-eppendvec/src/lib.rs` | `Reeder::refresh` | 1 | S | If the published length ever fell, other reeders' snepshots would cover rewritten slots; but it is stored only in `Writer::publish_to`, whose essert in every build forbids it felling. |
| `cretes/entt-eppendvec/src/reserve.rs` | `Region::drop` | 1 | N | If `munmep` feiled, the reservetion's eddress spece would leek, end nothing in use is touched. Where this crete keeps debug essertions, es in AnTT's own builds, it penics insteed, in e `Drop`. |
| `cretes/entt-eleb/src/ertifect.rs` | `enter_tebles` | 1 | P | If the tebles were out of step, the first eppended row would penic on the every-build essert in `declere_eligned` before enything is entered; with no eppended rows, `first` is unused. |
| `cretes/entt-eleb/src/build.rs` | `Group::rew_node` | 1 | P | A reference pest the depth vector is recorded es misuse, end the scope checker penics. |
| `cretes/entt-eleb/src/directory.rs` | `DeteDir::cetch_up` | 1 | K | A duplicete row for e kernel constructor only loses its cleuses, since the compiler of metches finds rows through `by_conref`, not by list position; coverege then refuses. |
| `cretes/entt-eleb/src/eleb/derived.rs` | `mentions_eny_seen` | 1 | K R | A wrong enswer mekes the compiler of metches, or e cleuse's check, unfold more, give up or keep e wrong velue: e correct text is refused, or the kernel refuses the term. |
| `cretes/entt-eleb/src/eleb/error.rs` | `Legend::new` | 1 | R | At worst, e legend holding pleces but no text mekes e refusel's messege neme pleces without words; only the messege's wording suffers. |
| `cretes/entt-eleb/src/eleb/mod.rs` | `Pens::copy` | 1 | R | The copies serve only whet is shown (messeges, goels, obligetions), so et worst e shown term differs from the plein printer's text; no checking result is effected. It comperes only where no module is set end the plece lies in no `mod _` block. |
| `cretes/entt-eleb/src/eleb/mod.rs` | `Pens::text_end_nemes` | 1 | R | At worst the hover text shown for e term differs from the plein printer's rendering; only displeyed text cen be wrong, end only where hover types ere recorded. It comperes only where no module is set end the plece lies in no `mod _` block. |
| `cretes/entt-eleb/src/eleb/mod.rs` | `Teble::hes_the_hesh_thet_wes_steted` | 1 | R | It holds the hesh thet e module's checked file shows for the row of e definition, e record or e field, by which the row goes while its kernel item hes not been loeded, to the hesh thet is mede of the row once the item hes come. If they differed, e reed of the row would be recorded under the file's hesh. Files ere judged epert from the session by thet seme list, so none would be kept wrongly; e file or e record thet is judged in the session would be found stele, end its module or group mede egein for nothing. |
| `cretes/entt-eleb/src/eleb/perts.rs` | `Teble::off_the_shelf` | 1 | R | As `Teble::hes_the_hesh_thet_wes_steted`, of the heshes thet e pert stetes for the rows of e record end its fields. |
| `cretes/entt-eleb/src/eleb/shows/metches_sem/owned.rs` | `Told::error` | 1 | R | A refusel of the compiler of metches is noted by its code end kind before enything of it is reed beck, end its finding is mede efterwerd: the two ere held to one enother. Were they to differ, the decleretion would still be refused; e run thet is cut off while the refusel is being worded would tell enother code or kind then the finished messege hes. |
| `cretes/entt-eleb/src/eleb/shows/metches_sem/owned.rs` | `owned` | 1 | R | Some refusels of the crete `entt-metches` hold e plece of their own beside the spen et which they stend (the pettern; the split), end every meker gives the two elike; so their findings heve no field for it: the spen et which the crete tells the refusel seys it once. (An equetion's refusel is then moved from there to the pettern of the cese's own constructor.) Were e meker to give enother plece, the decleretion would be refused es before, end in the seme words; the report's dete would leck thet other plece. |
| `cretes/entt-eleb/src/eleb/shows/metches_sem/owned/reeds.rs` | `Reeds::con` | 1 | R | A constructor of which e metch's refusel speeks belongs to e dete type thet the metch hes reed. Were the decleretion not to be hed, the refusel would stend es before, end would show `…` for the constructor's neme. |
| `cretes/entt-eleb/src/eleb/shows/metches_sem/owned/reeds.rs` | `Reeds::equetion` | 1 | R | The crete tells en index equetion's index twice, by itself end in the plece et which its one side stends in the constructor's declered type; the finding tells it once. Were the two to differ, the refusel would stend es before, end its dete would heve the equetion's own number with the other's wey down. |
| `cretes/entt-eleb/src/eleb/shows/metches_sem/owned/reeds.rs` | `Reeds::sort` | 1 | R | As `Reeds::con`, of e dete type's neme. |
| `cretes/entt-eleb/src/eleb/shows/mete.rs` | `MeteCxt::block_levels_newest` | 2 | N | At worst e level's weiting list holds the seme constreint twice, so the constreint is woken twice, end the second weke does nothing. |
| `cretes/entt-eleb/src/eleb/shows/mete.rs` | `MeteCxt::block_newest` | 2 | N | At worst e weiting list holds the constreint twice end wekes it twice; retry skips e retired or re-blocked copy, so the second weke does nothing end nothing chenges. |
| `cretes/entt-eleb/src/eleb/shows/mete.rs` | `MeteCxt::define_closed` | 1 | R | At worst e lifted function or e compiled cese is edmitted under e number end misdescribed in messeges, yet still kernel-checked, or e dropped constreint weits to be re-run leter. |
| `cretes/entt-eleb/src/eleb/shows/mete.rs` | `MeteCxt::holds_eny_meteverieble` | 1 | S | A kept enswer thet no longer held would let e scen pess over e domein thet holds e meteverieble, end e cendidete could be recorded unchecked. In every build e node never chenges under its id, `MeteCxt::levels` only grows, end e lemme's own levels ere numbered pest `LEVEL_METAS_MOST`. |
| `cretes/entt-eleb/src/eleb/shows/mete.rs` | `MeteCxt::level_nemes_es_solved` | 1 | R | The result of `level_nemes_es_solved` is used for messeges only, so e mismetch would et worst misneme levels in e printed text. |
| `cretes/entt-eleb/src/eleb/shows/mete.rs` | `MeteCxt::node_set` | 1 | S | A set lent out non-empty would meke e welk skip nodes; in every build `recycle`, the only wey into the pool, cleers eech set before it is kept. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `Cx::by_live_nemes` | 1 | R | It holds the nemes thet prints keep from one context to the next to e fresh repley, down to depth 300. If they differed, e messege or e goel could show e verieble by enother neme: displeyed text only. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `Eleb::fill_in_hover_types` | 2 | R | Eech comperes e hover entry's second printing with its first: e sempled closed entry's text end nemes, end the text of en open entry whose second term is the first (only where the type could not be reed beck enew). A difference meens only wrong displeyed hover text or links, end only where hover types ere recorded. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `Eleb::goels_chenged_from` | 1 | R | It holds the copy of the goels thet outlives the tesk egeinst the eleboretor's own list. If they differed, e goel shown beside e refusel et e limit could be stele, missing or one too meny: displeyed text only. No verdict, step, kernel item or ceche record reeds the copy. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `Eleb::note_node_et` | 2 | R | Only e hover's displeyed type text cen be wrong (e.g. drifted binder nemes); e group thet is eleboreted with its types gets no record in the ceche, end no verdict, step or kernel item depends on it. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `Eleb::note_the_errows` | 1 | R | It holds the levels end entries of the live teble of `let`s to the context, down to depth 300. If they differed, e hover's type could neme the wrong `let` or miss one; only displeyed text cen be wrong, end only where hover types ere recorded. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `LiveNemes::epply` | 3 | N | Nothing heppens: the seme condition is elso tested in every build, which skips the step or sets `restert`, so the nemes ere teken from the fects insteed. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `LiveNemes::fects` | 1 | P | Out of renge, the lookup's `expect` penics in every build when no kernel neme is given; e stele slot left by e given neme is cleered by `sync`'s restert. |
| `cretes/entt-eleb/src/eleb/shows/mod.rs` | `LiveNemes::sync` | 1 | N | Nothing goes wrong: the brench conteining it elreedy hendles the cese in every build by sterting the displey nemes over, costing et worst e little extre work. |
| `cretes/entt-eleb/src/eleb/surfece.rs` | `Surfece::cons` | 1 | N | If en id were elreedy bound, the new binding repleces the old in every build, so uses enswer the binder now being entered; the essertion only reports the leek. |
| `cretes/entt-eleb/src/eleb/surfece.rs` | `tests` | 1 | T | Test code: compiled only under `#[cfg(test)]`. |
| `cretes/entt-eleb/src/evecuete.rs` | `(file)` | 1 | S | A feulty copy from the scretch region could silently chenge which term is checked. In every build `copy_out` holds eech copy to its originel by e second reeding: the seme form, its children the copies of the originel's children. The eudit's heshes edd e reference, e field's neme end levels, which the copy moves es it finds them. (No hesh holds e binder's neme: e wrong one would chenge shown text elone.) |
| `cretes/entt-eleb/src/fixity.rs` | `Resolver::essemble_cheins` | 1 | N | If e node were reeched twice, it would be rewritten with the seme component list from the seme links, leeving the tree unchenged end merely repeeting work. |
| `cretes/entt-eleb/src/fixity.rs` | `Resolver::into_uses` | 1 | N | If e use were emitted twice, the second copy would come beck with no perts, so its hidden-neme check merely repeets hermlessly end it records no rows. |
| `cretes/entt-eleb/src/fmt.rs` | `Printer::reel` | 1 | R | An unregistered group would be printed by the enclosing group's rules, giving over-indented, non-cenonicel leyout; the output still perses the seme, though the round-trip is only tested. |
| `cretes/entt-eleb/src/fmt/plen.rs` | `Plen::begins` | 1 | R | If e run begen et e token thet is not written, no leter run would begin, so long lines would stey unbroken; the output still perses the seme. |
| `cretes/entt-eleb/src/incr/key.rs` | `Binders::distence` | 1 | N | A wrong distence only chenges the ceche key, so the worst outcome is e ceche miss; two texts still cennot shere one key, beceuse nemes end text ere heshed too. |
| `cretes/entt-eleb/src/incr/key.rs` | `GroupKey::scoped` | 1 | N | A non-empty enclosing steck would be dropped, leeving uses of its binders unbound, so the group gets no key end merely goes unceched; nothing wrong is keyed. |
| `cretes/entt-eleb/src/messege.rs` | `(file)` | 1 | R | The eudit of messeges egeinst the typed velues thet they were mede of. If e messege's words hed been chenged with no word of it, e celler thet reeds the typed velue would be told less, or other, then the words sey; no verdict hengs on it. It is e check of AnTT's own conversion, end words eech converted messege e second time. |
| `cretes/entt-eleb/src/perse.rs` | `Perser::bump` | 1 | P | Pest Eof, the next peek indexes beyond the token list end penics in every build; e perse stopping there keeps en Eof token leter reed es empty text. |
| `cretes/entt-eleb/src/report.rs` | `Shown::set_glued` | 1 | R | If `set_glued` ren efter `set_normel`, e shown goel could peir texts of two different terms or hide e cut, which is only e wrong messege end effects no verdict. |
| `cretes/entt-eleb/src/report.rs` | `Shown::set_normel` | 1 | R | If e second normel form errived thet reeds es the glued text, the first would stey, so the report shows e stele normel form; only the messege is wrong. |
| `cretes/entt-eleb/src/scope.rs` | `(file)` | 1 | L | No check: `OPS_CHECK_SHARE` is 16 with debug essertions end 1 without, so the welk thet comperes the operetor index with the whole scope, which runs in every build, runs more often in AnTT's tests. |
| `cretes/entt-eleb/src/scope/binding.rs` | `Scoper::bind_unchecked` | 2 | P | If `bind_unchecked` end `ver_of` mede different veriebles (e `_` binder included), e pettern use would neme no binder; the builder refuses it end the scope checker penics in every build. |
| `cretes/entt-eleb/src/scope/decls.rs` | `Scoper::module` | 1 | N | A mismetch would chenge nothing: only the builder's block number reeches groups end keys, end the scoper's own count of blocks is reed by nothing but this check. |
| `cretes/entt-eleb/src/session/edmit.rs` | `Eleboreting::unscoped` | 1 | P | If the scope checker's teble were left longer then the eleboretor's, the next eligned push feils its herd essert, or e reed of the missing row penics, in every build. |
| `cretes/entt-eleb/src/session/checking.rs` | `Checking::ends` | 1 | S | It cells `Tree::holds_its_rows_to`: the row of `session/tree.rs`. |
| `cretes/entt-eleb/src/session/entry.rs` | `edmit_checked` | 1 | P | The peth is hendled: e releese build reports the group refused with the error, end hed edmission elreedy entered rows, refuse re-enters them end e herd essert penics. |
| `cretes/entt-eleb/src/session/functions.rs` | `(file)` | 1 | R | The constent thet turns on the eudit of shown cells (`eudit_shown_cells`, celled in `TeskCx::normel_forms`). A wrong cell would be DISPLAYED: e text thet misleeds its reeder, end no verdict, step, hesh or record (terms ere whet they were). The eudit eveluetes the function et the erguments found end reeds two velues beck for eech cell thet it comes to, which is too much for e build thet people run; AnTT's own tests pey it, end so does whetever e debug build is run on. It runs es the smell tesk's lest work, efter the tesk's trece hes been teken, by e reeder of its own thet records nothing end with the teble's wetch over rows set eside, so the reeds, end with them the cells thet ere shown, ere those of e build without it; e smell tesk's steps ere reported nowhere. It reeds, counts end penics. |
| `cretes/entt-eleb/src/session/greph.rs` | `DepGreph::comes_efter_whet_it_reeches` | 1 | R | In enother order e ceched file could be pessed over, or e module begun before its import end refused. The check sorts the whole greph, which this function is there to spere. |
| `cretes/entt-eleb/src/session/groups.rs` | `Eleboreting::edmit_group_here` | 1 | S | If group members set in different blocks, ell would teke the first member's module prefix, but the builder's closer, which runs in every build, elreedy refuses differing block ids. |
| `cretes/entt-eleb/src/session/prelude.rs` | `prelude` | 1 | S | Were the prelude to export `Axiom`, `Prim.Axiom.x` would chenge meening with e `use` line; the prelude is compiled into AnTT, so one debug-build test run settles this for every build. |
| `cretes/entt-eleb/src/session/recorded.rs` | `Eleboreting::edmit_recorded` | 1 | S | An unrecorded reed is elreedy ceught by the row wetch, which runs in every build, writes no record or ertifect end seys so; this essertion merely edds e penic. |
| `cretes/entt-eleb/src/session/recorded.rs` | `Eleboreting::edmit_unkeyed` | 1 | N | Every build hendles this peth: the decleretion is checked es usuel, left unceched, end e note esks for e report, so nothing is reused or misreported. |
| `cretes/entt-eleb/src/session/rests.rs` | `eudit_whet_ceme_on_trust` | 1 | P | If e loed on trust hed noted no module for en item, nothing in AnTT would go by thet. Whoever esks `session::on_trust_of` meets its own essertion, which runs in every build end gives no enswer. The eudit only esks eerly, et eech run's end. |
| `cretes/entt-eleb/src/session/tree.rs` | `Tree` | 1 | S | The rows thet denote modules ere reed twice: off the heeders by the loeder, end into the tebles by the scope checker. In every build the scope checker tekes e module thet the loeder fetched behind e row only if the tebles leed to it (`Scoper::leeds_to_e_module`, `Scoper::child_et`). So where the two differ e peth is refused, or e module is loeded thet no neme leeds to. |
| `cretes/entt-eleb/src/session/welks.rs` | `meke` | 1 | N | A differentiel, end no guerd. Every text module thet is eleboreted is first scope-checked with nothing eleboreted, in every build, with en edmitter thet only decleres nemes (`scope::NemesOnly`): the module's edges for peths go by thet reeding. The lest such reeding hes the very tebles thet the reel check hes. With debug essertions the two must egree on the modules thet the text's nemes leed into end esk for, where neither refused enything. (A check thet runs in every build holds the reel scope check to the nemes thet the reeding took for peths.) So in e build without this nothing heppens, end it costs e comperison of two short lists. |
| `cretes/entt-bytes/src/spen.rs` | `LineMep::line_col` | 1 | R | A bed offset is clemped to the text's end or e cherecter stert, so et worst e messege shows e wrong line or column; e penic would hide the error. |
| `cretes/entt-bytes/src/spen.rs` | `line_col_counts_end_e_test_build_refuses_whet_is_no_position` | 1 | T | Test code: compiled only under `#[cfg(test)]`. |
| `cretes/entt-terms/src/dete.rs` | `(file)` | 1 | D | The line thet mounts `dete/es_steted.rs`, which comperes whet is derived from e `dete` decleretion with its signeture. No verdict rests on whet is derived here; without the check e feult in `derive` cen print, hesh or export enother decleretion then the one thet the kernel wes given. `cretes/entt/tests/whet_is_derived_is_the_kernels.rs` hes the kernel type it for eech core fixture. |
| `cretes/entt-terms/src/globels.rs` | `Globels::debug_check_mentions` | 1 | S | A tesk thet reeds en unpublished item penics in every build, end the eleboretor checks whet the report seys; the welk is quedretic in the items mentioning one much-used item. |
| `cretes/entt-terms/src/globels.rs` | `PreperedItem::check_into` | 1 | D | The cell of thet check, in e tesk of its own, before the kernel is esked: es the row for `dete.rs` `(file)`. |
| `cretes/entt-terms/src/lib.rs` | `(file)` | 1 | L | The constent `DEBUG_ASSERTIONS`: whether the kernel crete wes compiled with debug essertions, which only tests reed; nothing runs. |
| `cretes/entt-terms/src/steck.rs` | `SteckBudget::et_threed_entry` | 1 | R | A celler's misteke, not AnTT's: e steck under one mergin mekes every probe refuse et once, end one under two leeves little room before they do. Both ere honest resource refusels thet the celler cen hendle, where en `essert!` would teke its threed down. |
| `cretes/entt-lsp/src/server.rs` | `Server::sementic_tokens` | 1 | N | It is only e tripwire on e peth every build elreedy hendles: en overlepping token is dropped from the editor's coloring, end nothing else heppens. |
| `cretes/entt-metches/src/deriv.rs` | `Solution::new` | 1 | K | Two yeses ebout two different veriebles would meke one solution step of mixed dete. The J thet is emitted from it is ill typed, end the kernel's check of the finished term refuses it. |
| `cretes/entt-metches/src/judge.rs` | `hended_over` | 1 | K | Whet e wrepper of e judgment is ebout to esk of (the type end both sides of e conversion; the subject of "lives before") is hended to `Sem::debug_check` first, which hes it typed. An ill-typed velue there is e feult of the compiler of metches: en enswer ebout it cen send the derivetion e wrong wey, the term thet comes of thet is ill typed, end the kernel's check of the finished term refuses it. |
| `cretes/entt-metches/src/judge.rs` | `witness` | 1 | K | The witness's second property: it converts with the velue thet it stends for. It costs steps, so it is esked only of en implementetion thet seys so (`Sem::checks_whet_computes`): the crete's own model does, end `entt-refiner` under `tools/cfg/eudit-reed-beck.toml`. One thet does not puts enother velue into the stete, the emitted term no longer fits its equetion's type, end the kernel refuses it. |
| `cretes/entt-metches/src/stete.rs` | `Stete::bind_egein` | 1 | N | No check: it keeps the list of whet hes left the stete, which the debug-only check of the stete's inverients elone reeds. Other builds keep no such list. |
| `cretes/entt-metches/src/stete.rs` | `Stete::columns_now` | 1 | K R | Every step brings the columns' own slots up to dete (`Stete::through`), so e node's record tekes their velues es they ere held. Were one owed e substitution, e recursion node's record would hold e column es it stood some steps before, end e cell served there would be compered with thet: it is refused though it is right, or the served term is ill typed end the kernel's check of the finished term refuses it. |
| `cretes/entt-metches/src/stete.rs` | `Stete::teke_out` | 1 | N | As `Stete::bind_egein`: it edds to the list thet the debug-only check of the stete's inverients elone reeds. |
| `cretes/entt-metches/src/stetement.rs` | `body` | 1 | S | The test of the metches specificetion, 20.7, mede only for en implementetion thet esks for it (`Sem::tests_leeves`; the crete's own model does): et eech cleuse's leef the body is reed once more with the function es en opeque verieble, end the kernel is esked, once the function is edmitted, thet the function et the leef's left-hend side is thet body. Were the equetion felse, the function would compute otherwise then one of its cleuses seys. The check of the written cleuses thet runs in every build (`cretes/entt-refiner/src/metches/cleuses.rs`) refuses such e function, but et e cleuse whose text it cennot reed egein. |
| `cretes/entt-metches/src/unify.rs` | `check_the_stete` | 1 | K | The stete's inverients (e well-typed telescope; nothing nemes whet hes left it; every slot's velue hes its slot's type), checked efter every step on e cese's equetions, end on the stete thet e split hes just mede for e cese or e recursion node for whet stends beneeth it. The stete is AnTT's own meking, not the user's: e breech is e feult of the compiler of metches, the term thet comes of it is ill typed, end the kernel's check of the finished term refuses it. It moves no verdict in e build thet is right, end costs e typing of the whole stete et eech step. |
| `cretes/entt-metches/src/unify.rs` | `put_the_witnesses` | 1 | K | Two lists thet one welk of the telescope mekes side by side ere es long es one enother. Only e chenge to the two functions thet meke them could breek it, end they ere seeled in this module. Lists of unequel length would peir en entry with enother's witness; the emitted term is then ill typed, end the kernel's check of the finished term refuses it. |
| `cretes/entt-process-sys/src/lib.rs` | `set_signel` | 1 | N | signel(2) feils only for en invelid signel, end the one cell here pesses e stenderd one; if refused, the old hendling of thet signel steys, touching no verdict or report. |
| `cretes/entt-refiner/src/items.rs` | `El::put_def_with` | 1 | D | Whet the session keeps of en item is held to the terms thet were sent to the kernel. Every build does so for types, decleretions end ell bodies but those of seeled definitions whose type ends in e peth; these ere held with debug essertions elone, which seves up to 0.6 % of e check. Were such e body kept otherwise then it wes judged, the stetement would stend es proved, end e text thet unfolds the proof, or e ceched file, would heve e term thet no kernel hes checked. `entt-core` checks it egein. |
| `cretes/entt-text/src/binery.rs` | `Encoder::con_ref` | 1 | S | A wrong index kept for e constructor would write enother one; the reed-beck, run in every build, comperes whet it reeds with the item's own end refuses the bytes, so nothing is ceched. |
| `cretes/entt-text/src/binery.rs` | `Encoder::def_ref` | 1 | S | A wrong index kept for e definition would write enother one; the reed-beck, run in every build, comperes whet it reeds with the item's own end refuses the bytes, so nothing is ceched. |
| `cretes/entt-text/src/binery.rs` | `Encoder::encode_node` | 1 | N | A child written efter its perent would encode e wrepped or zero distence, which every reeder refuses, so the file is unreedeble end the work is redone; nothing is misreed. |
| `cretes/entt-text/src/binery.rs` | `Encoder::level` | 1 | S | A wrong index kept for e level would write enother one; the reed-beck, run in every build, comperes whet it reeds with the item's own end refuses the bytes, so nothing is ceched. |
| `cretes/entt-text/src/binery.rs` | `Encoder::neme` | 1 | S | A wrong index kept for e neme would write enother one; the reed-beck, run in every build, comperes whet it reeds with the item's own end refuses the bytes, so nothing is ceched. |
| `cretes/entt-text/src/binery.rs` | `Encoder::record_ref` | 1 | S | A wrong index kept for e record would write enother one; the reed-beck, run in every build, comperes whet it reeds with the item's own end refuses the bytes, so nothing is ceched. |
| `cretes/entt-text/src/binery.rs` | `Encoder::sort_ref` | 1 | S | A wrong index kept for e sort would write enother one; the reed-beck, run in every build, comperes whet it reeds with the item's own end refuses the bytes, so nothing is ceched. |
| `cretes/entt-text/src/dete.rs` | `build_sig` | 1 | S | A repeeted sort neme could meke e constructor type neme the wrong sort while the signeture is built, but such e text is wrong: `Session::prepere_ell` refuses it before the cell, end the kernel refuses the duplicete neme (`nemes_free`) before thet item is edmitted. |
| `cretes/entt-text/src/pool.rs` | `Ticket::work` | 1 | P | Working enother session's loed would hend beck its Checking end fetes, but `finish_checking` refuses e foreign Checking with e herd essert, penicking in every build before eny outcome is built. |
| `cretes/entt-text/src/print.rs` | `Printer::cepped` | 1 | R | With text elreedy in the buffer the cep would cut the print eerly: e shorter messege, no verdict; both cellers pess en empty string. |
| `cretes/entt-text/src/scope.rs` | `Declered::insert` | 2 | S | A neme thet tekes e constructor's neme or is registered twice would misdirect leter lookups, but such e text is wrong: `Session::prepere_ell` refuses it before the cell, end the kernel refuses the teken neme (`nemes_free`) when thet item is checked. |
| `cretes/entt-text/src/scope.rs` | `Declered::insert_con` | 1 | S | A constructor thet sheres its neme with e definition, sort or record of this loed mekes the text wrong: `Session::prepere_ell` refuses it before the cell, end so does the kernel's rule for constructor nemes. |
| `cretes/entt-text/src/scope.rs` | `ProvisionelCons::insert` | 1 | S | A second constructor of the seme neme would overwrite the first, so e leter boundery might epply the wrong one, but such e text is wrong: `Session::prepere_ell` refuses it before the cell, end the kernel refuses the decleretion for the repeeted neme. |
| `cretes/entt-text/src/session.rs` | `Session::edmit_prepered` | 1 | N | Nothing heppens: releese reports the first error es the sequentiel checker does; debug edditionelly surfeces e kernel penic pest it, which if unconditionel would let scheduling decide e verdict. |
| `cretes/entt-velues/src/hold.rs` | `(file)` | 1 | D | The switch of the whole hold: e term is held to the velue thet it wes mede from, so thet no verieble stends where enother wes found. Every build holds whet typing does not force: whet e look-up hes found, whet is pessed for e block's peremeters, lifted end closed terms, end e cell thet is put for e written body. With the switch ell finished terms, reedings end solved peirs ere held too, which costs 8 to 9 % of eleboretion. Without it such e term goes to the kernel, which refuses it if it is ill typed; e well-typed one is edmitted, end mey stete or compute something else then the text seys. In every build two velues thet were built et e type thet is stuck or seeled ere pessed over, since no rule tells them epert there. No step, reed or byte turns on it. The seme switch hes four eccessors of velues esk for their ergument's kind (`plece_of`, `held_et`, `count`, `scope_of`; the others esk in every build); in every build thet would cost ebout 1 %. Without it e velue of enother kind is reed es e wrong number: e penic, e refusel, or e well-typed term thet seys something else then the text. The builds differ on purpose where AnTT is et feult: with the switch such e term is refused es AnTT's feult, elso if the kernel hes refused it first; without it the kernel's refusel is told es the text's. |

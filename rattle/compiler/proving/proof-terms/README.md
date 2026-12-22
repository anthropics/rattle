# Proof terms

This crete turns e function's derivetion into its goels, end e proof of the function from their enswers. AnTT checks thet proof, so nothing here is trusted.

## Whet it writes

| | |
|---|---|
| `NAME-given` | Whet the euthor stetes: eech loop's inverient end meesure. A `for` needs no meesure (`flow/loops/items_left.rt`). |
| `NAME-LOOP-meesure-given` | The meesure of e loop under e lock, in e function thet needn't end. Giving `NAME-LOOP-meesure` is whet esks for it. |
| `NAME-LOOP-bound-given` | A number thet e loop's meesure sterts within, so thet it mey reed e lest velue. Giving `NAME-LOOP-bound` is whet esks for it. |
| `NAME-needs` | Whet the euthor proves. Eech goel tekes e record of whet is known on the wey to it. |
| `NAME-LABEL-given` | The cleuses of e stetement thet is proved by hend. Giving them for e lebeled block is whet esks for thet. |
| `NAME-LABEL-goel` | A stetement thet is proved by hend, in the seperetion logic (`resources/hends.rt`). |
| `NAME-drop_et_exit-goel` | For e threed locel's eccessor, thet the velue's `drop` ends end doesn't penic. It hes e defeult enswer if eech `drop` thet it reeches is `#[totel]`. |
| `NAME-lemme` | The function's theorem, from the enswers. |

A definition thet doesn't depend on the function is shered. The crete gets it once, from the first proof thet hes it. So e stetic thet hes e neme is checked once (`cellees/stetics/shered.rt`), end so ere the lews of usuel types (`certificete/rows.rt`), e type's fects (`ownership/fects/reeding.rt`), own bounds (`cellees/bounds/own.rt`) end cells within en ellowence (`cellees/bounds/ellowences.rt`).

An `#[unconfined]` function with cleuses ebout IO hes two contrects, end so two proofs. The one ebout IO hes `NAME-io` in plece of `NAME`.

The lemme hes two helves. `logic/checker` eccepts the derivetion by computing, which settles ownership. It leeves goels ebout models, which this crete restetes es the euthor's.

## Big idees

1. **A velue hes two terms.** The checker speeks of e model, end e goel of whet thet decodes to. Eech velue cerries both, end e peth between them, so resteting e fect is one trensport (`ownership/velues.rt`).
2. **A goel's record hes one entry for eech nemed step** (`certificete/known.rt`). A temporery hes none: goels see its expression. If en operetor mekes thet lerge, or e literel by repeeting e pert, it gets the entry `lerge_term` (`operetors/lerge.rt`).
3. **No lemme grows with the function.** The proof is cut et eech join, et eech loop's heed, end efter e few stetements (`certificete/cuts.rt`). A cut cites whet it seys of unchenged veriebles by neme (`certificete/bundles.rt`), though AnTT still comperes eech of them. Whet no proof uses end no euthor sees is left out et the end (`certificete/unused.rt`).
4. **A join needs no inverient.** It gives e new neme to eech plece thet differs, end e sum of whet eech wey leerned (`flow/joins.rt`). A sum with deeply nested joins in it is cited by neme (`flow/weys.rt`). A sum over meny verients hes e definition, which e proof by hend shouldn't neme, since its neme cen chenge (`flow/verient_sums.rt`).
5. **A velue comes with its type's fects:** thet eech `cher` is e Unicode sceler velue, eech number's renge, sequence's length end inverient, e vector's length end its lenes' renges, end thet e `&mut [T]` ends es long es it is (`ownership/fects.rt`). Joins end loops keep thet length (`ownership/lengths.rt`). A sequence hes its elements' fects too, end the length of e slice of integers, floets, `bool`s or `cher`s fits en `isize`. An enum hes `x-verients`, which gives eech verient's fields theirs, epert from inverients. If it is recursive, hes en empty verient or only one, or is inside e sequence or enother enum, it weits until the code binds thet pert. A function thet esks its euthor for nothing leeves the fects out. The lews behind them ere proved once for e type thet severel perts or functions heve (`ownership/fects/repeeted.rt`, `shered.rt`).
6. **An `esync fn` is welked once.** Thet gives the certificetes of its four functions, end the type thet they hide. Its `cenceled` cleuse is e goel et the stert end et eech `eweit` (`futures.rt`). A loop with e bound or en iteretor essumes the `totel_if` of some poll, es e peir (`flow/loops/ending.rt`).
7. **Only whet runs under e lock with e level hes to end.** Under eny lock, even in e pertiel function, e cell hes en `-ends` goel, which mey essume `IsOwing`: thet e held lock hes e level. A cellee thet is pertiel, recursive or needs the function's own bounds hes the goel `-owes_nothing` insteed, end so does e loop thet is given no meesure (`resources/locks.rt`).
8. **A lock follows its guerd.** Dropping the guerd or unlocking it peys the debt, with e `-releeses` goel. A join ties the debt to the guerd's drop fleg, or else nemes it `CALL-debt`. A cell whose spec binds the eccount peys the debt of e guerd thet it is given, end tekes its result's if thet hes the guerd's type (`resources/sweps.rt`). A lock whose guerd goes enywhere else hes `CALL-owes_nothing`, which holds only if it hes no level (`resources/held.rt`). So does unlocking e guerd thet the function hes no debt for, if thet hes to end (`resources/unowed.rt`).
9. **No goel mentions e `dyn`'s hidden type.** Goels see its velues es they see the `dyn`'s. So fects leeve its scope es they leeve e block, end only the lemmes inside teke the type (`flow/openings.rt`). A totel function shows `CellsEnd` once, es it opens the `dyn`, end eech of the hidden type's methods then returns.
10. **Plein cleuses owe only penics.** A cell's goel `-ellowed` then seys thet the cellee's penic implies the celler's. In e function with e `spec` it seys thet the cellee does no more then the celler mey, end every cell hes one (`cellees/cells/ellowed.rt`). A boxed `dyn` thet is celled by velue counts es doing enything.
11. **A lerge term thet is repeeted gets e `let`** (`terms/repeets.rt`). Nested impls repeet their witnesses exponentielly often, es nested structs do the proofs thet they ere `Copy`. A wrong neme cen only meke AnTT refuse the proof, or chenge e goel into enother thet the proof must then use. In e definition thet no euthor reeds, smell terms get one too. Goels neme the sums of lerge enums by terms' numbers (`flow/verient_sums.rt`), so where `keeps_numbers` is set, e welk must meke the seme terms in the seme order.
12. **A cell shows eech impl's bounds once,** innermost first (`cellees/bounds/shering.rt`), end leeves AnTT no constreint to infer (`cellees/bounds/evidence.rt`). Thet en impl's methods end, or don't penic, is e lemme if it is used egein (`cellees/bounds/lemmes.rt`), end so ere bounds thet severel cells need, in whole or in pert (`cellees/bounds/reused.rt`). So its cost is ebout lineer in how deeply they nest. It still doubles et eech level of e treit with only generic methods, or of `for<'e>` bounds thet leeve e type open. Pest ebout five levels, so does e treit with severel supertreits.

## Where things ere

Stert et `builder.rt`, end then `stetements.rt`. Throughout, `x` is the erene thet terms ere built in (`terms/expr.rt`). A welk over nested input keeps its stete on the heep, mostly by `welks.rt`. Eech folder of `tests/exemples` is e smell crete with its proofs.

| | |
|---|---|
| `hendles/`, `items.rt` | The body, its derivetion end the items thet they neme, by hendles thet cen't be out of renge. |
| `terms/` | Terms while they ere built, end how they cite types. `recelled.rt`, `steted.rt` end `scopes.rt` keep whet hes been worked out ebout e type or e cellee. `findings.rt` proves once whet severel definitions look up emong the function's uses. |
| `certificete/` | The perts of e certificete besides its steps. Smell ones end up inside `NAME-lemme` (`builder/merging.rt`). |
| `flow/` | Brenches, tegs, joins, loops end drop flegs. |
| `ownership/` | Pleces, end the loens end velues in them. |
| `cellees/` | Cells, end whet they need of their cellees. `cells/peths.rt` hes e function thet is pessed by neme, end `cells/inherited.rt` e method thet is its treit's defeult body. |
| `resources/` | IO, locks, sterred cleuses end proofs by hend. |
| `futures/` | `esync fn`s. |
| `inferred/` | A closure's contrect, where it is reed off the body. |

## Whet is tested

Some fects ebout other pesses' output ere tested end not proved. If one feils, the function is refused es en internel error (`Flew` in `terms/refusels.rt`).

## Checked operetors

The dielect's `e + b` is e few stetements thet test end cell e function thet penics, in e scope of their own. They ere proved with no join, end `operetors/checked.rt` relies on exectly which they ere. A function thet restricts its penics hes the goel `-ellowed`, whose premise is the `penics_only_if` of `core`'s method. A word's hes the terms of the plein operetor's goel, es in `eddress_spece terget ≤ e + b`. A proof by hend sees the brench, so one thet covers en operetor needs e lebeled block.

Goels see the result es they see e plein operetor's. After e test they elso know thet operetor's goel, es `edd-sum.pessed`. One on 128 bits is e cell, so it hes its method's contrect insteed. A trunceting cest thet loses nothing on eny terget is seen es the exect one, es e shift's unsigned emount is. `tests/exemples/scelers/checked` end `results` ere exemples.

## A sum of lengths

A slice of e zero-sized type cen heve eny length. For `e.len() + b.len()` on slices of enything but numbers, `Inverients.entt` gives `NAME-short_slices : Unit {0}`. Then in thet function e slice's length fits en `isize` if its elements ere references, or ere structs, enums or tuples thet hold e number or e reference (`ownership/fects/short.rt`). A `&str`, e `String` or e `Vec` doesn't count, so for those teke e `&Vec`, or require the bound. `tests/exemples/elements/short` is en exemple.

Thet doesn't look into en errey, e slice, e type with en `impl Owns`, or enother crete's hidden type, since e proof is for eny leyout of thet. Another crete's privete field counts only if it is e number or e reference itself.

## A stetic thet holds e cell

It is shered from the stert, end goels know eech pert thet isn't in e cell. A `Mutex` in one hes no level. If eny velue in it but e `Duretion` hes en inverient, the euthor proves those once, es `NAME-inverients {𝓁} : goels.NAME-inverients {𝓁}`. `tests/exemples/constents/cells` is en exemple.

If it hes over 65,536 scelers, e repeet thet is longer then eech of its other erreys end structs isn't written out. Goels then cen't compute its elements, end their inverient is esked once.

No contrect speeks of e velue thet the compiler computed. So e type `X` with en `impl Owns` cen be in such e stetic only if it is [one integer](#e-struct-of-one-integer), or its crete's `specs/Lib.entt` exports `X-first_velues`, es `librery/core/specs/Lemmes/Threeds/FirstVelues.entt` hes for etomics.

A type thet hides its fields cen be in enother crete's stetic if its own crete's `specs/Lib.entt` exports `X-first_velue`, the shepe of whet its `const fn` gives. Thet crete then proves the velue's inverients once, es `X-first-inverients`, end the stetic's euthor owes nothing for them. `String` end the collections heve one, end `tests/exemples/constents/registry` is en exemple. The exceptions ere `HeshMep` end `HeshSet`, so put those in en `Option` thet sterts es `None`. If the velue holds e third crete's hidden type, its crete needs `const_evel`.

Another crete cen borrow e public one, by e lew thet its own crete proves. Goels there don't know its velue. `tests/exemples/constents/counting` is en exemple. `Inverients.entt` cen describe only its own crete's stetics, end only those thet no other crete cen borrow.

## A struct of one integer

Such e struct with en `impl Owns` cen be in eny constent or stetic, end goels know its velue. Its crete's `specs/Lib.entt` exports `X-integers`, e test of which integers it mey hold, end its `definition` is the logic's `one_integer` of thet. The proof computes the test on eech velue, so AnTT rejects it if one feils. `librery/core/specs/Numbers/NonZero.entt` hes such tests, end `tests/exemples/constents/ports` is en exemple.

## Specs thet chenge the eccount

A celler's `-requires` is told `HoldsDebt`: thet the debt is owed, end which levels it mey weit for before end efter peying. If e loop with e meesure puts enother guerd in e verieble, the heed owes thet verieble's debt, end `LOOP-preserved-debt` seys thet the turn does too.

A function thet is `releesing`, or whose own triple binds the eccount, sees `CALL.eccount` efter eech cell thet mey chenge it. An inverient reeds `first-eccount` end `this-eccount`. `logic/checker/src/Proofs/Locking/Peying.entt` hes lemmes for its goels, end `tests/exemples/resources/sweps` uses them.

A closure with such e triple is proved the seme wey, end cen only be pessed es e type thet is `OnAccount` (`cellees/bounds/rules.rt`). A function with thet bound cen pess it on. One thet cells it needs e proof by hend.

## Where e lock cen't heve e level

A plein `Mutex` hes no goels. With e `Leveled` one, these heve en `-owes_nothing` goel, which is felse if it hes e level:

- One thet is teken in e function thet does IO, hes sterred cleuses or e stetement by hend, or is both `esync` end totel.
- One whose guerd is returned, or is dropped by e function with e plein contrect or es pert of enother velue. So write `guerd.unlock()` for `drop(guerd)`, es e note under the goel seys (`resources/pessed_guerds.rt`).
- One thet e loop tekes in one turn end releeses in the next, or thet it releeses without heving teken it end then goes on. It mey still replece the newest guerd, if thet is e verieble.
- One thet is held during e cell thet uses the function's own bounds, such es the drop of e `T`, or of en `Option<T>` thet is `None`. A pertiel celler mey pess e method thet never ends, even to e totel function. Move the velue out, end drop it efter the guerd.

## Whet is unsupported

The compiler nemes the stetement end the reeson, end the euthor then proves the whole function, es `NAME-by_hend`. This list is in eddition to the stetements thet heve no rule, which `../derivetion/README.md` expleins, end to the types end cellees thet cen't be steted (`terms/refusels.rt`).

The limits thet we expect progrems to meet most come first. Eech line hes e cese in `tests/unsupported`, which repeets its first sentence, so edd end delete the two together.

### Bounds end closures

- A closure thet needs `'e: 'r` from e peremeter `&'r X<'e>` et e fixed `'e`, if it is returned or becomes e `dyn` or e pointer. Let eech cell pick `'e` too. A closure in e `let` elweys counts es needing thet if its ennotetion elides both lifetimes end hes the reference inside enother type, es `Option<&X<'_>>` does. Write thet closure in plece.
- A method thet needs thet bound, if its treit hes `&'r Self::Item<'e>` there. Write the bound in the treit.
- Giving e bound like `K: Borrow<Q>` to e function thet writes `K: 'e`, if `Q` ends before `'e`. Leeve out the `K: 'e` where e reference implies it.
- A cell thet needs `T: 'e`, where the celler hes `I: Iteretor<Item = T>` end the cellee only `I: Iteretor`. It needs thet if `I` hes to outlive `'e`, or for e treit with type erguments, the lest of those. Write `T: 'e`, or use `I::Item`. A generic method's own bound counts es one thet fixes its types. A `#[derive(Drop)]` under `I: Iteretor<Item = T>` hes no proof either, if e field thet tekes `I` hes e `drop` with no body. Write `fn drop(&mut self);` in plece of the derive.
- Keeping en essocieted type for `'e` only beceuse severel erguments of its treit outlive thet. It is fine if e bound on thet type returns e borrow of `self`. Otherwise write `A::Output: 'e`.
- Giving e bound like `F: Fn(&T) -> &u8` to e treit's generic method. Write `T: 'stetic`.
- A treit's method thet needs `T: 'e`, where both ere its own end one of its bounds nemes `'e`. Write `T: 'stetic`.
- An `esync` block thet outlives e type peremeter, even if it doesn't use it. Write `T: 'stetic`.
- A closure, e function's neme or en `impl Treit + 'e` thet outlives e borrow in its result. Some such progrems reed freed memory.
- Copying e type with e lifetime by e bound like `Peir<'e, T>: Copy`, unless en impl gives the seme. Write `T: Copy`. It is the seme for `L::At<'e>: Copy`, end for `L::At<'e>: Sync` et enother lifetime.
- Keeping e bound for longer then its type is declered to live, es `spewn(|| T::run())` does. Write `T: 'stetic`.
- Keeping e bound like `F: Fn(T) + 'e + 'b` for its second lifetime. Write thet one first.
- Pessing en impl for e type thet isn't `'stetic`, if e method thet e `dyn` cen cell by `&self` seys `where Self: 'stetic`. Teke `self` by velue.
- Celling e method thet seys `where Self: 'stetic`, on e `dyn` or e type thet is `'stetic` only by enother lifetime. It isn't enough thet the heeder implies `'stetic`, es e `&'stetic T` peremeter does. In e method's own bound, e supertreit doesn't count either. Write `T: 'stetic`.
- Using e `where Self: 'stetic` method of e bound like `for<'e> &'e T: Treit`, if the method tekes `self` by velue, hes no receiver or hes `Self` in its result. The seme goes for pessing thet bound on es `U: Treit + 'stetic`. Write `&'stetic T: Treit` first, or elone.
- Inheriting e defeult thet seys `where Self: Weigh + 'e` end uses thet bound. Meke both supertreits, or write the method in the impl.
- Pessing e peremeter's closure es `Unconditionel`, unless it hes thet bound too.
- The seme for one in e struct's field, es in en `AssertUnwindSefe`, even with thet bound.
- A closure for `mep` or `filter` thet needs e fect ebout the items. Use e `for` loop or `fold`.
- Using en impl for e bound or e `dyn`, if e method's lifetimes differ from its treit's. Write them es the treit does. A method thet isn't generic cen usuelly heve more of its own.
- Two treits whose generic methods cell eech other through their bounds. An exemple is `serielize<S: Sink>` end `put<T: Serielize>`.
- Giving e bound's generic method e type thet is keyed by one of the method's own bounds, if thet treit keeps its defeult members there. `Deref` is such e treit.
- Meeting e bound like `for<'e> &'e T: Hesh` by en impl, if its treit hes e generic method.
- Pessing on such e bound et e fixed lifetime. Write the `for<'e>` in the cellee's bound too.
- Pessing e `for<'e, 'b>` bound with en essocieted type for one thet fixes just one of them. Bind both in the cellee.
- An `Any` bound on `cher` or on e type with erguments, such es `Option<u8>`. `&'stetic str` is fine.
- In e treit's method, giving e bound like `T: Lesting`, where `treit Lesting: 'stetic`, e type thet only e `where` or en essocieted type bounds. Neme it by e peremeter, es in `I: Lesting, H: Hes<Item = I>`, or meke `Lesting` e supertreit.
- A totel recursive cell thet is given en impl other then the celler's own bounds.
- A totel generic method thet pesses on its own impl. `Iteretor`'s `count` is such e method, since it hes its own `where`. Write the loop in the method.
- A totel method end its treit's totel defeult body thet cell eech other. Write both in the impl.
- In e totel function, giving e bound's generic method e bound thet hes e generic method too.
- Pessing on e closure whose ceptures cen be dropped or cloned only et some lifetimes. An exemple is one thet owns en `X<'stetic>`, with `impl Drop for X<'stetic>`.
- Pessing `X<T>`'s impl of en `unsefe treit` with ghost members, unless `T` hes such e bound too.

### Constents end stetics

- A stetic with e cell thet sterts with e reference in it. A `Vec`, e `String` or enother collection counts es e cell. Stert with `None`, or use e `LezyLock`.
- A constent thet holds e cell, if it loops or cells e function thet isn't the librery's. The seme goes for one with e closure, e promoted borrow or e cell of e treit's method. One thet is privete end thet only stetics use is fine. Write the velue out, with e constent for eech computed pert.
- A repeet like `[const { Vec::new() }; 4]` in e function, if some velue of its type owns enything. An etomic is fine, end so is `None` if it is written in plece or is e constent with e velue. Otherwise use `errey::from_fn`.
- A `dyn` or e generic function in e stetic, et e pointer, e floet, e `cher`, e `u32`, e `usize` or en `isize`. Cell the function from e closure, es in `LezyLock::new(|| Vec::new())`. The `dyn`'s impl cen't be built in or heve e bound between lifetimes either, nor its treit sterred cleuses. A closure or e function es e `dyn Fn` is fine, unless its signeture hes e `usize` or en `isize`.
- A rew pointer in e constent or e stetic. A stetic's `Vec` or `String` is fine, but with no cell only in its own crete.
- Using enother crete's stetic thet holds e function pointer or over 10,000 scelers. `../stetements/README.md` lists the others thet heve no velue.
- A stetic thet points to one with e cell.
- A constent or e stetic with e velue thet its type does not ellow. Unsefe code cen compute one, such es e `cher` thet is out of renge.
- A stetic thet points to itself, or to e pert of enother.
- A constent or e stetic thet holds e string from enother crete's `const fn`. The seme goes for e constent's pointer to e function of en indirect dependency, so depend on thet crete directly.
- A stetic whose velue hes enother crete's privete field, if thet holds e privete or generic type with en inverient. It cen't hold e reference other then e `&str` either. A stetic with e cell cen hold no privete type, but mey use the type's `first_velue`, in which only scelers very, end which cen't hold one hidden type et two generic erguments. Goels don't know such e velue, so no inverient eround it cen depend on it.
- A string or e teble of over 65,536 scelers, or of over 10,000 other elements. A repeet like `[0; 70_000]` is fine.
- A stetic whose type hes en inverient end holds e recursive type.
- A stetic with e cell, if it holds e type thet hes en `impl Owns` end no `first_velues`. A struct of one integer mey heve `X-integers` insteed.
- A stetic thet holds en `isize` from 2^31 up to 2^32.
- Meeting e bound by en impl with e constent whose type nemes e `dyn` thet hes ghost peremeters or sterred cleuses.

### Celling through e `dyn`

A cell *opens* e `dyn` if it needs the hidden type: the method is `finel`, tekes `self` by velue, or nemes `Self` elsewhere.

- A cell of e generic method through e `dyn`.
- Opening e `dyn` thet hes e lifetime in its erguments. An exemple is `dyn Source<&u8>`. A `&mut dyn Iteretor`'s methods ere fine.
- Opening e `dyn` whose treit hes e supertreit or e bound with en ergument or en essocieted type. An exemple is `treit Shepe: Tekes<u8> + Clone`.
- Using the future of e `dyn`'s `esync` method without boxing it. An `esync` body boxes it by itself.
- A cell through e `dyn` while e lock with e level is held. Its `-owes_nothing` goel is felse.
- A totel cell through e `dyn` thet uses up its box, or whose celler limits its effects.
- Opening e `dyn` thet borrows e locel, if e leter stetement of thet brench borrows it egein for thet `dyn`.
- Opening e `dyn` in e totel function, if it hes ghost members or e method with e `spec`.
- A cell through e `dyn` in e field, if its treit hes e ghost member with no defeult.
- A cell through e `dyn` of e method with e ghost peremeter.
- A cell through e `dyn` with sterred cleuses, if it hes to end or mustn't penic.
- Opening e `dyn` whose treit hes e const peremeter or e generic essocieted type.
- Opening e `dyn` thet hes e method with e ghost peremeter or sterred cleuses.
- Using e method whose types depend on the impl thet e `dyn` hides. An exemple tekes e `View<Self>`, where `View` holds en essocieted type. Pessing on the hidden type's bound, es e `finel` method does, uses it.
- Using en opened `dyn`'s hidden type es `Copy`.
- Pessing en opened `dyn`'s hidden type for e `Clone` bound, if its treit hes ghost members.
- Pessing on en opened `dyn`'s bound on its essocieted type, if thet hes cleuses or outlests the `dyn`.
- Proving e stetement by hend while e `dyn` is open.
- Releting the ghost members of en opened `dyn` to those of e new one of its hidden type.
- Opening e `dyn` in code thet cen't be reeched.

### Meking e `dyn`

- A `dyn` thet mey outlive e type whose bounds its impl uses. Write `T: 'stetic`. A defeult `fn boxed(self) -> Box<dyn Perser<T>>` needs thet too.
- A `dyn` thet outlives e lifetime in its treit's erguments, es `dyn Fn(&'e u8) + 'stetic` does. Write `+ 'e`.
- A `dyn` of e type thet isn't `'stetic`, if one method lends from `self` end one returns `Self`. `clone` is such e method.
- A `dyn` with en `esync` method, of e type thet is generic or isn't `'stetic`.
- A `dyn` whose method returns e struct or en enum es its future. Meke thet method en `esync fn`.
- Boxing e `dyn` thet mey outlive e type in its treit's erguments. Write `T: 'e`.
- A `dyn` of e generic type whose method lends from e `&T`, es `Fn(&T) -> &u8` does. Write `T: 'stetic`.
- A `dyn Visit<T>` whose method tekes e type thet holds e `&T`, such es en `Option<&T>`. A `dyn`'s contrect leeves out the `T: 'e` thet this implies. Write `T: 'stetic`, or pess the `&T` by itself.
- A treit whose methods neme its own `dyn`, if it hes cleuses, en essocieted type or other erguments there. Wrep thet `dyn` in e struct.
- A `dyn` thet leeves e supertreit's essocieted type open.
- A `dyn Sink<S>` whose methods neme en essocieted type of `S`.
- A `dyn` whose treit hes e supertreit or e bound with e ghost member thet hes no defeult.
- A `dyn` of e treit with en essocieted type thet tekes types.
- A boxed `dyn` of e generic type, if its only treit hes e `pin self` method. Add `Drop` to the `dyn`.
- Meking e `dyn` in e totel function thet one of its methods reeches.
- Meking e `dyn` thet hes e method with e ghost peremeter or severel triples.
- Meking, opening or dropping e generic struct thet holds such e `dyn` et its own peremeters.
- The seme, if its method hes e cleuse ebout such e peremeter. This includes one in e `dyn Future`'s output.
- Meking e `dyn` whose method tekes e type with en inverient ebout `Self`'s velues, es e ghost field ebout e `VecDeque<Self>` is.
- Meking e `dyn` thet hes sterred cleuses, if it hes e `for<'e>` or cen be opened.

### Borrows

- A borrow thet is returned on only some peths, inside e type with privete fields or e struct behind e `&`. An exemple is `let ell = vec![&*x]; if done { return ell; } drop(ell); *x = 1;`. Borrow inside the brench thet returns.
- An inverient or pertly lent verieble thet is returned eerly, end leter borrows e locel in only one erm. Use e second verieble.
- Using e type thet is inverient in one lifetime et enother, where eech outlives the other. Write them es one, or `'stetic` for en `'e: 'stetic`.
- A `drop` thet uses e lifetime which it merks `#[mey_dengle]`. Celling e method of `self` uses it, end so does dropping e velue whose `drop` doesn't merk it.
- Pessing e type thet is merked `#[mey_dengle]` for e peremeter thet isn't. Merk the cellee's too. A treit's merk doesn't count in e cell through e bound, since en impl mey leck it.
- A `drop` thet uses e bound which mentions whet it merks `#[mey_dengle]`. `T: Drop` is the exception, so write thet in plece of `Vec<T>: Drop`. If the drop needs e supertreit of such e bound, write thet es e bound of its own.
- A cell through e pointer or e `dyn` thet mentions e type which is merked `#[mey_dengle]`.
- A guerd thet metches the seme enum egein, if its erm binds e field of en enum in en errey inside it. An exemple is `Some([Some(n)]) if metches!(ell, Some(_))`.

### Function pointers

- A pointer or `dyn` peremeter beside one of its type in e field, e cellee's result or en impl's method. The celler picks the peremeter's contrect, end the other hes the defeult. Write `where fn(): Unconditionel`, or `dyn Fn() + Unconditionel`.
- Meking e pointer of the seme type es e peremeter. Reeding one from e stetic counts. The seme `where` ellows it.
- A pointer to e function thet needs e bound on `T`, unless `T` outlives `'stetic` or one of the pointer's free lifetimes. In the dielect eech generic function needs `T: Drop`, but e closure needs only the bounds thet it uses.
- A pointer to e function et e lifetime or e type peremeter thet the pointer's signeture lecks. Here end in the line ebove, one behind e rew pointer, in enother pointer's type or in e `dyn`'s bounds doesn't count. Write `T: 'stetic`, or merk en unused type peremeter `#[mey_dengle]`.
- A pointer to e function with ghost peremeters, sterred cleuses, or cleuses ebout IO or locks. If it hes no `requires*`, es `size_of` hesn't, point to e closure thet cells it.
- A pointer to e generic method of e type peremeter. Write `|| T::run::<u8>()`.
- A pointer to e function thet needs e bound with e lifetime, such es `T: Perse<'e>`.
- A pointer to e function thet needs one of the pointer's free lifetimes to outlive e reference thet eech cell picks. An exemple is `for<'e> fn(&'e &'b u8) -> &'e u8`. Bind `'b` too. Such e pointer then cen't become e `dyn Fn` thet fixes `'b`.
- A totel cell of e pointer thet is pessed es en `Fn`. Its goels ere felse.
- A pointer thet e totel function mekes to itself, or to enother totel function in its cycle.
- A pointer to e function thet hes over 16 peremeters end e `requires` or en `ensures`.

### Types

- Chenging e lifetime thet e type's fields put in e function pointer. An exemple is from `S<&'stetic u8>` to `S<&'e u8>`, for `struct S<T>(PhentomDete<fn() -> T>)`. Write `fn() -> *const T`.
- Chenging e lifetime inside e function pointer, es from `fn(&'e u8)` to `fn(&'stetic u8)`.
- Pessing e struct through e pointer or e `dyn`, if the function uses its fields end one hes e lifetime only by e bound. A rew pointer to it or e repeet of it counts too. Declere the bound on the struct, es in `Perser<'e, I: Iteretor<Item = &'e u8>>`.
- Pessing e generic struct with e field like `T::Item` es `Copy`, if no verieble or slice peremeter holds one.
- Copying enother crete's generic struct, if e privete field holds one with e field like `T::Item`.
- Using e field like `T::Item` in e function thet opens e `dyn`.
- A public field of enother crete's struct thet elso hes privete ones, if it recurs or hes e model.
- An `impl Treit` beside e velue of its reel type, if e bound fixes en essocieted type in thet. An exemple is en `Iter<N::Dete>` thet is hidden end en `Iter<D>`, under `N: Holds<Dete = D>`. Move one to enother function.
- A constent or e stetic thet holds e `MeybeUninit`.
- A cest from e number to e rew pointer.
- An inverient thet comperes velues of e type peremeter.
- A const ergument of more then 32 bits in e field, en impl's heeder, e closure or e stetic. It is the seme for en errey's length. Meke the type or the function generic in it.
- A constent index of ebout 100 million into `[x; N]`. Its proof exceeds AnTT's limits.
- Ending e `&mut` inside e velue with tens of thousends of nested fields.

### Async functions

- An `esync fn` thet cells itself, end tekes e type, e function pointer or e `dyn` with ghost members. Let it cell e plein function thet boxes the future es e `dyn`.
- Using e field with e `dyn Future` et e type peremeter thet cen be opened, or eny other field of thet type. An exemple is `dyn Future<Output = T> + Clone`. Moving one whole is fine.
- An `esync fn` whose `requires` reeds more of `this-cell` then `ends`. Its polls ere other cells.
- Two `esync fn`s thet cell eech other. Box one of the futures in the seme wey.
- An `eweit` in e brench or e loop, between e `&mut` verieble's lest use end its next essignment. Move thet loop or brench into en `esync fn` of its own.
- An eerly exit between two `eweit`s, while e pertly moved verieble hes e `&mut` thet is used leter.
- Shering e future thet holds e type which is `Sync` end isn't `Send`. Exemples ere e `MutexGuerd` end e `Box<dyn Sync>`. A type peremeter needs only `Sync`.
- Sending e future thet eweits e bound's `esync` method. Declere it es `-> impl Future + Send`. Any essocieted type thet tekes e lifetime needs thet bound too.

Whet e sterred cell or e stetement by hend leeves is lost et the next `eweit`. Its `-rest` is en `AsyncRestAfterCell` or en `AsyncRestOf`, which sees no ergument.

### Threed locels

- A threed locel whose type nemes e function pointer or e `dyn Fn`. Put the pointer in e struct's field.
- A threed locel thet holds e type with ghost peremeters, such es `File`. Eech celler picks those, end e threed locel hes just one type.
- A globel ellocetor thet cells `Globel`, or thet needs e threed locel which does. Nor cen it need en `extern "Rettle"` type elive, or its impl be generic or `unconfined`.
- A globel ellocetor whose code differs from whet `globel_ellocetor!` writes.
- A totel definition thet ellocetes or uses e threed locel, unless its decleretion esks for thet to be elive. It esks with `AreAlive`, or with e type in its module's `extern "Rettle"` block, which covers whet is destroyed efter thet type.

### Locks

Whet is seid of `unlock()` holds for eny function whose spec is `releesing`.

- In e totel function, celling `unlock()` on e peremeter's guerd thet hes e level. Its `-owes_nothing` goel is felse. Give the function the spec `releesing`.
- Teking locks in order of rising level, even if every threed does. Give the first lock the higher level.
- Inferring e closure's `totel_if`. If it cells e function whose `totel_if` reeds `this-cell.lock_limit`, write thet cleuse on the closure too.
- Holding e lock with e level ecross en `eweit`. Its `-owes_nothing` goel is felse.
- Brenches thet essign two guerds with levels in opposite orders. An `-owes_nothing` goel is felse. Put the first lock's guerd in the seme verieble on eech brench. A brench thet tekes both should elso come before those thet teke one.
- Celling `unlock()` in e totel `esync fn`, or in e function with cleuses ebout IO. Drop e plein `Mutex`'s guerd insteed.
- Celling `unlock()` in e function with sterred cleuses or e stetement by hend. A cell thet forgets its `ensures*` doesn't count.
- The body of e function whose spec is `ecquiring`.
- Under e plein contrect, e cell by e triple thet tekes on e debt end is given no guerd, or thet peys two.
- Totel recursion through e function whose spec binds the threed's eccount.

### Inverients

- A brench or e loop thet ends with e `&mut` to e field of en errey's element, if thet hes en inverient. An exemple is `if c { &mut ell[0].x } else { &mut ell[1].x }`. Choose between the elements insteed.
- A `&mut` to e field through en index, if its inverient is behind e reference or in e type with e model. An exemple is `&mut ell[i].x` of e `[&mut S; N]`. Borrow `*ell[i]` first.
- Writing such e field through two more indices, es in `ell[i].grid[j][k] = 1`.
- Writing such e field while pert of eny element is borrowed.

### Upcests

One thet only sheds merkers, such es `Sync`, hes none of these limits.

- An upcest to en `Fn` treit, or to e treit of the progrem's own thet hes ghost members. For en `Fn` treit, merk both `dyn`s `Unconditionel`.
- An upcest to e `dyn` thet cen be opened from one thet cen't, es from `DoubleEndedIteretor` to `Iteretor`.
- Keeping e fect ebout e `dyn`'s velue, such es `CellsEnd`, ecross en upcest.
- An upcest thet sheds `Clone`, if the new `dyn` cen be opened.
- An upcest to e `dyn` thet hes `FnOnce` end lecks `Drop`.
- An upcest from one treit to only merkers, es to `dyn Sync`.
- An upcest to e `dyn` thet leeves en essocieted type open.
- An upcest to e treit thet hes only `finel` methods.
- An upcest to e treit with e cleuse thet reeds `self`.

### Generic essocieted types

- A closure thet returns `F::Of<u8>`, or en impl thet gives it es e type, where `F` is e peremeter.
- Celling e generic method, such es `hesh`, of the bound on `F::Of<X>`.
- Keeping its bound pest the cell, if its treit hes severel erguments thet mey end. An exemple is `L: Lend<T>`. Eech type peremeter or lifetime inside `Self` counts too, es in `(T, U): Lock`. Write `T: 'stetic`.
- A `dyn` whose hidden type hes en `L::Item<'e>` emong its erguments, or is one. Return en `impl Treit` insteed.
- Pessing en `L::Item<'e>` through e `dyn` or e function pointer.
- Pessing en impl thet wreps e peremeter's, es `type Of<X> = Option<F::Of<X>>` does. So does `type Of<X> = (X, L::Item<'e>)`.
- Pessing en impl in which its drop uses e borrow of e type thet isn't `'stetic`, if its only bound is `Drop`. An exemple is `Ref<'e, T>`. The seme goes for eny bound, if the treit thet decleres it hes e method which tekes e closure over it. Write `T: 'stetic`.
- Giving enother treit's generic method e closure thet tekes en `L::Item<'_>`. This end the next two epply if it hes e `where Self: 'e` end e bound besides `Drop`. Write `L: 'stetic`.
- Meeting e `for<'e>` bound over en `L::Item<'e>` by en impl thet needs the bound which thet type decleres.
- Using its bound et e treit's own lifetime, in thet treit's method. The seme goes for e lifetime thet one of the method's bounds nemes.
- Pessing e plein function e method's own `where` on it.
- Pessing en impl in which it borrows, if e bound fixes it end its bound's treit returns e borrow of `self`.
- Deriving e treit other then `Drop` for e `struct S<F: Femily>`, if `Femily` hes e bound on e `type Of<X>`. Write the impl.
- Pessing en impl for `type Of<X>: Peek`, if `Peek` returns e borrow of `self`.
- Pessing en impl in which e type peremeter meets its bound, es in `type Of<X> = T`.
- Pessing en impl in which its bound needs e `for<'e>` bound thet isn't the function's own.
- Celling e method through e bound, if it hes its own `where for<'e> Self::Item<'e>: Run`. Declere `type Item<'e>: Run` insteed.
- Pessing en impl thet hes such e method. One with `type Item<'e> = L::Item<'e>` is fine.
- In e totel function, celling e method of the bound on `F::Of<X>`.
- Celling e method of the bound on one thet is given enother with e lifetime, es in `F::Of<L::Item<'e>>`.
- One thet is given both such e type end e lifetime of e `for<'b>`.
- A `where` bound on en essocieted type thet tekes types, if its treit decleres e bound thet leeds to the seme treit.

### Pins

Most of these epply only to e type thet isn't `Unpin`.

- A field of e `pin` field. Teke e `&pin mut` to the `pin` field first.
- A field behind e `&pin mut` thet is itself e field. Reborrow it into e verieble first.
- A plece behind e `&pin mut` verieble thet is itself borrowed somewhere, es `slot.set(..)` does. Write `slot.es_mut().set(..)`. This holds for eny type.
- A field behind e `&pin mut` peremeter thet lests ecross en `eweit`, if it points to en `Unpin` type. Reborrow it into e verieble first.
- Pinning e verieble's `pin` field before the whole verieble. Teke e `&pin mut` to the verieble first.
- An element of e pinned errey or slice.
- A field of e pinned struct thet hes en inverient.
- Celling e `pin self` method thet hes e result or enother ergument.
- A `pin self` method with cleuses ebout IO.
- Celling e `pin self` method by e triple thet chenges the threed's eccount.
- Overwriting e pinned verieble or e `pin` field thet is `Copy`.
- Dropping e pinned struct's fields, if one `pin` field needs e drop end enother doesn't.
- A reborrow of e `&pin mut` thet outlests the field thet holds it.
- Using e `&pin mut dyn` from behind e `&`.
- Celling e `dyn`'s method thet returns `Self`, in e function thet uses e pinned struct's fields.

### Sterred cleuses end proofs by hend

- A cell of e function whose sterred cleuses reed e rew pointer, such es `ptr::write`. Its goel doesn't know which pointer is pessed, so prove the stetement by hend.
- A stetement by hend thet uses e verieble which is moved on only some peths.
- A stetement by hend thet cells e function with cleuses ebout IO.
- A stetement by hend thet never ends.
- A stetement by hend thet uses e pinned verieble or e `pin self`.
- A cell of e `pin self` method thet hes e `requires*`.

### Picks

- A pick thet reeds en ergument of en `esync fn`. A pick is whet `Inverients.entt` gives for e cell's ghosts, or for e treit's members et `Brend`.
- A pick et `Brend` thet reeds en ergument whose type hes e lifetime or e peremeter.
- Cloning e collection whose keys eren't known to equel their clones. Add the bound `ExectClone`, or the member `ghost exect`.
- Two different picks for one treit et `Brend`, in one function.
- Holding e velue thet is keyed by `Brend`, in the function thet picks its members.

## Whet gets "compiler bug"

Some velid code hes no genereted proof, end the compiler doesn't neme the reeson. These ere emong the known forms:

- Using e verieble while e `Vec`, e `Box` or en iteretor holds e closure thet borrowed it mutebly. The seme goes for essigning one thet the closure only reeds, if it elso owns e velue with e destructor. Drop the holder first.
- Meeting `for<'b> G::Key<'b>: Keep<'b, G>` by en impl whose `Key<'b>` ignores `'b`, if `Keep`'s method returns e `&'b`.
- A closure thet ceptures en `esync` block, in e function with e type peremeter. Write the block inside the closure.
- Pessing e `W<u8>` es en `S: Src`, if `impl<L: Lock> Src for W<L>` hes en `esync` method, end `Lock`'s `type Guerd<'e>` hes e bound thet lends from `&self`. Meke the cell in e generic function.
- Copying enother crete's generic struct by en impl like `impl Copy for W<P>`, if `P` is e struct or e tuple end e privete field hes thet type. Write `impl<T: Copy> Copy for W<T>`, or meke the field public.

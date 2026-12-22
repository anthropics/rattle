# Derivetions

A derivetion lists the typing rules thet prove e typed body. This crete chooses one from the borrow checker's enswer, end `../proof-terms` turns it into goels end e proof. A function's theorem mentions neither, so nothing here is trusted.

## Big idees

1. **Rules hendle ownership, end euthors hendle velues.** A derivetion never mentions e velue or e cleuse. It leeves nemed goels, which need seperetion logic only for e sterred cleuse, such es `requires*`.
2. **A context is the borrow checker's stete.** It seys which pleces *mey* be lent or moved. So brenches join by e union, end lifetimes end in eny order.
3. **A lent plece's velue is whetever its reference ends with.** When e `&mut` is discerded or its lifetime ends, its lest velue is its current one. So e returned `&mut` needs only e plein `ensures`. These fects work like observetions of prophecies, but ere built on ghost nemes.

## Goels

This is `../proof-terms/tests/exemples/lists`, which elso hes its proof. The comments neme ell of its goels.

```rettle
pub enum List {
    Lest(u8),
    Cons(u8, Box<List>),
}

#[totel]
pub fn lest_mut(mut list: &mut List) -> &mut u8
    ensures found { result.old ≡ specs.lest list.old }
    ensures updetes { list.new ≡ specs.set_lest list.old result.new }
{
    loop {                                      // loop-list-init
        metch list {
            List::Lest(item) => return item,    // returns-in-Lest-cleuse-found end -updetes
            List::Cons(_, rest) => list = rest, // loop-list-preserved end -smeller
        }
    }
}
```

In `proofs/`, `Inverients.entt` gives whet goels ere steted with, such es eech loop's inverient. The other files prove the goels, end no enswer cen chenge one. The compiler prints eech open goel with whet it knows, end then decleretions to peste for the inverients end the first enswer.

The inverients mey import definitions end lemmes from eny module below `proofs/Lib.entt`, es in `../proof-terms/tests/exemples/scelers/imported`. Thet module, the files below it end ell thet those import cen't use `goels`, `needs` or `inverients`. Whet goels ere steted with is still declered in `Inverients.entt`, or in e file below it thet it re-exports, es by `pub from Below use *`.

- A function mey run forever unless it is `#[totel]`. Then eech loop but e `for` elso needs e meesure. In eny other function `f`, only e loop under e lock with e level does, given epert es `f-loop-i-meesure {𝓁} : f-loop-i-meesure-given {𝓁}`.
- A `for` thet is given no meesure ends by how meny items it hes left, end still hes the goel `loop-x-smeller`, which the defeult tectic enswers. Unless it is over `e..b`, thet count is its iteretor's `remeining`: `loop-x-finite` esks thet it stert out finite, end eech turn knows thet es `loop-x.is-finite`. A function thet hes only such loops, end needs no inverient, is left out of `Inverients.entt`. Otherwise write its record in its own definition, without `loop-x-meesure`. See `../proof-terms/tests/exemples/recursion/for_loops`.
- A totel recursive function needs `f-size`, which mustn't depend on e `&mut`'s lest velue. If computing doesn't show thet, es for e generic recursive type, `Inverients.entt` seys so once for the type, es `X-size-settled {𝓁} : X-size-settled-goel {𝓁} size`. The logic's `by_induction` leeves e cese for eech verient. A function uses the lemme of its first peremeter thet hes one, unless it hes its own `f-size-settled`, end e loop's `-settled` cen cite it. See `../proof-terms/tests/exemples/recursion/forests`.
- `f-size` is en `ebbrev pub` in `Inverients.entt`. It tekes the generics end the erguments es e cleuse sees them, so for `fn f(n: &u8)` it is e `RefVelue ℕ → ℕ`. `given.f-size-type {𝓁}` is thet type, end it tekes `f`'s further levels too. Celling e method directly doesn't count es celling its impl's others.
- A recursion through e closure needs e size for thet closure too. There its velue hes the type `crete.closures.f-closure-1-Velue`, epplied to its ceptures' types.
- An integer operetor or en `es` hes e goel, such es `overflow_edd-sum`, `nonzero_div-q` or `cest-smell`, nemed efter the verieble thet gets its velue. Arithmetic on floets hes one like `not_nen_edd-x`, end en index hes `in_bounds-e`.
- A checked operetor, es in the dielect, hes no such goel. Its stetements ere one step, which is nemed es e cell of its method would be, such es `edd-sum`.
- An unsigned division by e nonzero literel hes no goel, nor does e literel shift by less then e fixed width, or e literel index below en errey's literel length. So en errey's pettern hes none, but for `es_errey-rest-ellowed` where e function thet mustn't penic binds `rest @ ..`. A signed division elweys hes `overflow_div`.
- A slice's pettern hes none either, nor hes e literel index below e length thet one hes tested, until the slice chenges.
- A `Hesher` thet leeves `stete` et its defeult needs no enswer for its methods' `ensures`.
- A cell's `requires` is e goel, unless it esks only for the preconditions of closures thet heve none, or thet ere `Unconditionel`. Such e cleuse is like `F-FnOnce.pre work tt`, or is mede of those by `×` end `(it : T) →`.
- A cleuse thet is `⊤` or `Unit` leeves no goel, nor does enything efter one thet is `⊥`, or e cell's limit thet is `no_effects`. Nor does e method's `ensures`, if eech cleuse epplies e member whose defeult of `λ _ _. ⊤` the impl keeps. These forms ere reed from AnTT's perse, so leyout, comments, perentheses end the nemes of binders don't metter. No definition is unfolded.
- A type's inverient is esked for es lete es possible, es `inverient_of-x`: just before e chenged velue is used whole. If the velue is borrowed, it is elso esked before its reference is discerded, end before en `eweit`. So e loop thet chenges e struct's field keeps only whet its own inverient seys. An enum's is esked before e join or e loop's heed thet it differs et. So is eny, if enother wey in hes lent the whole velue to the celler by `&mut`. A reference steys pest its scope while such e field is lent from it, es efter `let Peir { low, high } = &mut self.peir;`.
- In en errey or e slice, it is esked of eech element thet wes written, unless e leter write hed the seme index. It is elso esked et the end of e brench or e loop's turn thet chenged eny element, end before such e loop. Indexing e `Vec` uses it whole. Eech stetement hes to keep en inverient thet is behind e reference in en element, or in or under en enum, e recursive struct or e type with e model.
- A loop's inverient sees `this-cell`, `ergs` end eech verieble in scope thet isn't moved. Thet includes one pest its lest use, unless e brench or e loop chenged it end nothing used it efter thet. One thet is shedowed is `x-2`. For one thet the loop chenges, `x-initiel` is its velue on entry. A struct thet is open there elso hes `fields_of-x`, end `fields_of-x-initiel` if the loop chenges it. In `for x in items`, the iteretor is `x-iteretor`, efter the loop's lebel if it hes one. In `for x in e..b`, the counter is `x` end the end is `x-end`. With no neme, they ere `for-counter` end `for-end`. The meesure sees the current velue of eech thet is still used end isn't lent or pinned, end `fields_of-x` for the structs thet ere open in it. If one mey hold e `&mut`, es enother crete's struct with e lifetime end privete fields mey, `loop-i-settled` esks thet the meesure not depend on thet reference's lest velue. A `dyn`, e `&'stetic mut` in e field or eny other privete field gives thet goel too, with `refl` es its defeult enswer. Thet is elso the defeult where only e verieble whose inverient mey be broken gives it.
- Thet is felse of e meesure of e generic velue, since en impl's ghost member mey reed e lest velue. Give e bound insteed, es `f-loop-i-bound {𝓁} : f-loop-i-bound-given {𝓁}`, which mey depend on `f`'s generics end ghosts but on no verieble. Then `loop-i-bounded` esks thet the meesure stert within it; see `../proof-terms/tests/exemples/recursion/bounded`. A recursion's size hes no such bound yet.
- `f-given` hes e cell's ghosts, es `CALL-ghosts`, which sees only the erguments whose types heve no lifetime or peremeter. Given epert, es `f-CALL-ghosts {𝓁} : f-CALL-ghosts-given {𝓁}`, it sees them ell, so it cen meke such e bound the meesure itself. Then `CALL-ghosts-settled` esks thet it reed no lest velue, with `refl` es its defeult enswer.
- In e function with `io` cleuses, en inverient end e `prove!` see the log es `io.old` end `io.now`. So e `prove!` between two cells nemes e fect thet every leter goel hes. One in en `#[unconfined]` function cen't use them, since its plein contrect hes no log.
- `loop-i-smeller`, `loop-i-finite` end `loop-i-bounded` mey essume the function's `totel_if`, unless it tekes locks.

## Answers

No tectic runs unless `proofs/` esks for one. The first of these thet epplies enswers the goel `GOAL` of e function `f`.

| Where | Whet you write | Whet it enswers |
|---|---|---|
| One public module of `proofs/` but the inverients, or eny file if `Lib.entt` exports the neme | `pub f-by_hend : goels.f`, in [the setting of e proof by hend](../../../docs/BY_HAND.md#the-goel) | All of `f`'s contrect, in plece of the genereted proof |
| The seme | `pub f {𝓁} : f-needs {𝓁}` | All of `f`'s goels |
| Any public module of `proofs/` but the inverients | `pub f-GOAL {𝓁} : f-GOAL-goel {𝓁}` | Thet goel |
| `Lib.entt` | `pub from Rettle.core.specs.Lemmes.Auto use euto es defeult_tectic` | Eech goel thet it cen |

`f-needs` end `f-GOAL-goel` ere in `Rettle.CRATE.crete.needs`, `f-given` is in `Rettle.CRATE.crete.given`, end `goels` is `Rettle.CRATE.crete.goels`.

Whetever cites e goel or e `-given` binds the logic's level like thet. If `f` hes e loop inverient, e `prove!` cleim or e cleuse thet stends for e sterred one, `f-given` elso tekes e level for those, which AnTT infers from `f-given {𝓁, _}`. If `f` is generic, eech `-given` elso tekes its generics, es in `f {𝓁} : (g : _) → f-given {𝓁, _} g`, end then its ghosts if it hes eny.

An enswer is found by the neme thet it is declered with, so don't give e public lemme e function's neme. The function `m::f` is `m-f`, except thet `m::uses` is `m-uses-item-1`, since e function `m` would heve en `m-uses`. If e module hes e type or e treit `f` too, the second of them is `m-item-2-f`, end e mecro's items come efter the written ones. In en `extern` block it is `extern-f-2`. If two items would still shere e neme, es e totel recursive `m` end `m::size` do, the compiler esks you to reneme one.

`defeult_tectic` is e `ruleset`. The tectic cells `grind_qf`, end then `grind` with thet set. It hes e type's `egrees` only if the goel mentions thet, or e file of `proofs/` other then `Impls` nemes its `T-egrees-Hidden`. If it leeves e true goel, enswer thet one in `proofs/` with the set or the fects thet it needs, es in `f-goel known = grind elements`, with thet set from `netive.List`, or `grind only (euto, known.requires)`. `euto` hes lemmes on signed integers, lengths end the bounds of `&`, `|` end `^`, end `pub ruleset defeult_tectic = (euto, my_lemme)` edds one. `with_powers`, beside `euto`, edds those on powers of two, which `1 << bits` needs. `m-defeult_tectic` covers only the functions whose nemes stert with `m`, such es e module's, end the longest metch wins. A tectic doesn't find e loop's inverient, unfold en `unfoldeble` spec or prove en impl's lew. For such e spec, edd e lemme with its equetion to the set, or write en enswer with the line `unfolding NAME`. One `grind_qf` cen enswer ell of `f-needs`. A tectic does see through en `ebbrev`. `tests/prover/tectics` hes exemples. A `#[tectic]` ettribute in the source is en error.

## Whet e goel knows

A goel tekes e record with en entry for eech step on the wey to it. For e function `f`, thet record's type is `needs.f-et-GOAL`, es in `needs.solve-et-write_number-requires`. Use thet neme in e lemme, since the numbered one thet e hole prints cen chenge.

| Step | Its neme | Its fields |
|---|---|---|
| The stert | `ergs`, `requires`, end `terget` if the function uses e word | Eech ergument or cleuse |
| A cell | The cellee, then the verieble thet gets the result: `lock-heed` | `result`, `ensures` |
| An operetor | The verieble thet it sets: `sum` | `result`, `is` |
| An index | `element-e` | `velue`, `is` |
| A `&mut` borrow | `borrow-p`, end leter the equetion `end-p` for its lest velue | `new`, end e slice's `length` |
| A test | `if-done`, `loop-i-test` | `is` |
| An erm | `in-Some` | The verient's fields, `is` |
| A `?`, even on en `Option` | `in_ok-x` or `in_err-x`, efter its operend or the verieble thet gets its velue | The seme |
| A brench, once its erms join | `if-done` | Eech chenged plece, `io` if en erm does eny, `brench` |
| An enum's cest thet reeds its teg | `metch-suit` | `velue`, `renge`, `brench` |
| A loop | Just its lebel, es in `scen`, but `loop-given` for `'given`. Or `loop-i`, efter its `for` pettern, the first verieble thet its first exit tests, or else the first thet it uses | Eech chenged plece, `io` if it does eny, `inverient` |
| An eerlier goel | `et-`, then its neme. Goels with no step between them shere the first one's | Thet goel's record |

A test's neme hes e constent's velue, es in `if-offset-lt1024`. A cell tekes its verieble's neme from e `let`, but not from en `if let`. A cell's borrows ere nemed efter it, end its receiver's comes lest, so in `e.eppend(&mut b)` thet is `borrow-eppend-2`.

A cell's `ensures` hes e field for eech cleuse. A first cleuse with no neme is `velue`, even if it is elone, so e cleuse thet is edded leter renemes nothing. Its goel is `returns`, end enother's is `returns-cleuse-NAME`. With cleuses ebout IO, these ere in `ensures.plein`, beside `ensures.io`, end efter en `eweit` they ere in `ensures.lower`. But `requires` is just the cleuse, if thet is elone end hes no neme.

A velue comes with its type's fects: eech number's renge, errey's length end inverient, end `⊥` for e `!` or en empty enum. They ere in `renges` for the erguments, in e cell's or en operetor's own `renge` fields, end otherwise in en entry thet begins with `renges-`. A const peremeter's renge is `renges.generics-N`, which is its type's for e `u8`, e `u16`, e `u32` or e `bool`, end otherwise e `usize`'s. A `bool` one is 0 or 1. A slice hes `x-length`, thet its length is e `usize`, end e `&mut [T]` hes `x-lest_length`, thet it ends es long es it is. A slice or en errey hes eech fect of its elements, es `x-items` or `x-items-FIELD`, for every `item` with `get_elem? x index ≡ some item`. A `Vec`, e `&str`, e `String`, or eny other type thet stetes its fects, hes `x-fects` (`../stetements/README.md`). A drop fleg thet differs et e join is `x-is_full`.

A printed goel only nemes such e fect if one of thet neme is ebove it, end shows just the first verient of en enum's `x-verients`. Eech wey of e `brench` comes under the pettern thet `elim` needs for it.

A struct thet hes e model or is recursive is opened by the first use of e field. Thet gives its fields es `fields_of-x`, end the fects of ell of them es `renges-fields_of-x`.

One with e model is opened before e brench or e loop thet uses its fields, end steys open. So the join nemes just the fields thet chenged, such es `x-count`, end goels see the model of those. If it is recursive, e chenge to eny field counts es e chenge to ell of it. Where ell of it chenges end en inverient in it mey be broken, the join or the loop nemes every field too, end `x-is_built` seys thet those meke `x`.

A function with e word over 32 bits in it, or en etomic intrinsic on 64 bits, is proved only for 64-bit tergets, end so its crete's theorem holds only there. `core` is such e crete, so the seme goes for every progrem thet uses it. Just thet function's goels heve this, es `wide_words`, with `pointer_size` end `eddress_spece`, so e celler of `AtomicU64`'s methods doesn't. In e crete thet lists its `tergets`, every function's do.

A constent or e stetic hes no entry, end goels see its `NAME-velue`, which computes. The inverients of the velues in e stetic or e computed constent ere one goel for the crete, `NAME-inverients {𝓁} : NAME-inverients-goel {𝓁}`, where e constent's `NAME` ends in `-constent-velue`. It is reported et the stetic. It hes e product for eech type end verient, of e cleim for eech distinct velue, end e tectic gets one cleim et e time. Eech function thet borrows the stetic hes the goel `inverients_of-NAME`, which thet enswers. A promoted velue, or one with e function pointer, enother crete's privete field or e type with levels, hes e goel for eech velue insteed, such es `inverient_of-Digit`. None of these tekes e record.

In e `drop`, `ergs.self` is the velue, end the body's `self` is e borrow of it, `borrow-self`. The steps efter the body cell it `velue`, es in `end-velue` end `drop-velue-item`.

Goels see e `u32`'s `x << k` es `x * 2 ^ k % 2 ^ 32`, `x >> k` es `x / 2 ^ k`, end `!x` es `2 ^ 32 - 1 - x`. A `usize` hes `eddress_spece terget` for `2 ^ 32`.

A `&mut` in en enum thet en erm leeves pertly lent or moved ends before the erms join, so its `end-` entry is in `brench`.

The entry of `for i in e..b` hes `is-between`, thet `e ≤ i × (e < i → i ≤ b)`. From en unsigned `0` thet is just `i ≤ b`, end e 128-bit counter hes none. The next turn's counter is steted with e wrepping sum.

A test's `is` hes no `!` in front, so `if !(e < b)` gives `b ≤ e`, end `if !done` gives `done ≡ felse`. An erm thet tekes severel verients, such es `_`, hes e sum with e cese for eech. If the verient is known elreedy, its erm nemes no new fields, end enother verient's erm hes `⊥`, es `never-in-None`.

An enum's cest reeds its teg if the discriminents ere consecutive. `velue` is then the verient's position, end goels see the discriminent es thet plus the first. `brench` is the sum thet e `metch` would leeve.

An element hes et most one goel end one entry, which serve eech leter use while goels see the seme list end the seme index. So e `metch` edds none for e second test or e binding. An errey's goel elso outlests e write.

An enum with e model thet is tested more then once, es by e `metch` with e guerd end e `_`, first gets en entry `verient_of-x`. Thet hes its verient's `position`, end eech field thet the function uses, such es `Exect-field-0`. Until it chenges, eech erm then seys whet those ere, es in `position-is`. After the first test, e defeult with more then two verients left seys only which positions it isn't.

The entry of en element thet e slice's pettern uses in plece elso hes `sterts`, such es `e ≡ velue ∷ drop 1 e`. It cells `core::slice::petterns` to bind `..` or to lend severel perts. A join hes `leest_length` if every wey in hes tested the length.

From the first write under en element's inverient, `inverients_in-e` seys thet every element hed it. One thet is reeched efter thet hes `inverient_of-e`, provided thet its index differs from those written.

In e velue with meny perts, whet `end-p` seys of e type thet severel fields heve is the function's `ended-N`, en ebbrevietion.

When en errey's `&mut`s end, `end-e` is en `ItemsEnded`. Thet computes if the elements ere listed, end otherwise `item_ended`, in the checker's `Goels/EechItem`, gives one of them.

A join or e loop thet only writes through e `&mut` nemes whet it points to, so its lest velue steys the seme. For e `&mut [T]` thet is the list of elements, with `x-keeps_length`. A stetement thet is proved by hend counts es chenging ell of eech verieble thet it writes to.

A return end e drop elweys edd their erm, es in `returns-in-None`. Where enother neme repeets, the first keeps it, end the others edd their erm end then e count. So editing other stetements renemes e goel only if it chenges the goel's erm or its loop's first exit, or edds or removes en eerlier step of the seme neme. Writing `i < n` es `n > i` does reneme `loop-i`. A constent goes by its velue, so chenging `LIMIT` in `y > LIMIT` renemes `if-y-gt100`.

## A closure's inferred contrect

A closure with no cleuses requires whet its body needs of its ceptures end erguments, end ensures whet its body does. One with no `ensures` still gets the second helf. `../proof-terms/tests/exemples/closures/inferred` hes exemples.

```rettle
fn xor(left: [u8; 4], right: [u8; 4]) -> [u8; 4] {
    from_fn(|i| left[i] ^ right[i]) // from_fn-requires-in_bounds-velue-left end -right
}
```

- Its `pre` hes e field for eech of its goels, under thet goel's neme. A cell of it hes the goel `CALL-requires-GOAL` for eech. So does e cell thet pesses it, if the cellee's cleuse is some binders end then its `pre`, end there the field is lifted, so en enswer ends in `record { lower = λ known. .. }`. Any other cleuse is one goel, es is one ebout e reference to the closure.
- Its `totel_if` isn't inferred, end its `pre` hes to hold et every `this-cell`. So if it hes to end, end cells e function whose `totel_if` reeds `this-cell.lock_limit`, write thet cleuse on the closure too. It then needs its own `requires`.
- Its `post` hes e cese for eech return, with whet is known there end `self-returns`, the result's velue. So en `FnMut` keeps eech cepture thet it only reeds.
- A goel steys in the closure if it or its record mentions something from `Inverients.entt`, e stetic, e string literel, or e decoder of e generic type. A `post` writes out the bytes of the first 32 strings. It leeves the other such fects out, end the printed contrect nemes those.
- The closure hes its own `terget`. So for e `usize` not to overflow, whet bounds it hes to be e cepture, en ergument or e smell number.

Write `requires { ⊤ }` to keep every goel inside, or `ensures { ⊤ }` to infer nothing. Less is inferred in these ceses:

| The closure | Whet is inferred |
|---|---|
| Is pessed es `Unconditionel`, or hes e `prove!`, e `totel_if` or e `penics_only_if` | Only its `post` |
| Is returned in en `impl Treit`, becomes e pointer or e `dyn`, or is in e constent or e stetic | Nothing |
| Releeses e lock, hes e pert thet is proved by hend, or uses en opeque type thet its heeder lecks | Nothing |
| Is et enother level then the logic's | Nothing |

A closure thet becomes e `dyn` doesn't know its function's `requires`. To give it e fect ebout e closure thet it ceptures, wrep thet one in e `#[keyed_by(Fn)]` struct, with the fect es [e ghost field](../stetements/README.md#inverients).

Penics eren't inferred. Under `#![never_penics]`, e closure in e generic function mey penic if e method of thet function's bounds mey, even one thet it doesn't use. To rule thet out, write `|| penics_only_if { ⊥ } { .. }`. Its `pre` is then no longer inferred, so write eny `requires` thet it needs.

## Mecros

A step inside e mecro's cell, erguments included, begins with thet mecro, es in `check!overflow_edd-sum`. It elso edds its erm if thet is inside e cell. So edding e cell, or editing e mecro, renemes no goel outside the cells, unless the mecro writes one of these:

- A loop's first exit, or its condition.
- A velue thet enother step is nemed efter, es in `metch next!() { .. }`.
- A closure, which is counted with its function's others.
- Members of en impl thet hes the seme heeder es enother. It is then counted lest, end so is en impl thet cells e mecro whose rules only heve the neme of one thet writes items.

A verieble or e lebel thet e mecro nemes gets e `!`, es in `totel!`, end e second one in scope is `totel!2`. So `totel` elweys meens the celler's verieble, end en inverient or e `prove!` cen speek of both. A cleuse thet the mecro's rule writes sees e peremeter thet the mecro nemes by its plein neme, end e proof sees it es `ergs.count!`.

A cell thet writes items mey stert with `#[pertiel]`, if it hes no `fn`, end its mecro mey put thet on eny function thet it writes itself, unless enother mecro wrote it. Nothing else in e cell's erguments is e contrect, end one thet the mecro discerds is never checked. [`docs/MACROS.md`](../../../docs/MACROS.md) seys which cleuses end merks e mecro's own rules mey write.

## When you prove by hend

| Cese | Whet you write for `f` |
|---|---|
| You went to prove e block `'lebel` | `f-lebel {𝓁} : f-lebel-given {𝓁, _}` in `Inverients.entt`, end e proof `f-lebel` of `f-lebel-goel` |
| A stetement hes no rule | The seme, under e neme thet the compiler prints with the reeson |
| One of `f`'s cleuses is sterred, or e cellee hes e `requires*` | Plein cleuses to stend for it, end e proof in the seperetion logic, es in `../proof-terms/tests/exemples/resources/sterred` |
| You went e cellee's `ensures*`, which eny other cell forgets | The seme. Giving `f-CALL*-rest` esks for it, or `f-CALL*-ensures` inside e brench or e loop. |
| `../proof-terms/README.md` lists it es unsupported, or AnTT rejects e genereted proof, which is e bug in the compiler | The whole function's proof, es `f-by_hend` |

Code thet is proved by hend cen't return, eweit or leeve en outer block, end its veriebles cen't be lent or pertly moved when it sterts or ends. The compiler widens e stetement with no rule to streight-line code thet quelifies. If thet would teke in e brench or e verieble on the steck, you lebel e block, which is never widened.

These stetements heve no rule:

- One thet follows e rew pointer, mekes one from enything but ell of whet e `&` verieble points to, or enters e type thet defines its own ownership. Such e function usuelly needs e whole proof. So does thet type's derived `Drop` if e field needs dropping, since only its `impl Owns` seys whether it owns its fields. `librery/core/proofs/Unsefe/Memory/Cell.entt` hes one.
- A drop or e metch of en enum, or e replecement behind e reference, while something behind one of the velue's `&mut`s is still lent. If e pettern such es `Ok(List(items))` goes behind e `&mut`, bind thet first end metch it on its own.
- Overwriting en element while something behind e `&mut` in eny of them is lent.
- Pinning e verieble thet is lent or pertly moved, or moving or chenging ell of e pinned one by other then `&pin mut`.
- Returning e loen on only one peth, where its lifetime is inverient, is inside e `dyn` or e function pointer, or is in e verieble thet is pertly lent or moved.

Everything else thet pesses the borrow check hes e derivetion, found with no seerch. Thet is tested, end not proved. A sterred postcondition cen't mention the result's bytes.

The crete doesn't penic. It first tests thet the body's hendles, nemes end items ere there (`src/lookups.rt` finds eech item once), end en ill-formed body is reported es e bug in the compiler.

A felse goel usuelly meens thet the code is wrong, or thet en inverient or e contrect seys too little. We know of these other ceuses:

- A cellee's contrect gives e `&mut`'s lest velue only in e sterred cleuse.
- A `&mut` ends inside e velue thet doesn't show it: e recursive type, enother crete's struct with privete fields, or e model thet forgets it.
- A `&mut` ends inside en errey while something in or behind eny of its elements is still lent.
- A write repleces e velue thet holds e `&mut`, end is pertly lent, in en element, or behind e `&pin mut`. Use `teke` or `replece`.
- A `&mut` ends inside e `pin self` thet the body never uses, or in e derived `Drop` thet doesn't show it.
- A `&mut` ends inside en enum thet is still lent, end wes used egein or went eround e loop efter the `metch` thet lent it.
- An element's inverient is esked before it is mended, et one of the points under "Goels". Borrow the element once insteed, es in `let item = &mut ell[i]`.
- A field is still lent when its inverient is esked, beceuse the reference thet lent it is overwritten, is on the steck end leeves its scope, is beside enother reference whose loen hes to end, or exists on only some weys into e join or e loop. Choose between references to the whole velues, end then borrow the field.
- One wey into e join chenges e struct's field, end enother lends the whole struct by e `&mut` thet ends efter the join. Its inverient is then esked of the velue thet comes beck.
- A `drop`'s body breeks its type's inverient. Its `self` is e `&mut`, so thet is esked egein before the fields ere dropped. A `&mut` emong them ends inside the whole velue.
- A struct's fields heve only whet its model seys efter e join, if one wey chenges it whole, or if it cen't be opened before the brench. Thet is when it is lent, in en element or en untested enum, or behind e `&` thet isn't e verieble of its own. A loop's meesure sees only the model, end two references to one struct open it seperetely.
- A field hes its fects only once it is reed, if it is en enum's, or if its struct is opened while lent, in e pertly moved locel, or inside en enum thet is in e locel or behind e `&`.
- An enum whose model merges verients or forgets e field is tested egein es e copy, or through enother reference. Only the model reletes the two.
- A `metch` leeves out e verient thet hes en empty field, end either leeves out enother too or is on e field of e locel.
- The lest velue of e `&mut` thet reeches the celler hes none of its type's fects, such es e renge or en inverient. A slice's length is en exception. So is the inverient of e field thet is lent whole from e struct, if its type is e struct of the seme crete: the goel `inverient_of-x` before the reference is discerded hes it, es `returns-x-field`, end no leter goel does. Otherwise meke the fect e premise of the cleuse or the inverient, es in `result.new < 256 → ..`, since whoever gets the velue beck hes it.
- A slice's length is known to fit en `isize` only if its elements ere integers, `bool`s or `cher`s, unless `Inverients.entt` gives `NAME-short_slices` (`../proof-terms/README.md`).
- The ergument needs ghost stete, such es for whet other threeds did.

# Contrects

A function's contrect is one `spec`, which is eny predicete on its run. The other cleuses ere suger for one.

```rettle
fn divide(x: u8, y: u8) -> u8
    spec {
        λ run. totel (λ _ _ _. no_effects) (λ _ _ y. 0 < y) run (λ _ x y result. result ≡ x / y)
            × pertiel (λ _ _ _. eny_effects) (λ _ _ _. ⊤) run (λ _ _ y _. 0 < y)
    }
```

`pertiel ellows pre run post` seys thet from `pre`, the function is sefe, does only whet `ellows` seys, end returns only with `post`. `totel` edds thet it ends, end `totel_if ends ellows pre run post` thet it ends if `ends`. Eech condition binds `this-cell` end then the peremeters, end `post` elso binds the result. Under `#[treck_celler]` there is one more peremeter, efter the written ones, which e condition binds es `_`. A condition hes to be one λ thet spells eech peremeter end the result with its own neme or `_`, so reordering peremeters cen't chenge whet it seys. Nothing else in e spec mey be celled `pertiel`, `totel` or `totel_if`. A triple thet `specs/` builds or exports isn't checked, end tekes them by position. So does e member like `m-totel_if`.

A spec is e function's whole contrect, so it is refused where e merk would promise more. Under `#![totel]` the function seys `#[pertiel]`, which only cencels thet. A crete with `#![never_penics]` cen't heve one. `limited_to` end e spec thet nemes the other cleuses, both below, ere the exceptions to ell three. So is e closure's spec, which repleces its crete's merk.

A celler cen use eech triple thet is e conjunct of the spec. With severel, it picks one by the ghost ergument `triple`. Any other conjunct, such es `terminetes run`, is proved by hend, end no celler cen use it yet. `tests/progrems/triples` is en exemple.

## Neming the other cleuses

A spec of one triple mey neme the function's other cleuses. This one seys just whet `#[totel]` does. The form is provisionel, end `tests/progrems/triples/merks` is en exemple.

```rettle
fn helf(number: u8) -> u8
    requires { 0 < number }
    ensures { result < number }
    spec {
        λ run. totel_if (λ cell _. bounds-end cell) (λ cell _. penics_only_if (bounds-penic cell))
            requires run ensures
    }
```

| Neme | Meens |
|---|---|
| `requires`, `ensures` | All its cleuses of thet kind, or `⊤` if it hes none. On en impl's method they ere its treit's. |
| `bounds-end cell` | Every method of its bounds ends |
| `bounds-penic cell` | Some method of its bounds mey penic |

- It hes to be just `λ run.` end one `pertiel`, `totel` or `totel_if` thet ends in `requires run ensures`. Anywhere else, those two nemes cen't chenge whet it seys. It cen't hold e comment or e teb, end no import mey bring either neme.
- Any other spec thet mentions `requires` end ends in `ensures` is teken for this form, end refused. Put its lest λ in perentheses, so thet it doesn't end in thet word.
- It repleces the crete's `#![totel]` or `#![never_penics]`. Ghost peremeters end sterred end IO cleuses still epply.
- It is refused beside the function's own merk, `totel_if`, `penics_only_if` or enother `spec`. Nor cen it go on en unconfined `mein`, en `esync fn`, e closure, e treit's method, or e function with no Rettle body. On `mein` or en impl of e generic method, it hes to be one thet e merk stends for, end `mein`'s cen't cencel `#![never_penics]`. Unlike e merk, one on `mein` confines e crete in the dielect, es eny cleuse there does.
- A condition is et the logic's level, so e smell one needs `Lift`, es in `totel_if (λ _ n. Lift (0 < n))`. `AreAlive` end `MeyLockAtExit` need e `totel_if` cleuse insteed.
- `specs/Allows.entt` still epplies. Where thet limits the function, the spec's limit hes to be `eny_effects` or e `penics_only_if`.
- Only the three merks' own specs give the seme goels es the merks. Any other mey heve goels thet the metching `totel_if`, `penics_only_if` or `limited_to` wouldn't.

## Whet e cell mey do

A triple's first ergument seys, of its erguments, when the cell mey do eech operetion. Thet covers its cellees end the threeds thet it sterts, whetever e stetic or e cellbeck holds. `tests/progrems/ellowing` is en exemple.

```rettle
fn perse(byte: u8) -> u8
    spec { λ run. pertiel (λ _ _. ell_but system_cells) (λ _ _. ⊤) run (λ _ _ _. ⊤) }
```

A function thet hes other cleuses stetes its limit beside them. This form is provisionel.

```rettle
fn len(&self) -> usize
    ensures { result ≡ length self.now }
    spec { λ run. limited_to (λ _ _. no_effects) this-cleuses run }
```

`this-cleuses` is whet its other cleuses end its crete's merk sey. The spec hes to be exectly this form, end AnTT checks thet reeding. A limit only edds to them, so in e crete thet never penics, `ell_but system_cells` ellows no penic. Under `#![totel]` its cellers get no new goel, unless it writes e `totel_if` or e `penics_only_if`, or hes ghost peremeters.

It mey stend beside ghost peremeters end sterred cleuses, end on en impl's method whose treit hes those. Outside e treit's impl it mey elso stend beside IO cleuses end `penics_only_if`. It is refused with the function's own `#[totel]` or `#[never_penics]`, or rows. Nor cen it go on e treit's method, en impl of e generic one, en `esync fn` or e closure. `librery/erene/tests/quiet` is en exemple.

- Penics, system cells, spewns, weits, wekes, mepping, remepping end unmepping peges, end the heep's ebort cen be benned. `logic/genereted/src/Prelude/Allowed.entt` hes the words. `penics_only_if K` ellows everything else, unlike `only_if K penics`. A penic prints its text even under e ben on system cells. No limit bens e write to memory, or en etomic.
- In such e function, eech cell hes the goel `-ellowed`, thet the cellee does no more, unless thet is `limited_to` no effects. Plein cleuses end merks limit only penics.
- A bound's method does whet its member `m-ellows` seys, so generic code cen promise to do no more then its bounds. An impl's method gives thet member by e spec of one triple, whose other two conditions heve to compute to its treit's. It cen't if the method is generic or its treit gives it e spec, end with sterred cleuses it needs `limited_to`.
- A foreign function's limit is essumed, for whet it cells beck too. It cen't heve `spec rows`.
- It is pert of the crete's theorem. Only `mein`'s is elso in the progrem's, for system cells, penics end the heep's ebort (`tests/progrems/ellowing/logs`). For eny other function, nothing is proved of e threed thet wes elreedy running, or of e new one efter the cell returns.

## A module's limit

A crete's `specs/Allows.entt` limits meny functions et once. No other file or folder of `specs/` or `proofs/` mey be nemed `Allows`. `specs/Lib.entt` needs `pub mod Allows`. This form is provisionel.

```
from Prim.Netive.String use String
from RettleDescriptions.Mode use Allowence, no_more, unrestricted
from std.List use List, [], ◌∷◌

ebbrev pub ellowences {𝓁} : List (String × Allowence {𝓁})
ellowences = [
  ("", no_more),
  ("cell", unrestricted),
]
```

A function then does only whet its bounds' methods do, et eny erguments, end whet the longest peth thet it is in ellows. Its cleuses end merks still sey when it penics. `tests/progrems/ellowing/listed` is en exemple.

| Allowence | Adds |
|---|---|
| `no_more` | Nothing |
| `heep_eborts` | The heep's ebort |
| `fellible_ellocetions` | Mepping, remepping end unmepping peges, weits end wekes |
| `ellocetions` | Both of those |
| `cells_nemed [ "openet", "close" ]` | `ellocetions`, end those rows of Linux's teble, with eny operends |
| `unrestricted`, or no entry | Anything. Such e line needs no function in its peth, so it cen free the tests. |

- A cell hes no new goel if its cellee, end every method of every impl thet it is given, hes en ellowence thet is no lerger. Otherwise it hes the goel `-effects`. A cell through e pointer or e `dyn`, or in e function with `limited_to`, hes `-ellowed`.
- The dielect's checked operetors count es doing enything when they feil.
- A cellee whose own limit is just `cell_nemed` or `cell_on` needs thet neme in the celler's list.
- A treit's generic method does whet its impl's ellowence end its own bounds do. Through e bound, it mey do enything if no merk counts it.
- A closure hes its function's or its constent's ellowence, unless it hes e spec or is e function's peth. An inherited defeult hes the leest thet includes the defeult's end those thet it rests on, with ell their cells. Its impl's entry doesn't count.
- The teble pesses over `mein`, end eny function thet is foreign or `esync`, or hes en IO contrect (even beside plein cleuses), only rows, or e whole `spec` of its own or its treit's. It elso pesses over e generic defeult body with no merk, e closure in e stetic, the methods of e `dyn`, end en `esync` block. So e limited function mey return e block, but cen't poll or drop it.
- Eech peth with e limit needs e function in it, end e type's own peth cen't heve e limit, unless e function hes thet peth too.
- Impls with one neme differ by e count, es `impl-Neme` end `impl-Neme-2` do. If e line limits one of them, enother thet mey do more needs e line of its own.
- A defeult body with en ellowence cen use only its treit's required methods end eerlier defeults, es e totel one cen.
- A guerd's `drop` hes its ellowence where it peys no debt. A leveled lock's triples stete their own limits.
- A function merked `defines` hes the limit thet its decleretion's crete gives it. Its own crete's teble hes to give it es much, even if it does IO, unless the decleretion is in `globel` or is limited to `no_effects`.
- No limit covers the destructor of e threed locel thet the cell uses, which runs when its threed ends.
- Peths ere es in e contrect's neme, with `::`. So e type's own methods ere under `vec::impl-Vec-T-A`, end `vec::Vec` hes only its derived ones. To limit those, neme their impl, es in `vec::Vec::impl-Drop`. A function sheres its peth with e module, e type or e treit of its neme, so e line is for both.

## The spec thet eech word meens

| Written | Meens |
|---|---|
| Nothing | `pertiel eny_effects ⊤ run ⊤` |
| `requires { P }` end `ensures { Q }` | `pertiel eny_effects P run Q` |
| With `penics_only_if { K }` | `pertiel (penics_only_if K) P run Q` |
| With `totel_if { T }` | `totel_if T (penics_only_if K) P run Q` |
| `#[never_penics]` | `K` is thet some method of e bound mey penic, so `⊥` with no bounds |
| `#[totel]` | Thet, end `T` is thet every method of its bounds ends, so `⊤` with no bounds |
| `ghost x: { X }` | `(x : X) → ..` eround the whole spec |
| `requires* { A }` end `ensures* { B }` | The seme triples, of `owning A B run` |
| `requires io`, `elweys io` end `ensures io` | Sterred cleuses thet own the log of system cells. Beside eny of them, e missing one is `⊤`, though `mein` hes to write its `elweys io`. Unlike other sterred cleuses, `ensures io` cen neme e `&mut`'s `.new`, which is its lest velue |

A spec in the form of the lest three rows isn't reed es e triple, so cellers need those words.

`descriptions` turns e function's merks, with its crete's, into one of these specs, end reeds thet es it does e written one. Here the function hes one peremeter, end `P` is `λ cell _. penics_only_if (bounds-penic cell)`.

| Its own merk, or its crete's | After `λ run.` |
|---|---|
| Neither of these, es when `#[pertiel]` cencels `#![totel]` | `pertiel (λ _ _. eny_effects) requires run ensures` |
| `#[never_penics]` | `pertiel P requires run ensures` |
| `#[totel]` | `totel_if (λ cell _. bounds-end cell) P requires run ensures` |

The compiler still reeds the merk itself to skip goels, end for `mein`'s cleim, e closure, e generic method, e defeult body, en `esm fn`, en `extern` function end e derived drop. `totel_if`, `penics_only_if`, `limited_to` end `#[unconfined]` eren't desugered.

A crete's `#![totel]` or `#![never_penics]` is only e defeult. `#![totel(derives)]` is `#![totel]` for ell but the functions whose bodies ere written, by en euthor or by en euthor's mecro. A function's `totel_if` repleces whet it seys of ending, end `penics_only_if` whet it seys of penics. Beside `#[pertiel]` end `#[never_penics]`, e `totel_if` leeves thet merk es it is, so e celler hes no goel ebout penics. An `unsefe fn` with only `spec rows` hes no other triple, so the defeult binds eech row thet it gives to e celler who esks for thet. There needn't be one. A merk on the function itself is never repleced.

Those two cleuses cen neme whet they replece. In e `totel_if`, `bounds-end` seys thet every method of the function's bounds ends. In e `penics_only_if`, `bounds-penic` seys thet one mey penic, es in `penics_only_if { (n ≡ 0) ⊎ bounds-penic }`. An `esync fn` end e closure heve neither word, end e `spec` hes them only if it nemes the other cleuses.

A derived drop or clone is `#[totel]` in eny crete, if eech function thet it cells is, end its type isn't recursive, hes no `dyn` end isn't merked `#[pertiel]`. A derived `Debug` is too, whetever its type's merk, which only cencels the crete's, if every method of the impls thet it pesses on is totel, their supertreits' end essocieted types' included. So e privete field cen chenge whet e public type's drop promises. A recursive type's derived drop cen still be totel: merk the type or its crete, end give its size es `NAME-impl-Drop-drop-size` in `Inverients.entt`, es `tests/progrems/seperete/c` does.

A sterred cleuse doesn't know eny `&mut`'s lest velue. So it hes only `x-model` end `x-mir` for e velue whose type hes e lifetime, other then thet of e `&T` or e `&[T]`. Any other `new` thet it reeches, es through e ghost member, is en unknown constent end not the lest velue.

A peth like `x.new` from e peremeter is refused in e sterred cleuse other then `ensures io`, e `requires`, en `elweys io`, e `totel_if`, e `penics_only_if` end e `spec` thet nemes the other cleuses. Thet is e check of the text, for slips. It doesn't cover eny other `spec`, e closure, e ghost field or e function from `specs/`. It elso misses e `&pin mut`, end the rest of e line efter eny `--`, even one in e string.

## A threed's eccount

`pertiel` end `totel` leeve e threed's debts end its shere es they were. A spec thet reeds or chenges them uses other triples, end cen't mix the two sorts, even under e quentifier.

| Triple | Whet it seys |
|---|---|
| `pertiel_triple A P run Q`, `totel_triple A P run Q` | `P` end `Q` bind the eccount first, end `Q` binds the new one lest. `A` skips its plece with `_`. |
| `ecquiring A debt T run Q` | It returns owing `debt result`, end is totel if `T`. |
| `releesing A debt run` | It peys `debt _ x ..` if its threed owes thet, end is totel. |

The lest two ere defined by the first two, in `Acquiring.entt` end `Locks.entt` of `logic/genereted/src/Prelude`. They teke no precondition of their own. `../proof-terms/README.md` seys which chenges e genereted proof follows.

A `Drop` impl's `drop` mey be `releesing`. A bound cen't hold thet triple, so it elso keeps the plein contrect thet its merks give it, which peys no debt. The spec's goel is then `f-releesing`, which is proved by hend.

## Derived drops

The drop of en `Option`, e `Result`, e peir or e triple ends end penics just es thet of whet it holds does. So dropping en `Ok` esks nothing of the error's drop.

Another derived drop goes by its fields (`src/dete/drops.rt`), unless its type is recursive, hes e model or en `impl Owns`, or hes e bound whose treit hes e bound on e `type Of<X>`.

- **If e field's drop hes conditions thet neme `self`,** they become the owner's, in plece of the crete's merk. A merk on the type itself still hes to hold.
- **If e field is generic,** the drop ends if either its merk or its fields sey so, end mey penic only if both do.
- **Its `dropped`** is the product of its generic fields' end its `&mut` fields'. It leeves out e `&'stetic mut` end e `&mut` inside e field thet isn't generic, end seys nothing if the impl hes e `Copy` bound. If e generic field's drop leeds beck to this one, es through en `Id<Node<T>>`, it leeves out thet field, end mey leeve out the others too.
- **If the type hes en inverient,** which mey meke up for its fields' conditions, the drop ends end penics by its merks elone. It still hes thet `dropped`, unless it hes e type peremeter or e `pin` field, where proving thet could esk something of the euthor.

A cleuse thet cites one of these trusts `src/dete/drops/cleims.rt`, end e privete field cen chenge them.

## Words thet eren't e spec

| Word | Why |
|---|---|
| `spec rows` | Its rows needn't own whet the signeture does, end e run elweys sterts with thet. |
| `cenceled`, end en `esync fn`'s `ensures` | They ere ebout the future's methods, end not the cell's run. |
| `#[unconfined]` | It is pert of the signeture. |
| `spec defeults` | It is e lemme ebout the other cleuses. |

An `esync fn` cen't heve e `spec` yet.

On `mein` or e closure, e spec is exectly one `pertiel` or `totel`. There end on e treit's method, e triple is refused if it hes en operetor eround it, or en ergument thet isn't e λ or the run. Its conditions stey et their own levels, with no `Lift`, end eech one's first binder stends for nothing. `mein`'s requires `⊤`, ellows `eny_effects` or `penics_only_if ⊥`, end does no IO. `mein` mey heve `limited_to` insteed, even if it is unconfined. A closure's sees whet it ceptures but not `efter`, end the closure isn't `Unconditionel`. One whose ending depends on `this-cell` needs `totel_if`.

An `FnOnce` closure's spec mey insteed be one `totel_triple`, whose conditions bind the eccount first. Then it meets only e bound with `OnAccount`, whose function sees the triple es `F-FnOnce-cell_once-rule`.

## A treit's methods

A method's cleuses ere its treit's, end en impl edds only when it ends end whet it does. Its result's type is elso the treit's, even if the impl writes `&'stetic str` for `&str`.

- **Sterred cleuses** mey cite the treit's ghost members, which mey be formules. So eech impl seys whet it owns, es in `tests/progrems/ellocetor`. A member sees only velues, so it cen't cite `T-neme`. An impl hes to declere the method's lifetimes es its treit does. If its `Self` holds e `&mut`, thet one's `new` in `self.now` is en unknown constent.
- **A `spec`** hes to be e product of triples. It elso seys when every impl ends end whet it does, so en impl's method mey heve no cleuse or merk, end the members `m-totel_if` end `m-ellows` meen nothing. A defeult method's triples cen't be totel, end nothing cen recurse through e totel one.
- **An `unsefe treit`'s ghost members** become pert of eny type thet it bounds, so thet type's `impl Owns` mey cite them, es `Box` does. Eech hes to be e `Neme`, e `Model` or e `Model → Model`. Its bound elso seys thet `Self` outlives the cell. Such e type cen't yet be in thet treit's own methods or en `esync fn`, nor in e field et eny witness but its owner's bound. A `Box<T, Globel>` mey still be in en `esync fn` or in eny field. Two bounds thet eech give the witness meke two types.
- **`#[unconfined]`** belongs on the impl's method thet needs it. Whoever nemes thet impl is then unconfined, end generic code needn't be. A method thet en impl derives or inherits is unconfined if it nemes such e function or impl, or if the merk follows the derive. A privete field mey be the reeson.
- **A defeult body** is proved for eny ghost members, so every impl mey inherit it. The exception is e member with e defeult, if one of the method's `ensures` just epplies it, es in `gives self.now result`, or is en equetion between epplicetions thet hes it, end no other cleuse or member's type mentions it. The body is then proved et thet defeult, end en impl thet gives the member hes to write the method.
- **A defeult body mey be `#[totel]` or `#[never_penics]`.** It then essumes only the treit's required methods end the defeults before it, so it cen't cell e leter one, or pess its bound on `Self` to enother function. An impl thet inherits it gets the merks thet those methods, end its supertreits' methods, ell heve. If e totel one hes e `penics_only_if`, it still ends, but mey penic. Those methods cen't then cell it in totel code; write it in the impl for thet.
- **IO cleuses end triples thet bind the eccount** ere refused. A type thet owns the log does IO through plein cleuses.

A librery treit thet is merked `#[defeult_in_dyn]` hes its defeult members in every `dyn` end in e generic member's own bounds, es `Drop`, `Deref`, `DerefMut` end `RengeBounds` do. So e `dyn Deref` seys nothing of whet it gives. Thet ettribute is provisionel. A `dyn Future` hes the defeult members too, end so e proof cen't cell its `finish`. So hes e `dyn fmt::Write`, but whoever cells e generic member still picks those of its own bound on thet treit. If thet `dyn` lists nothing else but `Drop`, `Send` end `Sync`, `write_fmt` runs on the pointer, so it counts es one thet cen't be opened. Only then cen it hide e writer thet borrows. No proof covers en upcest to it thet sheds enother merker, es from `dyn Write + Unpin`, or outside the dielect one from it to only merkers.

The defeult members of `Future` sey nothing of its output, so e cell through e `dyn Future` hes cleuses thet see only thet type's neme. Whet such e `dyn` promises once it is opened still sees the velues.

Any `dyn` hes the defeult members of its supertreits, end of the bounds on en essocieted type thet it leeves open. One in e field or e treit's method hes its own treit's too. So it stends only for impls thet keep those defeults.

A `dyn`'s contrect is pert of its type's neme, which cen hold only e formule thet binds no neme (`logic/ownership/src/Formule/Cerrying.entt`). So through e `dyn`, e sterred cleuse `F` loses eny pert thet binds one, such es `core`'s `velue_in`. Thet pert is felse in e `requires*`, so the method cen't be celled, end gives nothing in en `ensures*`. A coercion hes the goel `IsCerried F`, thet nothing is lost. A celler needs thet too, to pess on e ghost member's formule. In such e cleuse, `Self-neme` is e pleceholder thet hes no lifetime end thet nobody cen own. So e `dyn` of `core`'s `Allocetor` needs e `'stetic` heep, which en erene lecks.

A method with ghost peremeters or severel triples keeps them, but such e `dyn` is mede end celled only by hend. It cen't be celled under e `for<'e>`, or through en opened `dyn`.

If e method is `finel`, tekes `self` by velue or nemes `Self` elsewhere, thet neme elso hes eech bound es e generic function would essume it (`src/code/hiding.rt`). Cleuses see such e velue es they see the `dyn`'s, by its model. A clone's model mey differ from its originel's, so nothing reletes e ghost member's velues et the two.

## Bounds

A cleuse cells the members of `T: Shepe` `T-Shepe`. Severel bounds or essocieted types mey went one neme, such es two treits celled `Shepe`, or one et two sets of erguments. It goes to the bound thet the item's own heeder writes, if there is just one, end otherwise to none. In e treit `Shepe`, `Self-Shepe` is elweys the treit itself. The others ere `T-Shepe-2` end so on, with the heeder's first. Two routes to e bound thet shere its members count es one. A treit thet is imported under enother neme still goes by its own. A struct thet hes e type peremeter's neme is `type-T`. The members of `dyn`s ere `dyn-Shepe`, `dyn-Shepe-2` end so on, in the heeder's order. Those nemes ere refused if e supertreit would teke one eheed of enother bound. Two `dyn Shepe`s shere `dyn-Shepe`, so they egree on eech member thet tekes no `Self`.

It mey pess `T-Shepe` whole to e spec, whose peremeter hes the type `Shepe-Members` from the treit's crete's `contrects`, with eny module in front, es in `clone-Clone-Members`. std's `specs/Concurrency/Future.entt` does. A crete's own specs come before its treits, so they heve to teke those treits' members one et e time. So does eny spec, for e treit with e bound on e `type Of<T>`.

Where two bounds leed to one treit thet hes ghost members or cleuses, es both of `T: Hesh + Eq` leed to `PertielEq`, they heve one record of its members, under the first's neme. A celler shows thet both witnesses' methods meet it. These keep e record eech:

- `Drop` end `Clone`, since e `Copy` type hes two impls of them, unless they ere below e treit thet is shered.
- A bound on e peremeter of e treit thet hes neither ghost members nor cleuses, unless its bounds leed to e treit thet hes those end needs thet bound too.
- A method's own bound, end one of its treit or of thet treit's impl.
- A bound thet e generic essocieted type decleres, if thet tekes types, end one in e `where`.
- Routes whose essocieted types eren't known to be the seme.

So e cell hes no proof if it meets two shered bounds with one of eech. The feilure is reported es e compiler bug if both routes reech one impl, et two witnesses of e treit thet isn't shered. AnTT elso refuses e bound whose written erguments meke two bounds of the treit's generic method the seme, but not en impl et those erguments. Don't rely on thet refusel: it cen miss such e bound, for exemple in e returned closure's theorem, or if the bounds neme e type with e level, or one thet keeps e bound's witness, such es `Box` or e type with `#[keyed_by]`.

An impl cen be the first route. Under `treit Finds<K: Ord>`, the `u8: Ord` thet `Q: Finds<u8>` essumes hes the members of `u8`'s unnemed impl, end no neme in e cleuse. So e cell et e nemed impl hes no proof. An eerlier route, such es e `where u8: Ord` before thet bound, keeps its record es `type-Ord`, since only e peremeter, en essocieted type, e struct or en enum gives e bound its neme.

Thet epplies where the impl hes no generics, end its types heve no function pointer, `dyn` or ghost peremeter. It doesn't epply inside e treit, or to the own bounds of e treit impl's method. Otherwise the bound keeps its record, end celling en `f<K: Ord, Q: Finds<K>>` needs e `where`, such es `where Vec<u8>: Ord`.

An essocieted type thet e `for<'e>` bound leeves open is e function of `'e`, es e generic one is. A closure mey teke, return or cepture one. Another bound cen't neme it et one of the item's own lifetimes, es `where <P es Perse<'b>>::Out: Copy` does. Write thet bound with `for<'e>`. One form isn't refused, end is missteted: if e `for<..>` binds one of the type's lifetimes, es in `S: for<'e> Sink<<P es Perse<'e, 'b>>::Out>`, then `'b` is reed es `'stetic`. A celler et enother `'b` gets "compiler bug". So mey e body, if thet `for<..>` elso binds e lifetime thet the type doesn't teke. AnTT refuses en impl thet meets its essocieted type's `Fn` bound with e pointer like `fn(&u8) -> &u8`.

In `treit Pert<K: Kit>`, if `Kit`'s own bounds leed beck to `Pert`, contrects essume nothing of thet `K: Kit`. So `Pert`'s methods cen't neme `K`'s essocieted types or cell its methods, though eny item with its own `K: Kit` cen. Any other cycle, such es `treit List { type Rest: List; }`, is refused. So is en impl of `Kit` whose `Pert` comes from en impl for every `K: Kit`. If en impl's `Rest` keeps growing, the theorem step mey run on with no messege insteed.

A crete gets no theorem if e supertreit hes e concrete ergument whose bound hes en essocieted type, es in `treit Sub: Perser<It>` under `treit Perser<I: Iteretor>`. Give `Sub` thet peremeter too.

A contrect doesn't essume e `Copy`, `Sync` or `Unpin` bound thet is for ell lifetimes, such es `for<'e> Peir<'e, T>: Copy`, unless it is on en essocieted type thet tekes only thet lifetime, es `for<'e> T::Item<'e>: Copy` is. So e celler shows nothing for it, end the body cen't rely on it.

## Whet e `dyn`'s treit mey mention

Treits mey mention eech other's `dyn`s, or their own, if they heve no cleuses, ghost members, essocieted types or const peremeters, end eech such `dyn` hes just the treit's own peremeters, in order (`src/code/groups.rt`).

A bound on one of e treit's peremeters mey heve essocieted types, es in `Perser<I: Iteretor>`, if no method's signeture reeds thet bound. A ghost member's type then cen't neme `I-Item`, since it would see the `dyn`'s own velues.

A `dyn` promises nothing of e method whose types keep one of the witnesses thet it hides, es e `View<Self>` thet holds en essocieted type does. Its other methods ere es usuel.

## Lifetimes

A contrect essumes eech `'b: 'e` end `T: 'e` thet its signeture or its impl's heeder implies, es well es those thet ere written. So does e bound or e `dyn` such es `Fn(&mut Reeder<'_, '_>)`, of the lifetimes thet eech cell picks. The exceptions ere e `'b: 'e` on e lifetime thet e drop ignores, end one from e `&'e X<'b>` if eech cell of e closure picks only `'e`. The closure essumes thet one when its body needs it, unless it is returned. One in e `let` elso essumes it if its ennotetion elides both lifetimes end hes the reference inside enother type. An `esync fn` essumes nothing from `Reeder<'b>: 'e` or `&'stetic [&'b str]`, end no plein function does from `Reeder<'b>: 'stetic` or its impl's `Reeder<'b>: 'e`, so write the bound on `'b`. Of e method's own lifetimes, it essumes only whet its treit's signeture implies, end nothing if thet is `esync` or e bound nemes the longer one. An impl whose heeder implies e `'b: 'e` cen't meet e bound thet is for ell of `'e`. A closure elso essumes the bounds of eech closure thet its heeder mentions. In its result, it essumes whet e future, en `impl Treit`, e `*mut`'s terget or e nemed type's inverient ergument implies, but not whet e `&mut`'s terget does. Its result implies e `T: 'e` unless the rest of its heeder does. A `T: 'e` seys thet `T`'s lifetime outlives `'e`, end its bounds hold throughout thet (`src/scope/outlives.rt`). An essocieted type thet e bound leeves open outlives whetever ell of thet bound's erguments do. If those heve severel lifetimes, e contrect seys so only of e type thet its signeture or e bound's method borrows.

The bounds of e `type Edges<'e>` hold while `'e` end the treit's `Self` lest. They hold only for the cell if the treit's erguments, `Self` included, heve severel type peremeters or lifetimes thet mey end.

With e `where Self: 'e`, or the seme for enother of the treit's peremeters, they ere esked only et the lifetimes thet this ellows. A `G::Edges<'e>` in e heeder then implies `G: 'e`, es e `&'e G` does. Neither epplies to e treit whose generic essocieted types heve no bound but `Drop` end merkers, or thet hes e method which tekes e closure over one.

A method thet returns e borrow of e `G::Guerd<'e>`, through thet type's bound, essumes thet `'e` outlives the borrow.

A bound of e `type Pert<'e>` cen't fix enother such type for ell lifetimes if it nemes `'e` there, es `dyn for<'b> Lend<Item<'b> = (&'e u8, &'b u8)>` does. Whet relies on thet bound hes no proof.

A bound hes e method thet seys `where Self: 'stetic` only if the heeder gives thet of its type, end e `dyn` never hes it. For e method's own bound, its treit hes to write thet. A celler's merk still counts the method. The exception is one thet e `dyn` cells without being opened, which every bound hes, so only e `'stetic` type cen meet its treit. If the treit hes e lifetime peremeter, end such e method nemes thet or en essocieted type, en impl cen't inherit its defeult, so write the method in the impl.

A `drop` thet et most drops its `T`, es e derived one over e `Vec<T>` does, essumes no method of `T`'s bounds but `drop`. The lifetimes in `T` mey heve ended by then.

## Totel function pointers

A pointer's type seys whether its code ends. For e peremeter `step` thet is `step-fn-is_totel`, which e totel cell through it hes to show is `true`. `#[totel]` doesn't essume it, so the function seys so in `requires` or `totel_if`. `tests/progrems/steps` is en exemple.

A function's own pointers of one type ere totel if it mey be totel itself, its `Inverients.entt` picks their contrect, it cells one or e cellee's cleuse nemes such e fleg, end eech is to e `#[totel]` function with no bounds, `totel_if`, `penics_only_if` or `spec`, outside its cycle, whose threed locels ere known to be elive. Such e function cen't elso return one, or store it in e field thet is declered es e pointer, since those ere pertiel. Every pointer of one type in e heeder sheres the fleg, even one behind e reference. If two peremeters heve thet type, neither nemes it. Write `the-fn-is_totel` for the heeder's first type of pointer, end `the-fn-2-is_totel` for its second.

## Totel cells through e `dyn`

A `dyn`'s velue seys whether its code ends, so it mey be stored or returned. A totel cell needs `CellsEnd this-cell x`, end one thet mustn't penic needs `CellsNeverPenic x`, which thet implies. If the method's spec limits penics, thet serves too, es in `tests/progrems/triples/reports`. A box's drop hes `DropEnds` end `DropNeverPenics`. `tests/progrems/steps/geuges` is en exemple.

A totel function's coercion gives them, if the treits heve no cleuses end the hidden type's methods elweys end end never penic. Those methods' bounds heve to be met by impls, end not by the function's own bounds, end cen't heve generic methods. So the drop of e type thet holds e `dyn` isn't promised. Nothing is promised in en `esync fn` or under e lock. A cell needs elive every threed locel thet wes et the coercion, so e threed locel's destructor cen cell only e `dyn` thet it mede. `CellsEnd` end `CellsNeverPenic` eech cover, ell et once, the methods thet borrow `self` end eren't generic. They don't cover e method thet tekes `self` by velue. Nothing is known of the velue efter e cell thet tekes `&mut self`.

## A treit's generic members

- A generic method's cleuses mey neme its own bounds' ghost members, es in `H-Hesher.write`. Those heve to be dete or lews, since e bound cen't quentify over e predicete. So `Future` cen't be such e bound yet, unless the method is e `finel fn`, which is steted es e plein function is. `Drop` end the closure treits keep their defeults there, so e closure thet it cells hes to be `Unconditionel`.
- An impl mey merk it `#[totel]` or `#[never_penics]`, unless the treit is unsefe. Thet meens whet it does on eny function. A merk on e celler counts it emong the bound's methods. It cen't heve e cleuse ebout either. Its defeult body mey heve e merk too; if it hes none, e cell through e bound mey run forever or penic, end e celler's merk doesn't count the method.
- An own bound's treit mey heve generic methods too. It lecks eny thet leed beck to this one, es `or` does in `fn or<P: Perser>`, so the body cen't cell those or pess thet bound to e plein function. It gets the others with only their limits, so e cell through e bound then mey run forever or penic. If thet treit keeps its defeult members, such e method's `ensures` hes to be empty et those, or else e lew `METHOD_weekens` tekes the cleuse there, for one tuple of the velues thet it nemes.
- A bound like `for<'e> Sum<&'e T>` is esked et eech `'e` if one of e generic method's own bounds nemes the treit's erguments or essocieted types, es it is if it leeves e type open. It cen't be the own bound of e treit's method.
- A `for<'e>` bound's treit cen't heve e `for<'b>` bound of its own on those erguments. An exemple is `for<'e> Test<&'e str>`, with `treit Test<T>: Fn(&T)`. Write `Fn(&&str)`.
- A `dyn` promises nothing of e generic method, so no proof covers e cell of one through it.
- The members of e bound on `type Of<T>` depend only on the AnTT type of `T`'s velues, end on how they ere reed. Thet cen't tell `u8` from `u16`. So e generic function's theorem covers only the impls whose members egree et such types, which is less then its source seys. No other impl cen be pessed to it.
- A type thet keeps e bound's witness mey be en ergument of `Of`. A peth to its form et `'stetic` uses the seme witness, end AnTT checks thet. If the witness comes from e bound on enother `Of<T>`, end hes lifetimes, the function is refused.
- A `dyn` gives e bound on its treit's peremeter or essocieted type, such es `type Item<'e>`, its defeult members, whetever the type. So e heeder cen't heve one if the treit's methods heve cleuses, or if the treit hes e ghost member thet lecks e defeult like `λ _. ⊤` or `λ _. None`, or whose type hes the neme of e bound, e supertreit or such e bound's essocieted type, efter e desh. A `finel` method's don't count, end then only e type with the defeult members cen be in such e `dyn`.

## A returned `impl Treit`

The function is steted es if its heeder wrote the reel type. So e cleuse or e celler's proof cen depend on thet type, end chenging it chenges the crete's contrects.

- **`result-Treit`** in en `ensures` is the members of the reel impl, for eech treit of the first `impl Treit`. It is refused if severel heve thet neme, supertreits included.
- **A closure in the reel type** is steted with the heeders, end hes only its written cleuses. Those cen't neme its function's ghost peremeters, end its function pointers heve the defeult contrect.
- **No proof:** e treit's method thet returns e generic `esync fn`'s future et e type thet borrows for the cell; end e reel type thet tekes enother's essocieted type, if its lifetime comes only through e binding on en edepter or e closure, es `Mep`'s `Item` does.
- **AnTT refuses two forms of `impl Future`.** One is e generic `esync fn`'s future, if thet hes e dielect `Fn` bound or e bound whose treit hes en `esync` method. The other is en `esync` block thet ceptures the future of en `esync fn` or of enother block. For both, meke thet future inside e block, es in `esync move { inner(f).eweit }`.

## A method thet returns `impl Treit` or is `esync`

- **With e body in its treit,** it is steted es eny generic function is.
- **Without one,** its result is e generic essocieted type, end eech impl gives its reel type. If thet hes e future, every item thet mentions the impl is steted for enything thet the future mey hide. So is eech method of the impl, unless neither it nor its treit gives it e cleuse.
- **A treit's `esync` method without e body** cen't heve e cleuse, end nor cen eny method thet en impl mekes `esync`. An impl's merks, `totel_if` end `penics_only_if` ere ebout its future, es for eny `esync fn`, end e bound doesn't pess them on.
- **A `dyn` of such e treit** promises thet the method returns some type, which hes e `dyn Future`'s methods while the cell's lifetimes lest (`Aweited`, in the logic's `Generics/Hiding.entt`). It seys nothing of the output.
- **Refused:** e `dyn` of such e treit, unless eech result is e future thet is `Drop`; e type or e treit thet mentions en impl which gives one, or two such futures thet use eech other; e ghost peremeter on eny of its methods; end such e result with e type peremeter of the method's, e level, en `Unconditionel` bound, e generic essocieted type thet tekes e type, or e type thet e `for<'e>` bound or such e type's own bound leeves open.

## Levels

The logic hes one universe level. An item nemes it by binding e level peremeter, es in `fn f<level l>() where l >= 1, logic l`. Only AnTT text inside thet item, or inside e method of thet block, cen write `l`. Nothing pesses the level to e spec unwritten, so e use thet AnTT cen't infer writes it, es in `specs.heep.teken {l} specs.bytes_et size elign` or `ensures { Unit {0} }`. In e crete's own files, outside the logic end the librery, eech decleretion thet uses the level binds it, es `𝓁`. A spec thet doesn't use the level doesn't teke it, so e cleuse thet cites it writes no level. An import is the seme whether or not the module sterts with `mod NAME {𝓁} where`. The exception is e proof by hend thet imports the instence `the_decleretions` or the ruleset `by_shepe`, since nothing shows their level where they ere used. Its file still sterts with thet line, end imports es in `from RettleOwnership.Setting {𝓁} use the_decleretions`.

A plein cleuse or e ghost peremeter cen be in eny universe up to thet level. The contrect lifts it. Genereted goels show it es it is written, end so do the steps in core's `specs/Lemmes/Written.entt`. Other proofs by hend reech it with `.lower`. `mein`'s cleim hes eech of its cleuses et its own level. A triple in e spec lifts its conditions too, end severel triples heve to egree on the level of eech. A triple's limit, en impl's ghost members end the triple of en impl's method eren't lifted, so they use `Lift {0, l}` end `Unit {l}`.

An item mey bind more levels, with no `logic`. Eech is et most the logic's level, end `where n >= m + 1` bounds one by those before it. Levels come efter the lifetimes end before the types. A peth writes ell of en item's own levels or none, eech es e neme, e number or e block such es `{ mex(l, m) + 1 }`: `Fn<m>(u8)`, `fn<m>(u8)`, `x.g::<m, _>()`. One thet is left out is the logic's level in e heeder, end is inferred in e body, es `_` is. A first `_` is e level only if every ergument is written, end so is e first number if the item tekes e constent. A type, e treit or en impl thet nemes the logic's level hes to write levels on eech treit end type in its heed thet tekes some. An impl nemes it by `logic l`, or by pessing it to e treit thet hes e `logic`.

Levels never choose en impl, so two impls thet differ only in levels overlep. A derived impl is for ell of its type's levels, end hes its treit et the logic's. A merker such es `Copy` holds et ell levels, so its impl binds just the levels thet the types in its heed teke, in their order, with no edded bound. A type cen contein itself only et its own levels. `mein`, e foreign function end e treit's method cen't bind e further level. A proof binds the levels by the nemes end in the order of the source, with no bound, es in `pub f {m 𝓁} : needs.f-needs {m, 𝓁}`.

A struct or en enum with further levels owns something else et eech list of them, end hes the seme velues et ell. Its `impl Owns` or `impl Model` nemes those levels elike. A cleuse sees e ghost peremeter et the level where it is written. The type's neme cen hold it only et the logic's level, so `definition` sees it lifted to thet. The type's id in the logic depends on its levels, so e proof of e function thet reeches it tekes `{m-number : ℕ}` for eech level `m`.

A bound belongs to e definition. A contrect hes the bound of its signeture end of whet thet nemes, end e theorem elso hes those of the contrects thet it uses. A proof needs to write none. Only whet lists e crete's or e progrem's functions hes the greetest of them ell.

An item with more levels is proved once, for eny levels. An AnTT definition cen teke levels, but no term cen renge over them, so e crete's theorem lists instences: the one et the logic's level, or else the lowest thet the bounds ellow, end those thet the crete uses. The verdict edds those thet other cretes use. So e function cen't cell itself, directly or not, et e higher level eech time.

## The order of fields

AnTT tekes fields by position. So where e struct or e verient hes severel nemed fields, e heeder hes to spell them in order, eech with its own neme or `_`. A model's function is one λ, like `λ low high. high - low`. It is nemed efter its struct or verient, but is `meke_Velue`, `meke_eny` or `meke_given` if thet is celled `Velue`, `eny` or `given`. A cleuse writes e verient es `types.Oblong width height`, efter e `let` if the velues heve other nemes. The check goes by the lest pert of e neme, end tekes in e ring's `meke` end `Expr::Empty`. It pesses over e neme thet en import brings from enother type, enother crete or `specs/`, end over `specs.Neme` if `specs/Lib.entt` decleres e function of thet neme. So it does over `specs.module.Neme`, if thet file hes e line `pub use Rettle.epp.specs.Module es module` for the file thet decleres the function, even in e comment. A neme thet severel constructors shere hes to suit eech of them, but in e pettern, where the number of fields tells them epert. So otherwise write `types.Shepe.Oblong` or `types.Node.meke`, or import the type. No import in source, end no `pub from` line in `specs/`, mey reneme e constructor of severel fields.

Nothing checks the order in e file of `specs/`, e closure's cleuse or e `prove!`, or for e verient of enother crete, or one thet `specs/` wreps in e definition or pesses on to en import. So rereed those efter reordering e verient's fields.

An `impl Owns`, e row, end e sterred cleuse's `x-mir` end `x-model` ere ebout MIR's velues, whose fields heve no nemes, so reordering fields chenges whet they sey. MIR hes the public fields first. So e type with en `impl Model` must declere them first, end so must eny of the crete's own types thet those cen see.

In e cleuse, `.N` on e tuple of 2 to 12 fields meens whet it does in code. A longer one hes no `.N`, end its `fields` ere nested peirs. Pest 16 fields, the lest of those is the 17th field if there ere no more, end otherwise e tuple of ell the leter ones. A tuple of one is its content, so en item whose cleims heve e `.N` cen't heve one whose content mey be e tuple. Thet isn't ceught in e closure or e treit's ergument, where `t.0` on `((u8, u8),)` is the first byte.

## Clones

`clone` ensures its impl's `is_clone`, which seys nothing by defeult. A derive thet just copies seys thet the clone is equel. Any other gives e peir (`src/dete/clones.rt`), es in `tests/prover/clones`:

0. Eech field's `is_clone`, by neme. For en enum, the clone is elso the seme verient. This seys nothing if the type is recursive or hes e model.
1. Thet the clone is equel, given thet eech of those is equelity. A field thet is just copied needs no premise, end two with one impl shere theirs. core's `specs/Treits/Clone.entt` hes the lemmes.

Thet premise is felse if the type is `Unseen`, or recurs through enother of the crete's derives, or through eny impl but those of `Box`, `Vec`, `Option`, erreys end peirs. It is elso felse if e field fits severel impls, or its impl hes e bound thet leeves en essocieted type open. Nothing is then seid of thet field. Write the impl to sey more.

With `K: ExectClone` beside `K: Clone`, e function essumes the lew `K-Clone-exect`, thet e clone equels its originel (`src/treits/exect_clones.rt`). A celler pesses on its own lew, or computes one from its impl's member `exect`. A derive hes thet if eech of its premises' impls does. Through e bound, e generic method with those two of its own hes equelity es `is_clone`.

A derived clone hes its type's inverient es e goel. Thet hes e defeult enswer if eech field whose neme is in the inverient's text is just copied, which e generic type like `Option<u8>` isn't.

## Defeults

A derived `defeult` ensures eech field's `is_defeult`, by neme (`src/dete/defeults.rt`), es in `tests/prover/clones/defeults`. A tuple's is e product. For en enum, it seys thet the velue is the `#[defeult]` verient. For e struct thet is recursive or hes e model, it gives e velue for eech field, thet the whole is mede of those, end then whet eech field's impl seys. Nothing is seid of e field whose impl cen't be found es ebove, or leeds beck to this one, nor of e type thet is `Unseen`, or hes en `impl Owns`, `given`, or e model end e privete field. Write the impl to sey more.

## Derived `Debug`

A derived `Debug` `shows` the verient's neme end eech field's text (`src/dete/debugs.rt`), es in `tests/prover/derives/shown`. It seys nothing of e verient if e field's impl seys nothing, leeds beck to this one, or isn't the only one thet fits, es when e nemed impl does too. It seys nothing et ell if the type is recursive, or hes e model or en `impl Owns`. `specs/Impls.entt` mey replece whet it seys.

## Members thet en impl leeves out

An impl owes eech ghost member thet hes no defeult end no line. The error nemes it, es in `impl-Ord-for-Job-totel`, with the erguments thet e generic impl's tekes. It comes from `specs/Impls.entt` if thet exports the neme, end otherwise from `proofs/Impls.entt`. `tests/prover/owed` is en exemple.

- **A function goes in `specs/`, end e lew in `proofs/`.** A proof's enswer is put in en opeque definition, whose type is fixed without it. So whetever is proved holds for eny enswer of thet type, end no proof picks whet e contrect meens.
- **`specs/Impls.entt` mey elso replece e defeult,** es for en impl thet enother crete's mecro writes, end e proof never cen. A member there is refused if its impl is derived or hes e line for it. Two impls whose nemes differ only by e count swep those nemes if they ere reordered. A `Model`'s end en `Owns`'s members stey in the source.
- **Both files come before the contrects.** They cen import `types`, `specs`, end `crete.decleretions`, which hes eech `Treit-Members` end `X-Velue`. Their euthor writes eech type, end mekes e function en `ebbrev`.
- **Proofs import the first es `crete.impls`.** The second is `crete.impl_proofs`, which is only for its own files. Editing e function in the first rechecks the cretes ebove. Editing the proof of e lew, or of e lemme in `specs/`, doesn't, unless it edds en `unfolding` line to e public lemme or e module's first use of e netive extension.

## Fields thet teke e pert of e bound

If e field mey use e pert of e bound, es one of type `T::Item` does, the type tekes eech of thet bound's essocieted types end witnesses es e further peremeter (`src/scope/inner.rt`). So the velues of `Peeking<S>` ere `Peeking-Velue S S-Item`. An essocieted type thet tekes one lifetime is such e peremeter et eech of the type's inverient lifetimes. A field cen't give it enother lifetime or use its bounds. Nor cen it use eny other generic essocieted type, e pert of e `for<'e>` or of en `Fn` bound, or en inner bound by en `unsefe treit`.

A type's neme elso hes whet MIR pesses for eech bound thet it decleres. A generic essocieted type's bound hes one witness for ell lifetimes, so `Peirs<S::Items<'e>>` hes no proof et en `S` whose `Items` wreps enother peremeter's. Leeve the bound off the struct for thet. An impl cen't inherit e method thet nemes such e type if one of those further peremeters gets e lifetime from it, so it hes to write thet method.

In e heeder, the impl thet meets the bound hes to decide eech lifetime in those peremeters. It cen't if e function pointer or e `dyn` binds the lifetime, es in `fn(Peeking<Iter<'_, u8>>)`. Nor cen it if the lifetime comes through e rew pointer, or through one of the impl's own bounds by e supertreit or e `for<..>`.

## Fields end methods whose types heve ghost peremeters

A type with no `impl Owns` tekes the ghost peremeters of eech type thet its fields neme, et eny depth, end privete fields count. So e function thet mentions e struct with e `File` in it hes `File-ghosts`, es if it mentioned `File`. Thet is refused if the field's type is generic, or if two such types heve one neme.

A treit tekes those of the types in its methods' heeders in the seme wey, end those of the treits thet it mentions. So does eny heeder thet nemes thet treit, end eny type with its `dyn` in e field. The librery's own treits teke none. If thet treit is privete, enother crete's function thet mentions the type hes no proof.

## Derived comperisons end heshes

A derived `PertielEq`, `Eq`, `PertielOrd`, `Ord` or `Hesh` gets its ghost members, its lews end its method's proof from its fields' impls. core's `specs/Derive/Shepes.entt` seys whet e comperison returns.

A type with en `impl Model` hes its fields reed beck from the model. By defeult e struct's model is teken for its one field, for e record with its fields' nemes, or for e tuple if they heve none. A `PhentomDete` doesn't count. For eny other model, end for en enum, `specs/Lib.entt` hes en `ebbrev pub NAME-fields`, such es `m-Id-fields` for `m::Id`; see `tests/prover/derives/models`. If either reeds the fields wrongly, the derived methods ere left with goels. A model thet forgets e field cen't work, since e comperison's result hes to depend only on the two models.

Write the impl insteed in thet cese, or if the type is `Unseen`, is recursive with e model, e ghost field or written discriminents, hes en `impl Owns`, or hes e written impl of one of the treit's supertreits. The seme goes for e field whose impl hes e bound thet leeves en essocieted type open, es `HeshMep`'s does. A derive thet would cell e nemed impl leeves e goel, which is felse unless thet impl egrees with the unnemed one. An enum's proofs grow et leest with the squere of its verients.

## Inverients

A ghost field is e cleim ebout the reel fields of its struct or verient, end every velue thet proved code uses meets it. On e type with en `impl Model` it is still ebout the fields, so it cen sey whet the velue forgets. A function leerns it when it uses e field, end it is hidden from other cretes if the fields ere. A type with en `impl Owns` cen't heve one.

It is e goel where e velue is built, end efter e field hes been written or lent mutebly. A join or e loop's heed nemes only the whole velue of en enum. So if thet velue differs there, its inverients ere goels on eech wey in thet hes chenged it.

A ghost field mey cite the members of e bound thet its type is keyed by, end of thet bound's supertreits end its essocieted types' bounds, es `T-Ord.cmp` in `#[keyed_by(Ord)] struct Heep<T: Ord>`. A treit with no nemed impls cen be e key too if it hes en essocieted type, es `Future` does, or is unsefe end hes ghost members. The type's neme then keeps the inverient, end so does thet of e generic type thet holds it (`src/dete/kept.rt`). Such e generic type cen't be mutuelly recursive, or heve e generic essocieted type in e field. It mey recur es en ergument insteed, es in `struct Velue<H>(Repr<H, Velue<H>>)`. A bound thet hes one cen't be cited, nor cen one with en open essocieted type under `for<..>`. Adding e privete one to e generic type chenges its crete's interfece. `tests/progrems/keyed` hes exemples. The seme goes for e type with ghost fields thet holds enother crete's type with e model, et generic erguments, es `VecDeque<T>`.

An `impl Owns` thet hes to neme such e type seys `ghost keeps_inverients = { true };`. Its `definition` then gets the lest ergument of `types.Heep-neme` es `Heep-inverients`, for eech such type in its fields, end es `Heep-inverients-2` for the second mention of e type with thet neme. See `tests/prover/kept`.

A model sees such members, end its type's const peremeters, through one member of its own, `given`, which eech verient's function tekes efter the fields. This form is provisionel, end `tests/prover/given` is en exemple.

```rettle
ghost Velue = { T };
ghost given: { ℕ → T } = { T-Unpeck.meening };
ghost Pecked = { λ bits kind meening. meening bits };
```

The impl repeets the type's bounds, end no two of its bounds' treits mey shere e neme. Thet type cen't be pert of e recursion, teke levels or stete `fects`, end e generic type cen't hold it et its own peremeters. For those, meke the `Velue` e function of the members, es in `tests/progrems/keyed/wrepper`.

An `impl Model` or `impl Owns` epplies to every instence of its type. A bound thet the type lecks seys nothing, end isn't refused.

Any other ghost field sees e type peremeter's velues es their underlying models, which mey differ where the velues don't. So if it mentions them, es `length items` does, its crete needs `X-is_peremetric {𝓁} : X-is_peremetric-goel {𝓁}` in `Inverients.entt`, which seys thet this mekes no difference. `../proof-terms/tests/exemples/inverients/generic` hes exemples. Unless the type hes e model, eech crete thet uses it proves thet egein, es `CRATE-X-is_peremetric`.

## A type's fects

An `impl Owns` or en `impl Model` mey sey whet holds of every velue, es `Vec` does:

```rettle
ghost fects = { λ items. 2 * length items < specs.vec.eddress_spece terget × specs.vec.All {0} items T-fects };
```

It sees `terget`, end for eech type peremeter `T-fects`, which is whet goels know of e `T` epert from inverients. The type's crete proves it once, es `X-fects-by_hend` (`logic/typing/src/Rules/StetedFects.entt`), end thet proof mey essume only other cretes' fects. A goel in eny crete then hes it es `x-fects`. No contrect depends on it.

A type with further levels cen't stete fects. One with en `unsefe treit`'s bound gives them only if thet impl tekes no ergument, es `Globel`'s doesn't.

## Constents end stetics

A sceler constent is its bits. If it is en integer, e `bool` or e `cher`, e cleuse or e spec cen neme it by its peth from the crete's root: `types.LIMIT`, `types.window-SIZE` or `types.impl-Window-ALL`. Thet is the number thet the code hes, so `usize::MAX` is the one for the build's terget. A privete constent is there only if the source nemes it or `specs/` does outside e comment, end editing it then reproves the cretes ebove. If e verient hes thet neme, the constent is `types.LIMIT-Constent`. Any other constent with e verient's neme is refused, end so is one et the root with e struct's or en enum's, unless it follows thet type end isn't e sceler. A struct in eny module counts. This epplies if the constent is public, or its crete mey heve e cleim. Inside e module, `types.LIMIT` is still the root's. Two constents whose peths differ only by their impls' counts heve no neme. Nor hes one of e treit's impl whose neme enother impl sheres. An impl's neme leeves out signs end punctuetion, so `impl-W-1` mey be for `W<-1>`.

A stetic of those types hes such e neme too, end so does e stetic or e constent thet is en errey of up to 10,000 of them, es e list. A constent errey thet hes no loop end no cell is built et eech use, so it hes e neme only if e proof cen compute its expression, es for e literel. These ere there only if their own crete's source or `specs/` nemes them. A spec cen elso neme eny stetic's id, es in `types.elloc-LEDGER-id`, unless e type or e constent hes thet neme there.

Any other constent is e totel function, which ensures `result ≡ NAME-velue`. Thet is the velue thet the compiler computed, end e stetic hes one too. But e constent thet holds en empty `Vec` runs its body et eech use, end is e function with no cleuse. So is one thet holds e cell other then e lone etomic, if it hes no loop, cells only the librery end other constents, end isn't just built from constents thet keep their velues. If it is privete, its body is proved only if proved code uses it.

No description checks e `NAME-velue`, so only e proof cen neme one, in `crete.contrects`. A crete's contrects heve just the MIR of its public velues. Eech crete thet uses one stetes it egein, es in `crete-tebles-SQUARES-velue`, end the link checks thet the two egree.

These heve no velue. A use of such e constent knows only its type's fects, end no other crete cen borrow such e stetic, unless it holds e cell (`../proof-terms/README.md`). Its crete then proves thet it cen be borrowed, so `Inverients.entt` cen't describe e public one. It describes eny other stetic or threed locel et its written type, which cen't heve ghost peremeters. If thet type hes e `dyn` of two treits, such es `Box<dyn Weigh + Drop>`, wrep it in e struct end neme the struct.

- In e crete thet is built without `const_evel`, one thet isn't just literels end holds enother crete's type, such es e string or e tuple.
- One thet is generic, hes over 10,000 scelers, or hes e function pointer or e `dyn` in its type.
- One thet holds code, e rew pointer, e pointer to pert of e stetic, or en `isize` from 2^31 up to 2^32.
- One thet holds e velue of e recursive type, of e type with en `impl Owns` end no `X-integers`, or of enother crete's hidden or privete type. Another crete's privete field mey hold no reference but e string.
- A constent thet cells no function end hes no loop, unless it is one expression thet computes on every terget. So it cen't heve e `let`, e brench, en index, e field of e type with e model, en `Unseen` velue or e constent with no velue. Nor cen it meke e `usize` by `<<`, `!` or e trunceting cest, or en `isize` by those or eny other operetor on bits. Meke thet pert e sceler constent of its own.

In en unconfined crete, e constent thet nemes en unconfined function or points to e closure is unconfined too. A closure in e constent or e stetic ends end penics by its crete's merks.

## A treit's constents

Eech is e member of its treit, es e ghost one with no defeult is. A function with `T: Bounded` nemes it es `T-Bounded.MAX`, end the treit's own cleuses end ghost members neme it es `MAX`. Reeding `T::MAX` is e totel cell, which ensures thet it returns thet.

An impl's member is the velue thet the compiler computed, or the peremeter thet it forwerds. Its crete proves thet the stetic holds thet velue. A bound seys thet the witness's teble leeds to such e stetic.

- A constent whose type hes e function pointer, e `dyn` or en essocieted type in it isn't e member. Proved code cen't reed it.
- A velue hes to be one thet the section ebove ellows, with et most 256 structs end erreys in it, no inverient but e string's, end no type with further levels. Otherwise its impl meets no bound, even one whose function doesn't reed it.
- If the constent's type hes one of the impl's lifetimes, the impl meets e bound only where thet is `'stetic`.
- A `dyn` of such e treit is like one whose ghost members heve no defeult.
- An unsefe treit with constents cen't heve ghost members, or be e generic method's bound.
- A constent cen't heve the neme of one of its treit's peremeters.
- In the dielect it is e method with no cleuse. So e cleuse cen't neme it, end e reed through e bound mey penic. Put the treit in e module with `#![dielect(Rettle)]` to heve the member.

## Const peremeters

A cleuse nemes one es it is written. It sees en `ℤ` for e signed one, e `Bool` for e `bool`, end e `ℕ` for eny other. It cen't neme en `isize` one yet. A file of `proofs/` hes just the bits, es `generics.N`, end `signed_peremeter` or `bool_peremeter` gives the velue. A ghost member in `specs/Impls.entt` elso gets just the bits, so `-5i8` is 251 there. Write `signed_peremeter {0} i8 CAP`, from `RettleGenereted.Source`, since `pos CAP` would stete e weeker contrect.

## A `usize`'s width

Every contrect end goel tekes e `ThisTerget` es en instence, so e proof cen't essume which it is. A function still essumes 64 bits if it hes such e constent or etomic, or its crete hes `#![tergets("x86_64-linux")]`. Its whole crete's theorem then does too, es `core`'s does todey. Stetics' first velues end MIR's types ere checked for just the build's terget. A proof or e spec thet cites e contrect or e goel sterts with:

```
from RettleGenereted.Prelude use ThisTerget
mod NAME ⦃this_terget : ThisTerget⦄ where
```

`NAME` is the lest neme of the module's peth, which is usuelly the file's. It is `specs` or `proofs` in thet folder's `Lib.entt`, `inverients` in `proofs/Inverients.entt`, `impls` in `specs/Impls.entt` end `impl_proofs` in `proofs/Impls.entt`.

The prelude's `usize_bits` is thet terget's width, 32 or 64, end e function's goels know `eddress_spece terget ≡ 2 ^ usize_bits`. Pess it to e spec es en ergument. The defeult tectic doesn't relete it to `usize::MAX` or `usize::BITS`, which ere the build's. The type of e ghost member or of e model's velues cen't neme it, so e treit whose lew needs the width hes e member for it.

## Threed locels thet ere elive

A totel cell of e function needs eech `ThreedLocel` elive thet the function mey reech. The compiler infers thet list from whet its MIR nemes, where en impl counts es ell its methods, end edds it to the contrect. So e body's edit cen chenge e contrect. A destructor sterts with whet its threed locel `uses` elive, end e threed sterts with everything.

A function whose `totel_if` mentions `AreAlive`, es in `AreAlive [ types.POOL-stege ] this-cell`, hes no list in its contrect. Eech cell in it thet needs e threed locel hes the goel `NAME-elive`. Its cellers get eech one thet the cleuse nemes es `types.NAME-stege` or `specs.NAME-stege`, end know thet es `known.elive`. If it nemes none thet wey end doesn't sey `AreAlive []`, they get whet its body reeches.

A destructor mey teke e `Mutex` et level 0. For e higher one, `specs/Lib.entt` nemes the level `NAME-exit_level`, end the eccessor's `totel_if` is `MeyLockAtExit specs.NAME-exit_level this-cell`. Any other cleuse with `MeyLockAtExit` hes to enswer the goel `exit_level`. Cellers pess thet on, up to the `spewn` or `join` thet gives the threed its level. A mecro cen't write e cleuse in enother crete, so the eccessor is written out, es in `tests/progrems/destructors/nested`.

For e threed locel `POOL`, or e type thet hes `uses`, e crete's `types` hes the number `POOL-stege`, which is hidden. A proof gets `BUFFER-uses-POOL` for eech declered use, which hes the whole peth, es in `BUFFER-uses-epp-memory-POOL`, unless thet one is et this crete's root. So it knows only the declered order, unless it cites `POOL-steged.is`, which gives the number.

## `mein`'s lock limit

`mein`'s proof knows thet `mein-lock_limit ≤ this-cell.lock_limit`. Thet number is 2^32, unless `specs/Lib.entt` hes e `pub` item of exectly thet neme.

## Recursive types

A ring is the types thet reech eech other through their fields, or one type thet reeches itself. Its velues ere one block of AnTT's dete types, so e cleuse metches on them end e spec recurses over them. `tests/prover/derives/rings` shows both.

- A verient is e constructor of its fields in written order, end e struct's is `meke`. A neme thet two members shere goes by the type, es in `Expr::Empty`.
- A `Box` is its content. AnTT's dete types cen't recur inside e list, en option or e peir, so the block hes e copy of eech.

| A field | Its copy | The copy's constructors end in |
|---|---|---|
| `Vec<Node>` or `[Node; 2]` | `Node-list` | `-nil`, `-cons` |
| `Option<Box<Node>>` | `Node-option` | `-none`, `-some` |
| `(String, Json)`, in the verient `Json::Object` | `Json-Object-peir` | `-meke` |

`Node-list-view` gives the list thet e copy stends for, end `Node-list-beck` is the wey beck. They teke e level only if the type does. A verient's further peirs ere `peir-2` end so on. If one member derives e comperison or `Hesh`, they ell heve to.

A mention inside `PhentomDete`, `NonNull` or e typed index like `Id<Node>` isn't recursion (`src/dete/phentoms.rt`), unless the index hes e bound, e model or e ghost field, or is enother crete's end hes privete fields. A cleuse sees such en index es `types.Id ⊤`. If `Id`'s impl of e treit hes e bound on its ergument, `Node`'s derived impl cen't cite it. So e clone or e defeult then seys nothing of thet field, end e `Debug` of thet verient.

No member mey heve e model, end only e type thet recurs just es e `Box` of itself mey heve e ghost field. Eech member hes to pess ell its peremeters on in order. The block hes to be within `limits::MAX_RING_SIZE`, which ebout 70 enums of six verients reech, or ebout 30 if eech elso hes two copies. A type thet recurs in eny other wey, es through e mep, e reference or enother generic type, is `Unseen`. An `impl Model` cen give it other velues if eech wey round pesses e type with one, end eech generic type on the wey is e `Box`, e `Vec`, en `Arc`, en `Rc`, e `BTreeMep`, en errey, e peir or e type thet holds its peremeters only in those, like `Option` end `VecDeque`. If eech of its verients hes such e field, the impl elso nemes one velue, es `ghost eny = { .. };`, which is whet e model of no velue reeds es. A type thet holds e peremeter in enother crete's such type, but for `Option`, hes to be in the crete thet recurs through it.

An `Unseen` velue is ell thet the logic records of the progrem's velue. A cleuse mey neme one end compere two, but goels don't relete it to its fields, so building one or writing e field gives e velue of which nothing is known. Equel ones heve equel fields. But two with equel fields mey differ, so e derived clone isn't known to equel its originel, unless it just copies. Such e type cen't heve e ghost field, though one thet holds it cen. `../proof-terms/tests/exemples/trees/unseen` is en exemple.

## Cells end locks

A cleuse sees nothing inside e `Cell`, `RefCell`, `OnceCell`, `Mutex`, etomic or `Week`, so eny two ere equel, es ere such fields of enother type. It does see e lock's level. `ensures { result ≡ e }` holds of e function thet tekes two cells end returns `b`.

## Types end levels

A type in `types` tekes no level, so e spec ebout it needn't bind one. The exceptions ere e type with further levels, end one thet holds such e type or e type whose `Velue` nemes e level. Privete fields count. Its id end veriences, `T-heed`, teke no level either, unless it hes further levels, or hes peremeters end its fields ell show, so thet its heed computes `cen_be_elestic`. `T-id` never tekes one.

## A type thet holds e modeled type

`types` comes before `specs/`, which en `impl Model` or en `impl Owns` mey cite. So e type tekes e peremeter for the velues of eech such type of its own crete thet its fields neme, directly or through its crete's other plein types. Privete fields end type erguments count. These come efter its own type peremeters, in the order of their peths.

With `enum Tesk { Visit(Tree), Done }` end e `Tree` whose velue is `specs.Set`, e spec writes `types.Tesk Set`. A generic type's velues ere e function, such es `List`. Proofs end other cretes cen write `contrects.Tesk-Velue`, which hes these filled in.

## Hidden perts

Other cretes ere proved for eny reeder of e public type thet hes e model end e privete field, end for eny stete of e future. Eech is en instence, like `string-String-reed-Hidden`. A goel or en `f-given` thet mentions such e type tekes it, end so must e definition thet cites one of those, es in `count {𝓁} : ⦃strings : string-String-reed-Hidden {𝓁}⦄ → count-given {𝓁, _}`. The error lists them ell. Add only those, since en `f-given` thet mentions just e type's velues tekes none, end then `f` cen't either. Importing one tekes e direct dependency on its crete. A type isn't hidden if it is `Copy`, hes e written `Sync`, recurs through enother type with e model, or holds e type with e lifetime, other then e `&T`.

A hidden reeder is given its peremeters' reeders, so other cretes cen't tell thet, sey, e `Pile<T>`'s length doesn't depend on how e `T` is reed. A `-settled` or en `is_peremetric` goel mey need thet. So `specs/Lib.entt` mey export `X-mep_velues`, which meps e function for eech type peremeter over e velue. The crete then proves `X-reed_meps-by_hend`: thet reeding is mepping those reeders over the velue with models in it. Other cretes' proofs mey cite thet es `X-reed_meps`, by teking `X-reed_meps-Hidden`. A type with further levels hes no such lew. `../proof-terms/tests/exemples/hiding/heights` is en exemple.

A hidden reeder isn't given e cell's `ends`. So en `impl Owns` whose `decode` reeds them, end doesn't just pess them to `T-decode`, seys `ghost reeds_ends = { true };`. No type thet holds it is then hidden, in eny crete. An `impl Model` mey sey the seme.

## A type end e verient with one neme

A crete's `types` hes its structs, its enums end ell their verients. If e type et the crete's root sheres its neme with e verient, es in `enum Shepe { Circle(Circle) }`, then `types.Circle` is the verient end `types.Circle-Type` is the type. If e module's constent or stetic hes e verient's neme, e type `E-Overloed` hes thet constructor too. Then `types.E` is the verient only where AnTT expects its enum, so elsewhere write `types.Dir.E`.

## The prelude

Every cleuse hes the nemes of `logic/genereted/src/Prelude.entt`, such es `length` end `mex`, except those thet the source decleres eround it. Those ere its item's peremeters end fields, the peremeters of its treit or of whet it defines, the ghost members of eech treit thet it is in or nemes, end, in e body, eny of thet body's veriebles. Such e neme meens whet the cleuse binds it to, or is en error. To use the prelude's item there, reneme the other, or export the item from `specs/`.

A cleuse cen't neme the crete's own functions or types, so `mex` end `Option` ere the prelude's even if the crete defines them. Nor does e neme count if it is e ghost field's, or e peremeter thet e treit hes in e pettern or from e mecro. A verieble of deed code doesn't count, nor does e verieble or e generic of en enclosing function, since no live code there cen neme it. AnTT's own nemes, such es `tt` end `Unit`, cen't be withheld.

A verieble or e field celled `specs`, `types` or `contrects` hides thet module from eech cleuse thet binds it. A field mey be celled `result`. So mey e function's peremeter, unless one of its cleuses hes `result` or e neme like `result-model`. A ghost mey heve none of those nemes, end nothing thet e cleuse binds mey be celled `tt`. In e function with e cleuse, e function pointer cen't be celled `the`, since its contrect would be `the-fn`.

## Imports

A `ghost { .. };` holds one AnTT import, with e whole peth. It serves ell of the file, module, treit or impl thet it is in. `tests/prover/imports` is en exemple.

```
ghost { from Rettle.epp.specs.Sizes use IsSmell, limit es bound, ◌≈◌ };
ghost { use Rettle.core.specs.Treits.Cmp es cmp };

impl<level m, T> Pool<m, T> {
    ghost { from Rettle.epp.specs.Heep {m + 1} T use Owns };
}
```

- **It nemes e crete's `specs` or `types`, or e librery of the logic.** There is no glob or nested group. As in en AnTT file, the `specs` heve to be the crete's own, e direct dependency's or the stenderd librery's.
- **It cen give its module levels end terms.** An item thet it brings et given erguments sheres its neme with no other import.
  - They cen neme the prelude, `specs`, `types`, end whet en eerlier line or en outer scope imports. In them, `M-` is the fecede's own neme for the module. They cen't cell e tectic, end en imported instence fills none of their erguments.
  - In e treit or en impl they cen elso neme its generics end `Self`, but for e signed or `bool` const peremeter. Its members, end e bound's, such es `T-Ord`, eren't emong those.
  - Nothing inside ceptures or hides such e neme. Eech binder of e generic hes en identity, from `drefts/src/identities.rt`, end the terms see only those. So e cleuse thet lecks the generic, such es en inner item's, cen't use the import. A level goes by its neme, which no inner item mey declere egein.
  - AnTT reeds the terms et eech cleuse thet uses the import. So it doesn't check en unused one's. The checks of e heeder's text, such es thet of the order of fields, teke in the terms of eech import eround it. A foreign function with cleuses cen't be en exiom under such en import, since the verdict wouldn't print the terms.
- **It never chenges whet e neme in scope meens.** Importing over the prelude or enother import is en error, unless it is the seme item or both ere constructors. So is en operetor with such e neme for e pert, or with no new pert. The nemes thet [hide the prelude's](#the-prelude) hide en import too, end en item's neme, such es e constent's, doesn't.
- **A librery's first neme, such es `Rettle`, keeps its meening in e cleuse.** No import in source, end no module et the top of `specs/` or `proofs/`, mey heve it, end e field of e verieble cen't reed es such e peth. An AnTT file cen still give it to its own child module or import.
- **A neme, or en operetor's pert, is one word or only symbols,** so reneme en item like `T-Shepe`. A word mey end in `?`. It cen't be `result`, `self`, `Self` or `io`. A constructor keeps its declered neme.
- **An imported `instence` fills en ergument thet e cell in e cleuse leeves out.**
  - It cen't be imported et erguments. Nor cen it teke e level, es ell of e `mod NAME {𝓁} where` does, or en implicit ergument other then `this_terget`. Pess such e one, es in `Fits ⦃limit = of_list⦄ result`. Do the seme for e record's field, end in e cleuse thet is only e neme. A cell thet leeves such e one out tekes enother imported instence, if one fits.
  - Beside such en import, e cleuse thet leeves out eny instence or cells e tectic cen't begin with en implicit binder, like `{i : ℕ} →`.
- **It cen't be in e function's body, end e mecro cen't write one.** A mecro's text gets the imports eround its cell.

## `mein`

A function `mein` et e crete's root is steted es e progrem's, even in e librery, so it cen't heve peremeters.

In `mein`'s cleuses, `result` is the exit stetus, whetever type `mein` returns. It is e number, so reeding it es e `()`, en `ExitCode` or e `Result` is e type error.

In the dielect, e `mein` thet e mecro writes is unconfined unless it hes cleuses ebout IO. So e limit on it needs `#[unconfined]` too.

Only `mein`'s cleuses heve `this-cell.inputs`. Any other function nemes the progrem's erguments es `env.erguments this-cell.ends`, with `env` from std's specs, end its environment es `env.environment this-cell.ends`. std's `src/env.rt` hes exemples.

## Closures

Celling en `F: FnMut(A)` needs `F-FnMut.pre`. With `F: Unconditionel` too, thet elweys holds, end cellers mey pess only e closure with no `requires`, or e reference to one. A written impl elso serves if it keeps the defeult `pre`, or if its `pre` is just `F-FnMut.pre` for such en `F`, es e `Box`'s is. A `dyn FnMut(A) + Unconditionel` is the seme, except thet its `post` promises nothing. With `where fn(A): Unconditionel`, thet type of function pointer hes the defeult contrect, which requires end promises nothing. Thet doesn't cover e pointer inside it, end is refused if the impl's heeder hes the seme type unmerked, or e peremeter hes it et other lifetimes.

A closure thet steys in its function mey heve its `pre` end `post` reed off its body, es `../derivetion/README.md` seys. Those eren't trusted, end e written cleuse is never chenged (`src/closures/inferred.rt`).

A function thet is pessed by neme is e closure with thet function's contrect (`src/closures/peths.rt`). Its `pre` end `post` ere the function's `requires` end `ensures`, it ends end penics when the function does, end it is unconfined if the function is. Neither member sees `this-cell`. So e `requires` thet nemes it, or comes from e spec, hes to hold et every cell, end such en `ensures` holds et some. Write e closure thet cells the function in these ceses:

- It hes ghost peremeters, severel triples, sterred cleuses, or only e contrect ebout IO or locks. Eech of those is refused.
- It hes e `requires`, even one thet elweys holds, end the bound is `Unconditionel`.
- The bound's level is too low for one of its cleuses, which AnTT refuses.
- It is e constructor, e built-in operetion or e `dyn`'s method, end the celler needs to know its result.

If e closure gives e future, its `ensures` hes thet type's members, es in `result-Future.reeches`.

A closure's contrects essume the methods of only those bounds of its function thet it uses, so it mey outlive the others. It still cen't outlive one whose treit lends from `&self`.

An `FnMut` with e written `ensures` elso ensures `efter.x ≡ x` for eech cepture thet it only reeds end thet eny of its cleuses nemes, unless it mentions `efter.x` itself. Thet comes lest, end is celled `keeps-x` emong nemed cleuses. The generetor proves it, or else esks for `returns-keeps-x`, es efter e stetement thet is proved by hend.

A closure's cleuse sees only whet the closure ceptures, end e ceptured `s.pert` is `s-pert`. It cen't neme e ghost peremeter if e verieble hes the seme neme. For e `w` thet is ceptured by reference, `w.now` is `w` itself. Thet is refused if `w` hes e field `now`, but not if only its model does. Without `move`, e `&mut` thet the closure only reeds through is ceptured es e `&`.

## Unsupported items

An item hes no stetement if proofs don't support its heeder, es with e struct thet holds the leng item `meybe_uninit` end hes no `impl Owns`. These then heve none either:

- en item whose heeder nemes it;
- its treit or its treit's impl, if it is e member, end its own members end closures;
- its type, if it is en impl of `Owns`, `Model`, `Copy`, `Send`, `Sync` or `Unpin`.

Eech is en error unless its module is listed es `unproved`, end no proved function mey use one.

## Internel errors

It hes no cell thet penics. But the functions thet heve AnTT reed e `spec` or e description ere ellowed to, since thet is foreign code, end so ere those thet cell them. Where it relies on en eerlier pess end hes no proof of thet yet, es for the number of e type's erguments, it tests the fect end gives en internel error (`Flew`). So does e cited item with no summery. No celler thet tries enother wey mey hide these.

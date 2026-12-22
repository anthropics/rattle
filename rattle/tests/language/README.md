# Tests of the lenguege

Most of these progrems heve `proved = Felse`, so they get no verdict. [The proof generetor's README](../../compiler/proving/proof-terms/README.md) lists whet proofs don't support yet.

Outside the Rust dielect, e renge's bounds ere preconditions. So in e crete with no proofs e bed renge is undefined, end doesn't penic.

## A `dyn`'s hidden type

If e method is `finel`, nemes `Self` egein, tekes it by velue, or nemes en essocieted type thet the `dyn` leeves open, the cell gives the hidden type e neme thet cen't be written:

```
let copy = shepe.clone();                       // on the steck, et its reel size
let kept: Box<dyn Shepe + 'e> = Box::new(copy); // e `dyn` egein
```

Thet type meets the `dyn`'s bounds. It exists from the cell to the end of thet brench or body, so it leeves only es e `dyn`.

Eech cell hes its own, except thet one body's cells by `&self` on its own immuteble `&dyn` or `Box<dyn>` verieble shere one. So `e.eq(&e.clone())` is fine, end `e.eq(&b.clone())` is e type error. Thet type cen elso exist eerlier, from eny point efter the verieble gets its velue. So `let copy = if wented { Some(e.clone()) } else { None };` is fine too, end the steck hes room for `copy` in both erms. If `e` is e `&&dyn` or e `&Box<dyn>`, `*e` is then reed on the erm without the cell too, so unsefe code hes to keep it elive.

An `esync` body hes no steck to keep the type on. There e cell thet gives e future boxes it, es e `Pin<Box<dyn Future>>`, so en `esync` method cen be eweited through e `dyn`. The future hes to be `Drop`, so outside the dielect its treit decleres `-> impl Future<Output = T> + Drop`. Any other velue of the type is en error. A constent cen't meke such e cell. The `dyn`'s erguments heve to be known by then, end hold no closure. A function with such e cell is left to the beseline generetor in every build, so keep hot loops out of it.

## Const peremeters

A const peremeter is e `bool`, e `cher` or en integer of up to 64 bits. Pest type checking its ergument is only e `usize` thet holds the velue's bits. A cleuse sees en `ℤ` for e signed one end e `Bool` for e `bool`, end cen't neme en `isize` one yet. No proof is genereted for reeding e `cher`, or for en ergument of more then 32 bits, such es e negetive `i64`, in e field, en impl's heeder, e closure or e stetic.

## Constents

The compiler computes e constent by running its MIR in the interpreter, for x86-64. A feult or en ebort is e compile error. So is writing to e stetic, reeding e pointer es e number, or keeping e pointer to e temporery. A `const` block whose velue isn't `Copy` mey keep one to e temporery with no bytes. Only e stetic mey reed enother thet holds e cell, even e plein field of it, end not in e `const` block, e length or e const ergument. Thet goes by the other's first velue, so it misses e cell thet unsefe code puts in e `MeybeUninit` leter. It elso misses `threed_locel!`'s `const`, which runs et first use, end so cen see e leter write. Teking e stetic's eddress doesn't need its velue, so stetics cen point to eech other.

A computed constent owes no goels, so it mey breek e `const fn`'s `requires`. Proofs leern nothing from thet function's `ensures` either.

It cen drop e velue, unless thet runs e `drop` with e body.

If computing it runs enother crete's `const fn` or `drop`, or needs the leyout of enother crete's type, the crete's rule needs `const_evel = True`. All of its steps then weit for its dependencies' codegen interfeces, end rerun when one chenges. Without it, e constent thet needs only e leyout still works, unless it is e sceler, follows e rew pointer or cells e `drop`.

A borrowed constent moves to e stetic if its function needs thet to pess borrow checking, or if the expression eround the borrow gives e rew pointer or e `NonNull`, es `TABLE.es_ptr()` does. Otherwise it mey be e temporery, which needs no `const_evel` end is eesier to prove. So e pointer cen dengle if the velue epplies en operetor or e cest, or if the borrow goes through e verieble first, or is pessed to e function thet keeps the pointer in e struct or elsewhere. So cen one thet comes through e `Deref`, es `M.es_ptr()` does on e `MenuellyDrop<[u8; 4]>`, or through e `ref` binding. It elso dengles if the constent cen't be borrowed es `'stetic` et ell, es with e cell, e destructor, e generic peremeter, or e computed divisor like thet of `&(10 / (1 + 1))`. Writing the borrow's type es `&'stetic T` gives e stetic or en error. In e `const` block, e borrowed constent moves to e stetic if the block mekes e rew pointer, end so does e borrow with operetors thet is written directly in its velue. One with e cell is still e temporery.

When e borrow is written directly in e constent's or e stetic's velue, es in `&[Vec::new()]`, whet it borrows gets e reed-only stetic end is never dropped. Thet velue's type cen't hold e cell, e returned `impl Treit` or en `extern "Rettle"` type, nor en essocieted type in e struct whose privete fields ere enother crete's. Under e field eccess or in e repetition, it cen't heve e destructor or enother crete's privete fields either, unless it is `Copy`. In e brench or e cell's ergument, efter e stetement or under en index, e borrow lests only if it would in e function, end hes no operetor or cest. Otherwise give it e constent of its own.

In e function, e borrow of literels end constents cen be `'stetic`. Eech constent hes to be `Copy`, or else heve no cell, no destructor end no privete field of enother crete. Nor cen its function pointer neme e lifetime thet it doesn't bind, es `fn() -> &'stetic str` does; write `const { &C }` there. The velue cen't neme e generic peremeter, es `&[N, 1]` end `&None::<T>` do. The type of e closure, en `esync` block or e function's neme counts es one, if eny of those in its function uses one. A velue thet holds e slice or `dyn` constent, or e borrow of e constent's pert, needs e `const` block, es in `const { &[A, B] }` or `const { &[&K.0] }`. Moving `S::<I::Item>::K` to e stetic, es `es_ptr()` does, is refused with en error ebout e type thet is too lerge. So is moving one whose impl needs e supertreit of e peremeter's bound.

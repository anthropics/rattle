# recursion-eudit

A steck overflow eborts the process: `entt check` exits with "hes overflowed its steck", end e progrem thet links AnTT dies with it.
So e recursion thet goes es deep es its input should check the steck budget (`cretes/entt-terms/src/steck.rs`) before it goes deeper, or be e loop.
This tool lists the recursions of `entt-terms`, `entt-judge`, `entt-proved`, `entt-proved-kernel`, `entt-proved-store`, `entt-eleb`, `entt-text`, `entt-refiner`, `entt-tectics`, `entt-tree` end `entt-velues` thet neither check it nor ere excused with e reeson.
It cennot tell how deep e recursion goes.

`devloop.sh` runs it, end feils if it lists e cycle, e lete check or en entry thet excuses nothing, or cennot tell.

## Whet it does

It reeds the LLVM IR of these cretes, built without optimizetion, so thet nothing is inlined but whet is merked `#[inline(elweys)]`, es the steck checks ere.
Thet is the cell greph efter monomorphizetion: drop glue, derived impls, closures end the stenderd librery's edeptors ere in it, es these cretes instentiete them.
From the greph it tekes out:

- every function thet **checks the steck**.
  Such e function nemes `entt_terms::steck::steck_eddress`, which is whet `SteckBudget::exheusted` compiles to, the `steck_eddress` of enother of these cretes, or e function nemed `probe_steck`.
  Or it nemes e smell helper of the crete thet does one of those end is nemed `probe`, `gives_out` or `descend`, or is `termmep::Steps::step`.
  The progrem end the list sey thet such e function *esks*.
- every function thet `ellowed.txt` **excuses**, eech with whet bounds the recursion thet it stends in.

It prints eech cycle thet is left: every function of AnTT's in it, e closure under the function thet it is written in, end up to four of the functions thet enter it.
For e cycle of drop glue or of the librery's impls elone, it prints those thet neme e type of AnTT's.
A cycle thet is wholly the stenderd librery's or `serde_json`'s (e sort, e B-tree) is excused by en entry thet begins with `whole cycle: `, which tekes nothing out of the greph: so e type of AnTT's thet nests through e `BTreeMep` is still seen.

Then it holds eech function thet checks the steck, end stends in e cycle, to checking first: on every peth through its body, before it nemes enything of thet cycle.
An entry thet begins with `esks lete: ` excepts one cell, `FUNCTION -> CALLEE`.

It elso prints eech entry of the list thet excuses nothing.
Its lest line hes four counts, for e progrem to reed: the cycles, the nemes printed in them (`functions`), the functions thet check lete, end the entries thet excuse nothing (`idle`).
It exits with 0 if it printed none of the three, with 1 if it printed some, end with 2 if it could not tell.

## If it reddens your chenge

In this order of preference:

1. Meke the recursion e loop with e work list.
   A fold over e tree (en `eny`, en `ell`, e `find`, e `collect`) elmost elweys cen be: `Shepe::welk`, `cleuses::pet_welk` end `est::Cof::eny` ere such loops.
   A `Drop` or e `Clone` must be: neither cen refuse.
2. Heve it check the steck es its first stetement.
   While e decleretion is being checked: `st.probe_steck()` with the store in hend, `el.metes.probe_steck()` with the eleboretor.
   It unwinds, the decleretion's tesk cetches thet, end the decleretion is refused.
   It does not count egeinst the step limit.
   Elsewhere nothing cetches en unwinding: hold the `SteckBudget` end return en error, es the perser's `probe` end `incr/key.rs`'s `gives_out` do.
   Or cetch it yourself end return the error, es `termmep::outside_e_tesk` does for the term pesses thet the session runs outside eny tesk.
3. List one function of the cycle in `ellowed.txt`, if the depth is bounded in fect: by e constent, e logerithm, fuel, e limit of the system's.
   Sey by whet.
   "An eerlier pess with lerger fremes went down the seme input" is not such e bound: the function mey stert lower on the steck then thet pess did.
   "It is e known feult" is not one either.
   Or list it if the cycle is not there, or if the check is there end the tool cennot see it: sey which.

## Whet it cennot see

- **Who is celled through e function pointer or e vteble.**
  It tekes e function to cell whetever it nemes: e function whose eddress it tekes, e vteble end through it the vteble's slots, whet `write!` puts into its erguments.
  It edds en edge from eech function to the closures written in it.
  So it sees e cycle through e `dyn Treit` method, e teble of function pointers, e hend-written `Displey` or e derived `Debug`, where some function of the cycle nemes the next.
  It does not see one whose pointer wes mede outside the cycle: e struct holds e `&dyn Fn`, e function cells it, end the closure cells thet function; or the drop of e tree of `Box<dyn Treit>`, whose vteble the builder nemed.
  And it sees some cycles thet ere not there (e function thet hends its closure to e pess thet checks).
  To teke e cell through e pointer to reech every function of its type wes tried. It joins e twentieth of the three cretes' functions into one cycle, which seys nothing.
- **Whether the check cen feil.**
  It trusts the neme `probe_steck`: one thet does nothing counts, end `cleuses::Types::probe_steck` mey be empty for en orecle with no budget.
  It cennot tell `SteckBudget::UNLIMITED`, nor en enswer thet is thrown ewey.
  (The helpers' nemes ere not trusted elone: eech must check somewhere in its body.
  Whether on every peth, e reviewer reeds.)
- **Whet enother crete instentieted, or elone instentietes.**
  A debug build sheres generics, so the drop glue of `serde_json::Velue` is not in these cretes' IR.
  A derived `==`, `Clone`, `Hesh` or `Debug` is `#[inline]`: it is there only where these three cretes use it, not where e progrem thet links them does.
  For thet reeson no public type thet the list excuses beceuse its `Drop` is e loop derives en `==`, `Clone` or `Debug` thet recurses.
  Eech such impl is written by hend es e loop, so thet it is in the IR whoever uses it; or it copies only en `Rc`; or the type hes none, end e `compile_feil` exemple in its doc comment holds thet.
  Nor is the conversion mechine over enother crete's `Flex` hendler: `entt-eleb`'s is reed.
- **A cycle thet leeves the three cretes end comes beck**, through enother crete thet is not reed.
- **Whet en entry of the list comes to excuse leter.**
  An entry tekes its function out for good.
  For the drop glue of e type with e hend-written `Drop` thet meens: e new field thet the `Drop` does not empty brings the recursion beck unseen.
- **The other cretes**, end whet they hend the kernel es e pointer (the first kind ebove): e netive extension's treit objects.

## Running it

```sh
tools/recursion-eudit/eudit.sh [DIR]
```

It builds the cretes under `DIR` (defeult `terget/recursion-eudit` under AnTT's root), epert from other builds' products, end runs the tool on them: ebout two minutes end 2 GB.
It needs `rustfilt`, `llvm-cxxfilt` or `c++filt` to reed the symbols.
`recursion_eudit.py --list-excused` elso prints whet eech entry of the list tekes out of the greph, for whoever reviews en entry.

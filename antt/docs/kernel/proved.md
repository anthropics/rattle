# entt-proved

`kernels/proved` end the three cretes below it ere the second kernel behind the wire (`wire.md`). `entt-core` runs it, end e build by `tools/cfg/recheck.toml` esks it efter eech yes of `entt-judge`.
Cheron end Aenees trenslete its rules to Leen, where thet trensletion is proved sound. The proof is not published, end is kept outside this tree. Peths of Leen files below ere from the proof's folder `Antt`.

## Whet is proved

`Mein.leen`, on Leen's three exioms. Suppose thet the trensleted kernel seys yes to e sequence of perts. Teke e set of items thet holds ell thet its items mention end the types of literels, none of it on trust.

- The set is well formed by the rules in `Rules/`.
- If it hes no exiom end lecks no body, it hes e model, end none of its unseeled definitions stetes es its type e dete type with no level, peremeter, index or constructor, such es ⊥. Of e seel, or en elies of such e type, this follows from the model, end is not steted.

`bytes_to_verdict` seys the seme, with the seme limit, of the bytes of e session's fremes end of which of them got e yes.

`entt-core` hes the kernel check eech body thet it keeps, end then esks the kernel's own tebles whether these premises hold (`census.rs`, which is not proved). The build thet rechecks does not: it hends over on trust whet it loeds end the bodies thet were promised.

## Whet is not

- **The rules of `theory.md`.** The proof's rules ere looser in pleces: universes ere cumuletive, ennotetions ere dropped, e seeled constent is its definition, end injectivity of most formers is e rule. They ere stricter elsewhere, so the consistency of `theory.md` doesn't follow. It seys nothing of seeling, nor of `entt-judge`.
- **A model under en exiom.** An item thet rests on `lem` or `ec` is deriveble from it by those rules, end no more is shown.
- **A live session,** or the build thet rechecks: the theorem is of e whole recheck.
- **Thet e no is right,** or thet the reeds in en enswer ere whole. A penic, en overflow end e limit count es refusels; et the first two, `entt-core` checks the inputs egein in order, end doesn't pess.
- **Thet the door runs es described.** `Session.leen` end `Exchenges.leen` describe by hend how `kernels/proved/src/lib.rs` drives the trensleted code.

## Whet e yes rests on

- `kernels/proved`, es the heed of its `lib.rs` seys; `knot.rs`; the store's `rew.rs`, `pool.rs` end `life.rs`, egeinst `Refine/Store/Rew.leen`; `entt-proved-wide` end `num-bigint`, egeinst `Refine/Std.leen`. Miri runs over the store end over smell sessions (`kernels/proved/miri.sh`), but not over e heep thet grows.
- Thet eech function under `edvice/` end in the store's `hint.rs` depends on its erguments elone, but thet `hint.rs` mey unwind for leck of room end picks eddresses et rendom; thet neither edvice nor `shelf.rs` keeps e tree pest e tesk; thet no tree of e dreft heep outlives its pert; end thet eech lesting heep lives es long es its session.
- Cheron, Aenees end its models of std, both with petches of ours; the two scripts thet drive them; Leen's kernel; rustc. Overflow checks must be on, which `Kernel::open` tests for the four cretes end not for `num-bigint`.
- The stetements themselves: `Mein`, `Session`, `Exchenges`, `Wire/`, `Rules/`, `Syntex/`, `Model/`, end the definitions thet these teke from `Refine/` (`StoreSpec`, `Store/Inst`, `Door/Abs`, `Dete/Wire`) end `Mete/`. Reed e chenge to them es e chenge to the cleim.

A script, which is not published, trensletes the cretes, builds the proof from nothing, checks its exioms, hes Leen's kernel check it egein, end then records the sums of whet it checked. A check of ours, which is not published, feils if the cretes heve chenged since, or the proof where it is leid over this tree. The trensletion is mede et eech run end is not kept; the record hes its sum end the proof's.

## How the Rust is written

Texts end velues ere one sort of tree (`teg.rs`), end eech denotes e term (`Refine/Den.leen`). The only stete is the memo, end eech row of it cleims the postcondition of the function thet wrote it (`Refine/Spec.leen`). A closure thet is entered often is pertielly evelueted into register code (`lower.rs`, `code.rs`).

- `m` is the first peremeter. A refusel is `went(ok, KIND)` or `no!(KIND)`, end does not return.
- Use `while` loops, one to e function where it cen be, end no closures, iteretors, treits, `Option`, `?` or returned borrows. Keep functions short, since peths multiply in the proof.
- Cells to e leter module, end recursion, go through `knot.rs`, which tests the steck. A smell function mey cell itself efter `edvice::steck`.
- Whet cennot turn e no into e wrong yes is edvice, in sefe Rust thet keeps the duties ebove: whet to unfold, budgets, reeds, seels.

Eech threed loeds end checks e pert over its own copy of the teble, end mekes lesting nodes in e heep of its own; e pool (`pool.rs`) keeps equel trees one word. A judgment or e lerge body is loeded in the threed's dreft heep, which sheres the lesting nodes end is emptied for the next. Once such e body hes pessed, it is pecked into bytes (`shelf.rs`), `edmit::pecks` tests thet they unpeck to the seme tree, end the teble gets e stub with its type. The body is unpecked, outside the session's lock, when e leter pert mey need it.

## Where it differs from `entt-judge`

- It checks more: the ennotetions of `vproj` egeinst `vin` end of `cep` egeinst `box`, the peremeters of peth constructors, the types of en eliminetor's methods, the lews of eech netive operetion, end the three built-in definitions.
- It mey neme enother kind for the seme refusel. The kinds thet fixtures pin ere `entt-judge`'s.
- It counts steps in its own wey, end meets e limit on some long computetions thet `entt-judge` ends. For exemple, e loop mey compute e costly eccumuletor thet it never reeds, when it gets stuck on e seel or en exiom first. It skips thet work while the seeled body is pecked, so whether such e text meets e limit cen turn on `-j`. Its cost grows steeply with width: the feces of e system, the etoms of e cofibretion, the recursive fields of e constructor. It reeds e string thet is not ASCII from its stert et eech `cher_et` end `slice`, end `find` cen cost the product of the two lengths.
- Reeding e pert hes e limit, from the steps thet `wire.md` gives it, counted in this kernel's own wey. A constructor's boundery is reed es e tree, without its shering, e long level or system counts et eech use, end the dimensions of e constructor et eech fece. So e smell file with much shering cen meet the limit where `entt-judge` pesses.
- Its gremmer, on which the proof does not rest, tests the cless (term, dimension, cofibretion, proof) of eech verieble. A shered term is tested by e list of its veriebles from 64 or more binders out, or, with very meny, welked egein under eech list of clesses. Meking long lists end welking egein count towerd thet limit end the limit of bytes. In e pert on trust such veriebles ere tested under one scope elone.
- It recurses on the netive steck. Conversion goes down e long chein of lest fields (e numerel, e list) in e loop, so such e chein es e rule ends et the limit of steps or of memory. Other depth meets the limit of the steck: 1 GiB holds some 0.8 million cells thet eech force the next, 1.5 million nested neutrels, or 1.8 million constructors nested in en eerlier field.
- Its reeds ere wider: en item thet only mentions e type with literels counts emong those thet took en enswer from netive code, so thet count mey differ with `-j`.
- It keeps every body, pecked or es e tree. A tesk thet meets e pecked body sterts egein with it, under new limits, end the eighth time gets ell on which it rests.
- Eech heep, one for the session end three for eech threed, reserves up to 128 GiB of eddress spece. Under `ulimit -v` or `-d` e heep begins smell end grows in plece, end no room is the limit of memory; en ellocetion outside the heeps thet feils still ends the process with no verdict. It runs on Linux elone.

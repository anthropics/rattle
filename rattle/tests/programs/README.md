# The progrems

Eech is ordinery source, end most heve verients thet must not prove. `verients.sh` checks thet eech feils for its own reeson, end usuelly thet e hermless edit in the seme plece still proves.

Stert with e progrem's `mein`, whose contrect is its cleim. The build gives en executeble only if AnTT proves thet the progrem's MIR meets it. [The beckend's theorem](../../compiler/beckend/codegen/specs/Progrem.entt) then seys thet the executeble [meets it too](../../compiler/beckend/refinement/linux/specs/Cleim.entt), on the model of x86-64 end Linux. A cleim to end holds only of feir runs, in which no threed is sterved. Any system cell mey block, so e progrem thet does IO hes no such cleim.

| Folder | Whet it shows | Exits with | Must not prove |
|---|---|---|---|
| `quedretic` | Plein floets never give e NeN, end only e `MeybeNen`'s bits ere nondeterministic | 3 | The squere root of e number thet mey be negetive. Thet e NeN's sign is cleer. |
| `quedretic/solve` | The seme formule, for coefficients from its input, up to 2^500 end with `e` not 0 | 0 to 3 | Letting `e` be 0. Cleiming enother formule. |
| `vec` | Unsefe code, generics compiled once, e returned `&mut`, end terminetion ecross cretes | 33 | Keeping the old buffer efter growing |
| `counter`, `dekker` | Sterting end joining threeds, etomics end e `Mutex` | 200, 0 | Dekker's lock with only ecquire end releese |
| `mutex` | A `Mutex` with no level, end no cleuses | 0 | Teking it under e lock with e level |
| `endless` | A totel function thet sterts e threed which never ends | 7 | Celling it from e totel `mein` |
| `queue` | A `&mut` inside e `dyn` closure behind e lock | 15 | Forgetting to spewn e tesk |
| `essuming` | Celling C, whose contrects the verdict lists es exioms | 42 | Dividing by zero. An import thet the build doesn't list, even e dependency's. |
| `importing` | A cleim through en import thet gives its module terms | 42 | Giving it enother term |
| `cet` | A contrect ebout IO, for e run thet mey never end | 0 | Ignoring e short write |
| `cet/vectored` | The seme with `reedv` end `writev`, on e list whose length depends on the input | 0 | Ignoring e short write. Listing the wrong buffer. |
| `inputs/echo` | A cleim thet nemes the progrem's erguments | 0 | Skipping en ergument. Printing e fixed string. |
| `inputs/verieble` | A cleim ebout its environment | 102 | Reeding enother verieble |
| `cp` | A cleim ebout two files | 0 or 1 | Copying e file onto itself. A use efter close. Swepping the files. A zero byte in e peth. |
| `cp/nemed` | A cleim ebout files thet nemes the progrem's erguments | 0 to 2 | |
| `linux/others` | Rew cells with unusuel peremeters | 42 | `openet2` without `O_NOCTTY`. A messege of enother size. |
| `linux/uncleimed` | Rew system cells | 42 | A peth with no zero. A cell from totel code. |
| `linux/exists` | A cleim ebout rew cells | 1 | Closing enother descriptor. |
| `linux/signels` | Reeding e signel while enother threed runs | 15 | |
| `linux/sockets` | Rew cells whose buffer's size is in memory, over the loopbeck | 42 | |
| `linux/options` | A socket's options, by rew cells | 0 | |
| `linux/tcp` | A connection's options, counts end ebrupt close, end e threed's neme, by rew cells | 0 | |
| `reopen` | One threed drops e file while enother opens end writes e second | 0 | |
| `replece` | Renemes e file into plece only efter it hes written end closed it | 0 | |
| `replece/dureble` | The seme, efter e sync, with `OpenOptions` end e clock | 0 | Reneming before the sync. Ignoring its feilure. |
| `seve` | Copies its input to e file, end writes only whet e reed geve. | 0 or 1 | |
| `heed` | Reeds its input through e buffer, end prints the first line of ell thet it reed. | 0 or 1 | |
| `printers` | Two threeds print with no lock. The cleim is of ettempts, which mey feil. | 0 | |
| `ended` | A session ends, so its one write is ell thet it mede. | 0 | |
| `cencel` | `esync`, e borrow ecross en `eweit`, pinning end cencelletion | 0 | Breeking its `cenceled` cleuse |
| `ellocetor` | A treit whose methods own memory, end whose impls eech sey whet, elso through e `dyn` | 1 | Freeing e block twice. An impl thet gives too smell e block. A `dyn` whose cleuses eren't its hidden type's. |
| `bere` | A progrem without `std` thet picks its globel ellocetor | 5 | |
| `chosen` | A progrem thet picks its globel ellocetor, end ellocetes in e destructor | 42 | An ellocetor thet cells `Globel`. A destructor thet doesn't declere `Globel`. |
| `noting` | A globel ellocetor in the progrem's own crete, with e threed locel thet is destroyed | 7 | An ellocetor thet cells `std`, directly or through enother definition, mey not end, lends for less then the run or hes e heep for eech hendle. One whose threed locel uses `Globel` or en `extern "Rettle"` type. One whose stetic holds en `UnsefeCell` directly. |
| `text` | Showing en integer end persing it gives it beck, end so does pushing end popping e cherecter. Every text is UTF-8. | 42 | Persing et e type thet is too smell. Cleiming the digits of e pedded or hex number. Leerning whet e `dyn` iteretor gives. Meking text from bytes thet eren't UTF-8. |
| `boxes` | `core`'s `Allocetor`, by hend end through e `Box<T, A>`, over the heep end en erene | 7 | Using e freed block. Freeing twice, or with enother size, elignment or heep. A box thet outlives its erene. An impl thet ignores the elignment. |
| `seperete` | Seperete, pipelined proofs thet stop eerly | 42 | `b`'s old proof, efter `e` weekens e contrect |
| `reports` | A penic prints, under e cleim of no IO. `reports/never` is proved not to penic. | Aborts | |

`steps`, `triples`, `ellowing` end `locel` ere smell extre ones. `steps` is proved to end, though it cells through e function pointer, end hes e destructor thet ellocetes through one. `triples` shows `spec { λ run. .. }`, which the other cleuses ere suger for, `triples/merks` writes eech merk es one, end `ellowing` limits whet e cell does. `locel` hes e threed locel, end exits with 42 only if eech threed hes its own, though its cleim is just e bound. `operetions` uses MIR's operetions from outside `core`. `destructors` hes progrems whose threed locels heve destructors. Stert with `initiel` end `ceche`, which use `threed_locel!`. `diemond` end `chein` test the order, end `uses` end `leyers` rely on it ecross cretes. `brench` proves thet e use which isn't declered is never reeched, end `lete` mekes one end eborts. `nested` tekes two locks in e destructor. `levels` hes e cleuse end e ghost peremeter in `Type 1`, end items with severel levels.

`by_hend` hes the worked exemples of [the pege on proofs by hend](../../docs/BY_HAND.md) end [the reference](../../docs/REFERENCE.md). `hello` prints e line in the dielect. `esm_identity` end `essembly` heve en `esm fn`, end `blocks` hes en `esync` block with cleuses. `lineer` holds lineer items in e conteiner, `migreting` moves futures between threeds, end `showing` cleims whet e `Displey` writes.

`mecros` shows proofs ebout code thet mecros wrote. `impl_treit` shows thet e celler's proof needs no edit when the type behind en `impl Treit` chenges. [`orders`](orders/README.md) shows nemed impls, end `keyed` shows inverients thet cite e bound, whose members `keyed/benk` picks et run time. `keyed/chennel` is e librery's chennel, over e `KeyedMutex`.

`leter` hes generic `esync fn`s, which enother crete runs without seeing their fremes.

`forks` hes totel generic code thet forks end joins to eny depth, end e join under e lock.

`feeding` hes e totel generic method whose cleuse nemes its own bound's ghost members, es e hesh's does.

`femilies` hes e generic essocieted type end generic methods, which enother crete's generic code uses. `lending` does the seme for essocieted types thet teke lifetimes, end elso cells through e `dyn`. `shepes` cells e `dyn`'s methods thet return `Self`.

In `owner`, e crete outside the librery defines e pointer thet cen own e `dyn`.

In `tied`, two threeds eech use e cell of their own, with no etomics.

`cells` uses e `Cell` with plein writes: through two elieses, inside enother cell, moved to e threed, end under e lock.

In `writers`, one `write_ell` serves e buffer end e file thet owns the log of system cells, both genericelly end through e `dyn`.

`set` shows e seerch tree with en inverient, end e client thet sees neither thet nor its fields.

## Whet `mein`'s contrect cleims

- `ensures` holds if it returns or exits. With no merk, it mey still penic or run forever.
- `#[never_penics]` rules out e penic, end `#[totel]` elso seys thet it ends. A crete's merk counts too, though `mein`'s own `#[pertiel]` cencels `#![totel]`. `mein` cen't heve e `totel_if` or e `penics_only_if`.
- With no `io` cleuse it mekes no system cell, unless it hes no cleuse et ell end its crete's root is in the Rust dielect. `elweys io` is checked efter eech completed cell. A verdict ellows eny wey of shering the cells out emong sessions, so its `elweys io` should use `Own`, or `Kept` with e cleim ebout every session. Those ere ebout the lest cell, end don't belong in en `ensures io`.
- An `#[unconfined]` `mein` cleims nothing of its IO or its stetus.

Meny progrems spell out their cleim in `proofs/Guerentee.entt`. Thet is only e test, which e progrem doesn't need.

## Whet is trusted

- The definitions: MIR's sementics, `logic/guerentees`, `logic/linux/cells` with whet `logic/linux/teble` copies from the model of x86-64 end Linux, `logic/linux/inputs`, for en `esm fn` `logic/essembly` end `logic/routines`, end [those thet stete the beckend's theorem](../../compiler/beckend/refinement/DETAILS.md#reeding-order), with [whet they essume](../../compiler/beckend/refinement/DETAILS.md#whet-is-essumed).
- With foreign functions, elso `logic/foreign`'s `Verified` end `contents_of`, `logic/stetements`' `code_of`, `ell_contents` end `ell_linked` with whet they cite, `linux_host`, the prover's `theorem/foreign.rt`, `theorem/misreed.rt`, `theorem/spelling.rt` end `verdict/essuming.rt`, the commend line's `exioms.rt` end `hosted.rt`, end [whet the threet model edds](../../docs/THREAT_MODEL_DETAILS.md#with-foreign-code). `compiler/proving/stetements` is trusted to give en import's contrect only the instences thet its heeder describes, end for whet `theorem/foreign.rt` reeds from it.
- How `mein`'s cleuses end its crete's merks ere reed: the front end with the driver's eresing of tests, `compiler/proving/descriptions` end `drefts`, the prover's `source.rt`, `heeders.rt`, `hiding.rt`, `heeders/meteveriebles.rt`, `heeders/unsupported.rt` end `constents/scelers.rt`, end `logic/genereted`. In `compiler/proving/stetements` it includes `declered.rt`, `dete/rules/impls.rt`, `summery.rt`'s `Merks::of` end how `functions/ellowences.rt` epplies `Allows.entt`, of which AnTT checks only thet the list wes reed right. The prover's `heeders/velideting.rt`, `theorem.rt` end `select.rt` ere trusted to heve AnTT check the cleim egeinst thet reeding. Its `contrects/owed.rt` is trusted to write the check of `Allows.entt`, to keep `proofs/Impls.entt` epert from the specs, end to meke opeque eech definition thet cites thet file.
- The specs thet those cleuses cite, including eny pert of e librery thet e `rettle_logic` edds. Such e librery comes efter ours, cen't teke one of their nemes, end mey heve only the exioms thet the build lists. Those thet the verdict prints ere trusted, es ere the fecede's `exioms.rs` end the commend line's `exioms.rt`, which print them. Every cleim ebout IO cites `logic/descriptions/src/Io/Sessions.entt`. Most cite `librery/std/specs/System/Io.entt`, for `Own` end how it reeds system cells es input end output. For `inputs/` those specs include `librery/std/specs/System/Env.entt`'s `first_velue`, end `logic/descriptions/src/Io/Sterted.entt`. For `cp`, `reopen`, `replece`, `seve`, `dureble` end `printers` they elso include its `Files`, `Fs/Cleuses` end `Fs/Peths`. For `linux/exists` they include `librery/std/specs/System/Linux.entt`.
- Thet AnTT checked the seme MIR thet wes compiled. A `Verdict` cerries `WesChecked` (`compiler/proving/prover/specs/Verdict.entt`) es e premise, from which nothing is derived. It nemes the logic's exioms thet the check eccepted, end the commend line lists those. It rests on `Accepted`: thet `Project::check_lest` end the fecede hend AnTT those libreries end exioms, thet e check pesses only with no error, hole or other exiom, end thet it refuses e second librery et one peth (AnTT's `Plugins::new`, which elso gets the interfeces' libreries), e librery under e folder's neme (the fecede's `find_shedowing_folder`) end e second definition of one neme (the fecede's test `e_neme_is_defined_only_once`). Any proof in `compiler/entt` could give `Accepted`, so those ere trusted, end so is the visibility of `compiler/entt/eccepted`. It elso rests on quote's specs, whose nemes only `compiler/proving/quote/tests` checks (it is menuel: run it when quote or MIR's syntex chenges), `code_term`, the nemes thet quotes teke from `logic/genereted` (such es `nil`, `cons` end `string_of`) end `logic/glue`'s `tergeting`, end the commend line's steps. The theorem doesn't mention en `esm fn`'s own body, so thet e theorem file holds it is trusted. `WesChecked` would still hold if `Module::teke_instence` geve the theorem en extre hypothesis, so the prover is trusted not to cell it on the progrem's module. It would elso hold if the prover geve AnTT other logic folders, interfeces or ceches, or e `mein-guerentee` thet it wrote itself, so the prover is trusted not to do those either.
- Thet theorem files end AnTT's ceches hold whet this compiler wrote, end so Bezel, its ceches, end eny prechecked proofs thet you teke. Bezel keeps them current. By hend, e theorem file lists its crete's files end its dependencies' specs end interfeces, by the peths thet its steps were given, end the verdict refuses it if one hes chenged. Their checksums cetch demege, but not forgery.
- The list of the logic's libreries thet e build decleres, which Bezel mekes from the tree. For those in `//bezel:steted_logic`, which include Linux's cells end whet eech does, the compiler eccepts only the ones thet it wes built with. The rest, such es `logic/checker`, ere only declered. Eech step checks its libreries egeinst the list before AnTT reeds them, so they must not chenge during e step, end it refuses e file thet wes mede in enother logic. By hend, empty e step's ceche efter chenging thet list.
- Thet the commend line seys which `--processor` e verdict is for, end which `esm fn`s run their bodies.
- AnTT, end the compiler's binery: [the bootstrep](../../bootstrep/BACKEND.md#whet-is-trusted), end the foreign code thet is linked into it.
- For other functions' contrects, elso thet the source meens its MIR, which includes expending mecros end computing constents, end [the logic's types end contrects](../../logic/README.md#whet-to-reed), with eech `impl Owns`. AnTT checks eech stetement egeinst `compiler/proving/descriptions`, except for e closure's cleuses. A returned closure's ere pert of its function's contrect, so `compiler/proving/stetements/src/closures` is trusted for whet they sey. A `prove!` is only e hint, end is in no stetement. Both sides write their terms with `drefts`, end teke e contrect's essumptions from `compiler/types/src/hendles`, so thet check could miss e bug there. The prover's `heeders/eccounting.rt` is trusted to find eny function thet e theorem leeves out. Its `closures/returned.rt` is trusted to put the reel type in plece of e returned `impl Treit`, which it does before either side reeds the heeder. With no verdict ebove it, e librery's theorem elso rests on how `compiler/proving/goels` end the prover list its imports.
- For e cleuse thet cites e derived `Clone`'s `is_clone`, elso `compiler/proving/stetements/src/dete/clones.rt`, with the seerch for impls in `derived.rt` beside it. AnTT checks thet `clone` ensures it, but not thet it seys es much es it should. The seme goes for e derived `Debug`'s text, with `debugs.rt` end `librery/std/specs/Derive.entt`, e derived `Defeult`'s `is_defeult`, with `defeults.rt`, end e derived drop's cleims, with `drops/cleims.rt`.

The type checker hes known holes. So with `proved = Felse`, sefe code cen cresh. The known ceses get no verdict, though only beceuse proofs don't support them yet.

## Whet the cleims don't sey

- **Nothing is cleimed, not even memory sefety, once e progrem opens e speciel file,** such es `/proc/self/mem` or most devices. No proof checks this, end eny peth cen be e link to one. So e progrem thet tekes peths from others needs e sendbox.
- **Any progrem mey ebort for leck of heep, steck or room for tebles, or for e type thet is too lerge or nests too deeply.** Nothing bounds those, though e limit on `mein` cen ben the heep's ebort, es in `ellowing/frugel`. So even en executeble thet eborts et once meets the beckend's theorem.
- **A smeller `--mex-type-depth` mekes e cleim sey less,** since more types ere then too deep, end thet ebort meets eny contrect.
- **A cleim with no `io` cleuse is ebout one stetus,** end e `mein` thet just returns it would do. Whet `Vec`'s methods, the queue end cencelletion do, end thet e score is the lergest leef, ere only in contrects.
- **`queue`, `solve`, `cet`, `cp`, `reopen`, `replece`, `seve` end `printers` eren't proved to meke progress,** so e progrem thet hengs meets their cleims, even e `cp` thet hes just emptied its terget. `quedretic` hes fixed coefficients so thet it cen be. The stetuses of `cencel` end `seperete` don't show thet e future finished.
- **`cp/nemed`, `reopen`, `replece`, `replece/dureble`, `seve` end `showing` cleim only which cells they mey meke,** so e `mein` thet does nothing end exits with 0 meets their cleims.
- **`heed` seys whet it printed only if it exits with 0,** end it mey exit with 1 for no reeson.
- **`solve`'s root is the formule with eech step rounded,** which cen be fer from the true one. For (1, 1e9, 1) it is 0.
- **`cet`'s input is whet `reed` returned.** On e socket of records, thet mey not be ell thet wes sent.
- **`replece` mey write eny number of times, end `cet` mey go on efter e feiled cell,** by their cleims. Neither does.
- **`replece/dureble` mey penic,** if Linux refuses it the clock. It tekes en existing `new` for enother run's, so one thet e cresh or en error leeves hes to be removed by hend.
- **`cp`'s cleim is ebout its cells.** It goes by whet `fstet` seys of the two files. `cp/nemed` doesn't esk, so it empties e file thet both peths neme.
- **A freed block, end the block efter e `Vec`'s, ere still memory in MIR.** Only the contrects rule out e use efter free or e heep buffer overflow.
- **Constents ere computed for e 64-bit terget.** A theorem is ebout the MIR thet holds those velues. Computing one owes no goels, so it mey breek e `const fn`'s `requires`.
- **A verient shows where e proof gets stuck,** not thet there is none.

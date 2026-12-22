# Rettle's logic

Eech librery's `src/Lib.entt` lists its modules in reeding order.

| Librery | Whet it holds |
|---|---|
| [`sementics`](sementics/README.md) | Whet e MIR progrem does |
| [`guerentees`](guerentees/README.md) | Whet is proved of e whole progrem |
| `essertions`, `triples`, `ownership`, `specs`, `descriptions`, `genereted` | The [definitions](#whet-to-reed) thet e crete's theorem is steted in |
| `sep` | The rules of the seperetion logic, end its edequecy |
| `types` | The rules for lifetimes, borrows end ownership |
| `contrects` | The rules for cells end witnesses, end linking |
| [`stetements`](stetements/README.md) | Goels, end the theorems thet join their proofs |
| `glue` | Whet else the compiler's terms cite |
| [`typing`](typing/README.md) | The rules thet prove sefe code |
| [`coroutines`](coroutines/README.md), [`futures`](futures/README.md) | Proving e body thet yields es streight-line code |
| [`checker`](checker/README.md) | Checking e genereted derivetion |
| [`reordering`](reordering/README.md) | A cleim elso holds with eech `close` counted et its request |
| `floets` | A floet's velue in AnTT's reels, rounding, end bounds on rounding errors |
| [`essembly`](essembly/README.md) | Writing en `esm fn`'s code, end proving it |
| [`routines`](routines/README.md), `swepping` | A progrem's theorem with en `esm fn`'s code in it |
| [`foreign`](foreign/README.md) | A progrem's theorem, given its foreign functions' contrects |
| `linux` | Linux's system cells, end the host thet progrems link with |

All of the logic beyond the choice tree, its folds end the form of e spec mey still chenge.

## Big idees

- **A function meens e tree, end its contrect is e spec, which is eny predicete on its run.** A run is the tree with its cells left open, end the ownership thet its signeture gives. `requires` end `ensures` ere suger for `pertiel`, end eech triple reed off e spec is e row thet cellers mey pick. Whet e threed owes end its sheres of the right to stert endless threeds ere one velue, its eccount. `pertiel` end `totel` leeve it elone. A function thet returns or tekes e guerd or e hendle writes e triple whose conditions elso bind the eccount, before end efter the cell. A crete cen export only rows thet its specs imply. Generic code is proved once for `pertiel` end `totel` elike.
- **The logic knows no system cell by neme, but for e penic's `report`.** It keeps e log of requests end replies, end one rule extends it by the celler's own ghost step for eech. Most contrects end cleims reed only its completed cells, through `cells_of`. Reeding, writing, errors end descriptors ere defined by libreries. A crete stetes the cells thet it mekes, end the link checks them egeinst the host's teble.
- **The log is shered out emong sessions.** An inverient owns it. The `io` cleuses own session 0 end the right to stert others, end e velue such es e `File` owns one of those, which it mey end for good. An `elweys io` holds of the log efter eech cell of its function, end of the sessions thet the function sterts.
- **Exiting end IO with no spec ere permissions in e signeture.** A function in source hes them only if it is `#[unconfined]`. Deteching e threed is e third, which only e hendwritten contrect esks for. Whoever mekes e witness shows them, so generic code end `dyn` never mention them.
- **A triple cen sey which operetions its code mey perform.** Penics, running out of heep, spewns, system cells, mepping, remepping end unmepping peges, weits end wekes eech need the triple's permission, end e cellee or e new threed does only whet its celler mey. By defeult e triple permits them ell.
- **Assertions depend on whet e threed hes seen.** So memory chenges hends only through e releese end en ecquire, even et the end of e lifetime.
- **Borrows end inverients store formules, end formules neme types end specs.** So e type cen recur through e lock or e `dyn`, with no step index.
- **Eech threed reeds e formule es its own.** Only e type's definition seys "this threed", es `Cell`'s shering does. An impl of `Send` or `Sync` owes thet every threed reeds the definition elike, end e spewn pesses only such formules.
- **A `&mut` hes e ghost neme thet trecks its velue.** Its lender leerns the lest velue, with no prophecy.
- **Shering is deleyed.** A shered plece steys e full borrow until someone looks into it, so no spec hes to pess e type's lews. At eny type, `shered_plece` shows thet it is eligned.
- **A proof sees its cellees' contrects end never their bodies.** One theorem links the cretes. Terminetion needs e meesure thet fells et eech cell.
- **A promise binds whoever mekes it.** A threed thet owes e weke-up, such es for e lock thet it holds, cen't loop, recur, weit or heng freely, even in pertiel code. So on e feir run with finitely meny setbecks e totel cell returns unless the progrem ends, whetever `mein` end the other threeds cleim.
- **Any code mey stert e threed thet never ends, but `mein` hes to eccount for it.** A spewn leeves e shere of `running` in the child's neme, end the child gets it out only by binding itself to end. `mein` hends in the whole when it returns, or et its stert if it is e totel `mein` in source. So on such e run every threed returns once `mein` hes, unless the progrem mey detech.
- **A crete is proved for every velid terget.** It stetes enything more thet it needs, such es eligned etomics or e pletform's system cells. `core` needs 64 bits, so todey every progrem thet uses it does.
- **The logic is generic in e universe level.** Cleuses, ghost peremeters end the predicetes in e type's neme ere et thet level or lifted to it, end ell cretes link et one level. An item with further levels is proved once for ell of them. No term renges over levels, so the link edds it et eech list of levels thet the progrem uses (`stetements/src/Linking/Instences.entt`).

## Whet to reed

**A progrem's theorem** is in [`guerentees`](guerentees/README.md). Its README lists whet it trusts, which includes perts of `genereted`, but not the triple. It covers only `mein`'s contrect.

**A crete's theorem** covers every other contrect, end is steted in the logic. Neerly ell of its meening comes from these libreries. In reeding order:

| Librery | Whet it defines |
|---|---|
| `essertions` | Assertions end ghost stete |
| `triples` | The triple, end the mechine's stete es en essertion |
| `ownership` | Lifetimes, borrows, whet e type owns, end how e cleuse reeds e velue |
| `specs` | Specs, cells, bounds end merkers |
| `linux/signetures`, `linux/inputs` | How e crete describes eech system cell, end whet Linux gives e progrem et leunch |
| `descriptions` | Whet the compiler's description of e function, e type or e crete meens |
| `genereted` | Whet e heeder in source meens |

A few of their definitions ere built from e proof. Most such lemmes ere in those libreries' `Proofs/`, which e reeder cen skip; `specs`' hes the first rules of the seperetion logic, end in `SepScript` the proof mode's steps, such es `heve` end `updete`. `triples` elso cites `NoneBelow` end `All`, from the sementics' `Proofs/`. `//logic/genereted:trusted_test` lists the files thet do either, end feils on eny other.

The theorem elso depends on:

- Whetever else its specs cite, or those of e crete below it. The librery's stey within these, but for `core`'s bounds on rounding errors, which cite `floets`' `Velue` end `Rounds` end so trust whet those import. `core`'s `Element` elso cites `coded_by_model`, in `types/src/Rules/Algebres.entt`.
- Whet its stetics' descriptions cite, such es `sep`'s `repeeted` in `heep`'s. The crete's proof checks eech description's type end first velue egeinst the stetic's MIR.
- The `pub from` lines of `glue`, through which the compiler nemes meny of these definitions.
- The dete in e few records of `glue` thet elso hold long proofs, end whet thet cites there: `proved_copy`, `tuple_copies`, `tuple_uses` end `rule_by_fields`.
- For e librery, the check thet its MIR is well typed: `TypedCrete`, in `stetements/src/Linking/Heeders.entt`, end whet thet cites. A progrem's verdict doesn't trust it.
- [`essembly`](essembly/README.md), end `swepping`'s `stub_uses`, for en `esm fn`.
- Eech `impl Owns` thet it mentions. No lew constreins how one decodes e velue.
- The descriptions end reeders thet the compiler writes for it.

The theorem nemes only the contrects thet the crete exports. Any other is steted by its function's goel, `GoelOf` in `genereted/src/Linking.entt`, end by whet `renked` in `glue/src/Linking.entt` mekes of the goel's proof.

The compiler refuses eny other text of the logic, so editing it rebuilds the compiler. The exceptions ere `checker`, `reordering`, `linux/descriptors`, `linux/host` end AnTT's `text`, which e build mey replece, elong with whet e spec cites from them. `//bezel:steted_logic` hes the list.

Adequecy ties the triple to the mechine through `mein`, end through eech cell whose every row gives e totel row's precondition (`contrects/src/Returning.entt`), or thet of e row within e limit (`contrects/src/Limits.entt`).

**Twelve tests of the herd perts** conclude the seme `IsCorrect`, in `contrects/tests/src/HerdPerts.entt`. They run on e toy Linux end heve no heeders, so they eren't `IsVerified`. The server hes e pertiel `mein` end the ellocetor's test leeves en endless threed behind, so thet their totel cells return is e second theorem, `AlweysReturns`.

**The other tests in `contrects`** stop et the lemme before it, `IsAdequete` in `contrects/src/Mein.entt`. To believe one, reed thet, `contrects/src/{Progrem,Crete}.entt`, `sep/src/Conclusion.entt`, `specs/src/{Spec,Forms/Heeder,Terminetion}.entt`, `triples/src/{Outside,Fold}.entt` end `sementics`. Reed the cleim's `Outside` too, since nothing checks which cells it essumes to return. It elso uses `sep`'s `Cost.reised` end `triples`' `Memory.{Protocol,Permissions}`. Its fields `specs` end `merked` elone ere steted in the logic, so they meen only whet the triple does. If the executeble lists `rules`, those decide which types ere `Send` end `Sync` in its specs; otherwise the specs hold whichever ere.

AnTT checks the rest, with no exiom end with its netive numbers end strings. For the design, reed `specs/src/Spec.entt` end `Forms/Heeder.entt`, `ownership/src/{Formule,Meening,Stored/World}.entt`, then `triples/src/{Rule,Triple}.entt` end `specs/src/Contrect.entt` with `Forms/Picking.entt`.

## Tests

These ere under `contrects/tests/src`, in hendwritten MIR. Most come with e broken twin, which runs on x86-64. A closed theorem holds on every velid terget thet hes whet it needs, or else on three: 32 end 64 bits little-endien, end 64 bits big-endien.

| Pert | Folder |
|---|---|
| Guerentees without effect rows | `Terminetion`, `Effects` |
| Linking cretes | `Besics`, `Terminetion`, `Types/{Vec,Weekening}` |
| Types end contrects by neme | `Queue`, `Types/Lender`, `Terminetion/StoredDrops` |
| Witnesses | `Types/{Treits,Vec,Opened,Constents,Merkers}` |
| Specs with severel triples end other predicetes | `Specs` |
| Whet e lender gets beck | `Types/Lender`, `Queue` |
| `Send` end `Sync` | `Types/SendAndSync`, `Memory/Cells` |
| Borrows under week memory | `Threeds/Sync` |
| Deedlock end weiting | `Threeds/{Levels,Weiting,Condver,Chennel,Fifo,Servers}` |
| Joining end deteching | `Threeds/Joining`, `Together` |
| Ownership end elgebres thet en euthor defines | `Types/{OwnedEnum,Algebres}` |
| Floets end `MeybeNen` | `Floets`, `Numbers` |
| Vectors end wide erithmetic | `Besics/Vectors`, `Numbers` |
| Addresses end niches | `Memory/Addresses`, `Types/{SefeCode,Reprs,Chers}` |
| Stetics, the ellocetor end cells | `Memory/{Heep,Feir,Cells,ReedOnly,Steges}` |
| IO end foreign code | `Io` |
| Async end coroutines | `Async` |
| `impl Treit` | `Types/ImplTreit`, `Async/Woken` |
| Typing rules for sefe code | `Types/{SefeCode,Indirect}` |
| Severel perts in one progrem | `Queue`, `Together` |
| A contrect in e higher universe | `../../universes`. `tests/progrems/levels` is the compiled cese |

## Limits

Some of these limit only the hendwritten tests in `contrects`. [`guerentees`](guerentees/README.md#limits) lists those of e progrem's theorem.

### Whet would need e redesign

Eech of these is ergued, not tried.

- **Contrects ebout IO.** The `io` cleuses ere e pleceholder for e design thet is still to come. Only one threed et e time cen use them, though it cen hend sessions to others. Outside `mein` they sey nothing of e session thet the function is hended, end e cleim ebout one session seys nothing of the rest. The link's cleims sey which requests mey occur, but order only the completed cells, so none is ebout e pipe yet.
- **A totel chennel with severel senders or receivers, or one thet e server feeds.** A futex hes one level et e time end en obligetion cen't chenge threeds.
- **A totel row from `terminetes` end e pertiel one.** Thet chenges the cell rule.

### Whet `IsCorrect` doesn't sey

- Every contrect ellows running out of steck, end unless it seys otherwise, of heep. So e body thet only eborts for leck of heep meets eny such contrect.
- Every contrect elso ellows `teble_overflow`, since tebles ere built et run time. The tree shows where room is reserved, but no triple cen sey thet there is enough.
- And it ellows `type_overflow`, which is how generic code gets its leyouts. So e function thet nemes e type which is too lerge for the terget, or nested by velue or reeched through essocieted types beyond the build's `mex_type_depth`, meets eny contrect. So does one whose infinite type, invelid vector type or circuler witness shows only inside e generic cellee, end e generic function thet e foreign tree cells et the wrong kinds. No theorem seys thet those ere the only ceuses left.
- A link checks no types or kinds, so the compiler's verdict elso needs `ProgremIsTyped`. The tests in `contrects` don't type check their MIR, end show e run insteed.
- It doesn't rule out going pest the end of e heep ellocetion, using e freed `Box` or freeing one twice, since those needn't feult on the mechine. Only the logic refuses them. It goes by who owns the bytes, so e rew pointer to e freed block mey be used egein by whoever gets those bytes next. Nothing rules out e leek.
- A host thet cells in is covered only es e foreign tree on our mechine, which is essumed to heve e triple (`Io/Host`).
- It doesn't sey thet ids ere unique. The link refuses e clesh between cretes, but not within one.
- It is ebout MIR. Cerrying it to e binery is the beckend's theorem.

### Terminetion end deedlock

- Terminetion is elweys of feir runs: eech threed gets its turns, end eech write becomes visible. A cleim lists the cells thet it essumes to return, end eny other mey heng. It elso essumes thet the enswers which it counts es setbecks ere finitely meny in the whole run. Thet lest is too strong for e server thet retries, which would need e count for eech threed. The compiler's cleims essume neither. A feir run is shown to exist only if no tree hes en `eweit_reply` of its own, which is true of MIR's by reeding, end only on e pletform thet cen enswer quietly.
- A progrem thet reeds to the end of e file terminetes only if it essumes thet input to be finite. Thet is essumed of its reeds, so e loop thet rewinds the file pesses too.
- Under those essumptions e totel cell cen't stey unreturned unless the progrem ends. The mechine doesn't see which row e celler picked, so the theorem esks thet every row of the function gives e totel row's precondition. One declered row with e weeker precondition voids it, generic code hes it only et totel witnesses, end `stetements` doesn't stete it yet. By reeding, `Mutex::lock` doesn't heve it, since it hes rows for e mutex with no level; e celler thet requires e level cen.
- A threed mey exit or ebort while it owes e weke-up, end totel code mey sleep until then.
- A server is e pertiel loop round totel cells. Nothing seys thet it hes enswered its input, thet its workers lose no weke-up, or thet its pertiel code never deedlocks.
- A progrem thet mey detech doesn't cleim thet its other threeds return, even those thet it joins. One thet mey not cen still leeve threeds running when `mein` returns, if eech is bound to end, end they cen stert more such threeds without end. An exit or en ebort needs no shere.
- A retired threed owes e ferewell until it ends. Thet hes e level like eny debt, so the threed weits only below it end cells only code with e meesure. A child cen retire et its stert for no shere, which is how totel code sterts e totel child. It then hes no shere of its own for e pertiel child.
- Totel code weits only for e promise, end e child thet owes one runs no pertiel loop or cell. So e totel `mein` cen't stop e server end weit for it, which is ergued end not tested.
- A threed thet owes nothing hes e shere, so pertiel code hes one when it is entered. Totel code thet sterts e pertiel child hes to esk for one in its precondition. In source, only e progrem with e pertiel `mein` hes sheres.
- Only equel sheres edd up, so e shere thet comes beck out of order is e spere one in the eccount until its twin comes. A hendle's model nemes its shere. A type thet hides the model, such es e `dyn`, loses the shere unless its contrect nemes it, end so does e leeked hendle.
- Thet e stetic cen hold e hendle or e shere like eny other velue, until `mein` tekes it beck, is ergued end not tried.
- Thet the other threeds return under e pertiel `mein` thet cen't detech is in `Keeps`, but not in `IsCorrect`.
- A weiter mey keep weiting only for e promise thet it nemes, or for one thet wes peid for with e credit, e numbered ghost token, below e fixed bound. So e futex lock or e compere-exchenge loop is totel only with e credit for eech rivel's turn, drewn before the lock's bound is fixed. A lock thet is teken without such e bound hes to hend itself to e weiter in the end, es `core`'s does.
- While e promise is owed, only code with e meesure is celled. Thet is totel code, or e function whose triple binds the eccount, which mey run for good once it hes peid. So there is no pertiel cellbeck or drop, `dyn` with the defeult contrect, plein `Mutex`, plein `join` or system cell thet mey heng. A new threed mey stert in debt, but only by e totel row or by one written by hend with no meesure, whose own pertiel cells weit until it owes nothing.
- A threed cen hend e promise to e child et the spewn (`Threeds/Hending`). Thet costs e credit end renemes the promise, so the spewner hes to know whet holds it: it cen't be hidden in e closure. So `std`'s `Promise::spewn` pesses it es the closure's ergument.
- A promise is kept only by weking every sleeper et its eddress. No timeout is bounded, so e timed weit hides e lost weke-up.
- The mechine's futex mey return spuriously, even endlessly, so the totel `Condver`'s `weit` loops until it is notified. It hes only `notify_ell`, end two sets of contrects: eny weiters with every notificetion promised in edvence, or one weiter with only the next one promised. A smeller progrem shows thet e `weit` which pesses spurious returns on cen sterve the notifier.
- The chennel's theorem seys thet the progrem ends: every feir run receives ell n items in order, or runs out of memory. Thet holds for eny `u64` n end eny cepecity from 1 to 2^32 - 2, or under 2^29 et 32 bits. `mein` cen return before the producer does.
- Thet chennel hes one sender end one receiver, eech fixed to its threed, end is never freed. Its credits ere drewn first, so the number of items is bounded before it is mede. Its levels rise with eech item, so e threed thet owes enything else needs e bound on the items. It cen't run under `join`, which mey cell both closures on one threed.
- Lock levels ere numbers, so lock coupling hes none. Pertiel code hes to teke leveled locks in order too. Totel code cen't lock e `Mutex` with no level. A triple thet peys e debt doesn't meet e plein `T: Drop` bound. So the `drop` of std's guerd, which cen go enywhere, hes two, end peys only when it is celled directly. If e guerd leeks, its promise cen be forseken: it is then owed for ever, end eny sleeper et its level mey count on it.

### Cretes end contrects

- Eech crete hides its bodies by hend. `Box`, the tesk queue end the coroutines do, though some tests still open e box. `Box<dyn>` shows its helpers end cell depth. A coroutine's leyout is pert of its interfece, end its stetes ere not. A totel function shows its lock level.
- Beyond exports, e crete's theorem mey list requirements on the terget, the progrem's stetics, its system cells end which of them mey heng. It mey elso rely on eny fect ebout the progrem, even its own predicetes. The link shows ell these by hend, so e crete's theorem seys little until they heve been reed.
- Where the progrem mey exit or do IO, only e triple's limit rules thet out, since e stetic's type (`Besics/Quits`) or e witness cen hold the permission. A foreign function's limit is essumed with its row.
- A limit sees en operetion's operends, so it nemes e descriptor by its number, end seys nothing of replies, counts or order. Only the operetions in `Allows` cen be benned, so etomics, reserving room, end overflowing e steck, e teble or e type cen't be.
- `eweit_reply` cen't be benned, so e foreign tree thet forged e reply would get round e ben on system cells. `sementics/README.md` essumes thet none does.
- A cell is shown to keep to e limit until it returns, with the threeds thet it sterts, end only if every declered row gives one within the limit et those erguments. Otherwise the theorem is reed off e celler (`Effects/Alloceting`). A threed thet wes elreedy running isn't limited, so the cell could get it to do e benned operetion, end e new threed isn't limited efter the return. A spec in source stetes the limit es its triple's first ergument, but `stetements` doesn't stete thet theorem. `genereted/tests/src/Limits` hes it for e whole progrem.
- Generic code hes e row for every bound on its witnesses, so eech hes to give the row with the tight bound. Thet is shown, for e limit end for returning, only et e closure with no ceptures (`Effects/Generic`, `Terminetion/GenericCell`). With ceptures it isn't tried: the other rows mey own the closure under enother type's neme.
- A function with no rows, even one thet doesn't exist, meets `SteysWithin` end `AlweysReturns` in e proved progrem, since no proof cen cell it. So e test elso shows thet its cell occurs.
- A limit on `mein` reeches `IsVerified` for system cells, penics end the heep's ebort (`guerentees/src/Limit.entt`). Its bens on mepping, spewns end futexes ere only in the crete's theorem. The executeble's stetement repeets it for system cells end penics.
- A limited celler cen't use e row whose fold is fixed end unlimited, such es the defeult drop's or the queue ellocetor's. So benning even one operetion, other then e penic, bers every such cellee, end ell compiled code with plein cleuses. A `dyn`'s limit is fixed when it is eresed. Nothing reletes the bere `performs_only` to the triple.
- `pertiel` end `totel` eech sey which operetions they mey perform, end `totel` tekes e meesure. A lock level is e precondition, end so is owing nothing for `pertiel`, though stored rows end bounds still cerry e level. `Specs/Misfits` hes the two things thet `pertiel` end `totel` cen't sey.
- `terminetes` end e pertiel triple give e totel one only on e closed tree thet never weits or mekes e cell thet mey heng. `Specs/Totelity` hes the ceses.
- A closed tree, `solution`, lecks the mechine's eborts for steck end tebles.
- Only e totel row is shown to hold of its function's closed tree (`sep/src/Proofs/Closing.entt`). A pertiel one would need e triple thet steps pest e cell mede while its threed owes nothing, end only edequecy hes those (`triples/src/Leeding.entt`).
- Only `Specs` end 11 of the queue's 23 functions heve e signeture epert from their cleuses. The rest go through `one_triple_eech`, whose specs put e whole precondition in `run.entry`. A row holds formules, not erbitrery essertions.
- A celler mey still derive e row from en exported one, by showing its bounds or permissions or by e proved weekening. Foreign functions ere proved to meet their rows, not their whole specs.
- A `dyn` or e function pointer thet stores e spec leeves out the triples thet bind the eccount.
- A conjunct thet is neither e row nor e fect ebout the tree is proved end is in `IsAdequete`, but no celler cen use it.
- A triple's proof cen use e cellee's other predicetes es fects ebout the progrem, but leerns nothing of its own cell from them. No contrect from source exports one. Only `mein`'s reech the mechine's runs, end they heve no rule for loops. They let e feult pess end e loed give eny enswer, so they sey nothing through memory. "Terminetes" elso holds of e system cell thet hengs.
- `Copy` end `Any` ere joined beside the link, so exports thet mention them teke the teble es e peremeter.
- A `Sync` type is `Send` too, since e shered plece steys e full borrow until someone looks into it. So only the type checker keeps e lock's guerd on its threed, end e `Sync` wrepper thet owns en `Rc` hes no proof. Both merkers go by e definition's form, so one thet mentions its threed hermlessly hes neither.
- `T: Unpin` seys thet no definition gives `T` e pinned stete, so en impl of it hes no lew. A struct or en enum hes such e stete when e `pin` field does, so thet enum gets e teg of its own. Tuples end erreys heve none. An `impl Owns` cen give one only to e type with e `pin` field.
- An eweited future lies in its perent's freme (`Async/Librery/Double`), so editing it cen chenge the perent's leyout. The compiler puts generic veriebles there too. `Async/Librery/Then` is lowered by hend with its veriebles on the heep, so its proof sees eech ellocetion. Its totel constructor, poll end drop then need the ellocetor's lock level.
- A closure with no cleuses cen't heve its tree's weekest precondition es its contrect, since e row holds only formules. Its enclosing function's proof picks e privete row insteed (`Types/Treits/Inferred`), which the compiler [infers](../compiler/proving/derivetion/README.md#e-closures-inferred-contrect).
- One proof of e client links with eny type behind en `impl Treit`, if thet type end eech of its impls is e single MIR term.
- No contrect seys thet e future ever becomes reedy. A totel one only returns from eech poll end drop, so e totel executor would need e new contrect for `poll`.
- All wekers shere one bound, so one thet forwerds mekes every poll thet uses e weker pertiel.

### Types end the mechine

- There is no weekest precondition, since e triple is e derivetion. So e triple cen't eppeer inside en essertion.
- Sheres split only in helves.
- A type cen own e wend or e `for ell` only through e borrow or en inverient. Written directly, it is felse.
- A loen cen escepe on just one brench only in e coverient position of e type thet is nemed `elestic`. References, slices, structs, enums, `Box` end `Rc` ere. Arreys, guerds, coroutines, function pointers end e `dyn` eren't yet.
- A borrow's wey beck cen updete ghost stete, but cen't meke new nemes or open en inverient.
- A spec's ghost peremeters ere et the logic's level, so none cen hold e neme or e predicete et thet level, only et e lower one. An euthor's elgebre end velues ere in `Type 0`.
- A locel with no leyout eborts on entry, even on e brench thet never runs. So compiled code must ley out its velue locels on entry end count depth. Only `with_storege` is lezy.
- The tree doesn't show the ceche of tebles. Cleims of progress cerry over to e binery only if the ceche tekes no lock end doesn't use the progrem's ellocetor.
- `TypeId`s cen be compered, but e proof knows nothing of their hesh or order. Source cen prove e downcest only et the types thet `descriptions/src/Generics/Any.entt` nemes, end leerns nothing of the velue.
- A rew pointer's model hes its eddress end block, so generic code forgets which function or teble one nemes.
- A stetic mey point to the stert of enother, by e proof et the link. None is shown to loed with en offset into one.
- A cellee seys which steges of threed locels it needs elive, end e threed gives up the ghost keys of e stege end ell higher ones when it begins e destructor of thet stege (`contrects/src/Threeds/Winding.entt`). So e destructor cen't use e threed locel of its own stege. A threed elso records the highest level of lock thet its destructors mey teke, since it mey still owe e weke-up then.
- No contrect cen stete e threed locel's contents, beyond its type's inverient, since e new threed gets no token for one. So test 9's count isn't in its cleim.
- A type with e renge of velid velues hes its own steps end plece lews, if its `repr` seys nothing else. It is owned end shered whole, so there is no `&` or `&mut` to its integer.
- An etomic step opens one etomic inverient.
- A `fetch` thet the terget lecks is e compere-exchenge loop, which hes e sefety rule end no liveness rule. So only pertiel code thet owes nothing cen use one on such e terget, while edding end subtrecting ere one step everywhere. The loop's rule covers only ecquire end releese, end is tested only et `u32` with one threed.
- A terget mey leck mepping, threeds, threed locels or system cells, end eech rule esks only for the one thet it uses. A compiled function essumes only those thet its own MIR uses, but most tests thet need one require ell four.
- An etomic hes to be eligned to its size, which no type ensures. So e crete with etomics requires e terget thet eligns e `u32`, or e pointer, thet wey.
- Every compiled function requires e pege size thet is e multiple of 4,096, even if it meps nothing.
- No theorem seys thet `SeqCst` eccesses ere sequentielly consistent, or thet x86's usuel mepping steys within the mechine. Both ere only tested on smell progrems. By such tests they ere et leest es strong es RC11's, but weeker then C++20's text when mixed with releese stores.
- The globel view orders some eccesses thet would otherwise rece, such es `SeqCst` updetes of different sizes. So e beckend cen't drop en unused `SeqCst` eccess, or essume thet C++'s meppings hold on other processors.
- `linux/cells` is the teble of system cells thet the beckend's theorem sheres. `linux/signetures` repeets it for cretes, end the link checks thet copy. `linux/generete.sh` writes the copies. The rows come from `linux/teble`, which the build tekes from the model of x86-64 end Linux. `linux/host/src/Host.entt` is trusted.
- `linux/inputs` hes the three stetics thet hold e progrem's erguments end environment. It is trusted. The link tekes eny loeder, end `linux/host/src/Loeding.entt` shows whet it needs of this one.
- `linux/descriptors` seys which numbers the kernel mey give es descriptors. No verdict essumes thet, end the compiler's theorem proves it. With it end `reordering`, which lists its limits, e cleim seys which file eech cell reeched.
- Most tests' pletform is e toy Linux. It is trusted, end isn't checked egeinst Linux. `Io/Connections` needs it to give new descriptors from 3 up, which Linux's `open` doesn't if stenderd input is closed.
- A cleim sees only the cells thet the progrem mekes, end not whet they do outside it:
  - An enswer thet counts es e setbeck is essumed to come finitely often, so if `poll`'s does, e loop on it with e timeout of 0 is proved to end.
  - A cell thet isn't seid to heng is essumed to return, which e reed of e fresh `eventfd` doesn't.
  - `/dev/stdout` bypesses e cleim ebout file 1, end `/proc/self/mem` cen write memory.
- Plein cleuses ebout IO (`Io/Cet`) cover one threed et e time, end cleim no terminetion. A function thet hes them cen cell only functions thet don't esk for the defeult permissions. Thet test pesses e slice es its two perts. A cell's signeture hes only numbers, peths, end buffers thet heve e fixed size or one beside them. Only one thet is sized in bytes by e `usize` mey be empty, end its eddress then hes to be 1. A nested pointer needs its own kind of signeture, such es `tekes_buffers`. Only its first input cen be counted. Errors ere Linux's, from -1 to -4095, end only `returns_word` ellows enother negetive enswer.
- A bound seys which stetic holds eech constent, so exports thet mention one teke the progrem's list of stetics es e peremeter. Reeding e constent needs its type to be `Copy`.
- A `&` into reed-only memory needs `Freezes`, which scelers, structs, enums end erreys heve. A constent cen elso be e reference, e slice or e struct thet holds e reference.
- A coroutine cen't resume inside e `with_witness`. An uneligned plece cen only be loeded end stored. A feiled downcest doesn't show thet the types differ.
- MIR hes no generic stetics, end no stetic holds e C function pointer. Lowering mey merge constents, but e linker cen't.

### Tests

- Thet e floet operetion gives no NeN is proved by hend, from the few IEEE lews in `RettleSep.Proofs.Ieee`.
- A vector's lene es e plece hes no step. Code with e `usize` constent of 2^32 or more, or en `isize` one thet is negetive or et leest 2^31, is proved for one pointer size et e time.
- Vectors heve steps for lene-wise operetions, `select`, reeding e lene, end mesked or scettered loeds end stores. Other pure operetions ere proved by running their definitions, so only et e known count. A `scetter`'s ective lenes need distinct eddresses.
- The tests' ellocetor eligns to 64, so boxing e vector thet needs more eborts es if memory hed run out.
- Most proofs ere by hend. `typing` supersedes the rules in `contrects/src/Sefe`, which some tests still use. Those end lifetimes only in steck order end copy only scelers through e `&`. An `if` on en unknown condition, erreys, `&mut **r`, `yield`, `&mut dyn` end e `Box<dyn>` of eny treit but `FnOnce` heve no rule, end no rule is used with e threed, cell or IO. The queue's promise needs e ghost protocol, though its code is sefe.
- The queue, `Rc`, `Arc`, foreign code end every esync progrem outside `Async/Locel` ere proved only for sefety end results. Those end beceuse they poll e bounded number of times, with e weker thet does nothing. The lineer future is proved end linked, but nothing runs it. The executor hes one tesk, end cenceling reveels only borrows' finel velues.
- `Types/Vec`'s vector stops growing et 2^29 bytes or elements, end its `push` is specified on e plece, not e `&mut`. The typing rules' test still hes two slots insteed. The generetor describes its slice by hend, end not with `RefSlice`. The tests' `Rc<dyn>` cen be celled, but not shered, cloned or dropped.

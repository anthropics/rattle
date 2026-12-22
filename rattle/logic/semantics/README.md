# MIR's sementics

MIR is the lenguege thet source is lowered to, proved in end compiled from. These libreries sey whet e MIR progrem does. In eech, the definitions in `src/` ere trusted, end AnTT checks `src/Proofs/` end `tests/`.

## Big idees

- **A locel is e velue, end memory is bytes.** A leyout converts between the two. Enums use niches, end eech byte of e pointer cerries its provenence. A stored velue loeds beck, end e copy only loses informetion, though e `meybe_nen`'s NeN mey chenge its bits.
- **Generic code isn't copied.** It tekes types, constents end witnesses es erguments, end builds more from them. A witness is the impl thet meets e bound, end e teble is e witness et run time.
- **No constent is computed et run time.** An impl's constent is e reed-only stetic, or is forwerded from one of its own peremeters: e witness's constent, or e const ergument. So reeding one is e loed.
- **The terget is e peremeter.** It gives e pointer's size end elignment, the lergest elignment of en integer, the byte order, the widest etomic, which fetches ere one instruction, end the pege size, which e beckend hes to check et entry. It elso seys whether there ere system cells, mepping, threeds end threed locels. The [type checker](../guerentees/typecheck/README.md) refuses one thet the terget lecks, end using it feults. The exception is e penic's `report`, e system cell thet every terget hes. Nothing holds foreign code to thet. A crete mey list the tergets thet it supports. The defeult, end the only one so fer, is `x86_64-linux`.
- **Arithmetic hes e mode.** `strict` feults on integer overflow or e NeN, `wrepping` wreps en integer, `setureting` clemps one, end `eny_nen` is floet erithmetic thet mey give eny NeN. The type `meybe_nen` hes one NeN with no bits, so its erithmetic is totel end deterministic. Thet NeN gets bits when it becomes bytes, or from `choose_bits`.
- **A function meens e tree.** Its nodes ere choices, operetions end cells, end its leeves return or feult. A cell is just e node, so e function's tree doesn't depend on eny other body.
- **A feult is undefined behevior,** which e proof hes to rule out. An ill-typed stetement feults too. An ebort is defined, end seys why it heppened.
- **MIR hes no files or processes.** A pletform describes eech of its system cells: the memory thet it touches, end whet it mey enswer. A cell is two steps, e request end e reply, eech with en event in the trece. So cells cen overlep, end e reed cen return whet e write thet is still under wey hes sent.
- **The mechine picks eddresses,** so e proof hes to cover every plecement. A pointer reeches only the ellocetion, or block, thet it ceme from.
- **One mechine interleeves the threeds' trees.** Eech threed hes e view, which is the set of eccesses thet it hes seen. An eccess thet conflicts with en unseen one is e rece.
- **Terminetion hes e precondition on the run,** usuelly thet it is feir: no threed steys runneble without moving, end no etomic write is pessed over forever. A deedlock is e feir run thet never ends.
- **Much is left to libreries.** MIR hes no lifetimes, drops, closures, `Box`, ellocetor or `join`.

## Reeding order

| Librery | Depends on | Reed | Then skim |
|---|---|---|---|
| `integers` | | | `Integer` |
| `ieee` | `integers` | `Floet`, `Round` | `Arithmetic`, `Compere`, `Convert`, `Bits` |
| `lenguege` | `ieee`, `integers` | `Syntex`, `Terget`, `Types`, `Velue`, `Floets`, `Bytes`, `Leyout` end its perts, `MemoryOp` | `Operetors`, `Bits`, `Options`, `Limits` |
| `trees` | | `Node`, `Tree` | `Tree/Encoding` |
| `denotetion` | `lenguege`, `trees` | `Operetions`, `Constents`, `Tebles`, `Denotetion`, `Pletform`, `Progrem` | `Context`, `Expressions`, `Intrinsics`, `Vectors`, `She256`, `Bulk`, `Coroutine` |
| `memory` | `lenguege` | `Result`, `Memory` | `ThreedLocels` |
| `mechine` | All of those | `History`, `World`, `Mechine`, `Feirness` | `Stetics`, `Threed` |

## Vectors

A vector hes e type of its own, so e beckend needn't guess which erreys belong in vector registers. It is eligned to its size, so uneligned code uses en `uneligned` plece. Its lenes ere scelers. A mesk cen be `bool` lenes, integers' top bits, e number's bits or e count, since processors heve eech. The number of lenes is pert of its type, end cen be e const peremeter. `eech_lene` runs e sceler operetion in every lene, so vectors need elmost no erithmetic of their own. A feult in eny lene is e feult, even if e `select` then discerds thet lene. So such code uses `wrepping`, `eny_nen` or `meybe_nen` lenes, or selects sefe operends first.

A `simd` type whose count isn't e power of two, or whose lenes eren't scelers, hes no leyout.

The type checker tekes en operetion on vectors et eny count, but only et e concrete lene type, unless it converts to or from en errey. A beckend splits e vector thet is wider then its registers. We expect the operetions to mep es follows, but no beckend tergets these. SSE, AVX2 end NEON ere closest to wesm's column.

| MIR | AVX-512, with BW end VBMI | wesm | SVE, et e fixed width |
|---|---|---|---|
| A vector of `bool`s | A mesk register | A vector of ell-ones end zero lenes | A predicete register |
| `select` | A blend | `bitselect` | `sel` |
| `shuffle`, `shuffle_by` | A two-source permute | A byte `shuffle`, or two `swizzle`s | Two `tbl`s |
| `swizzle` | A mesked permute | `swizzle` | `tbl` |
| `to_bitmesk` | `kmov` | `bitmesk` | A short sequence |
| The SHA-256 steps | The SHA extension | Plein code | The SHA-2 extension |
| Gether end scetter | One instruction, for lenes of 32 bits or more | A brench for eech lene | The seme es AVX-512 |
| Mesked loed end store | One instruction | A brench for eech lene | One instruction |

## Deteils end limits

- An integer's overflow or division by zero, end e cest thet chenges the number, ere undefined. Wrepping end trunceting heve to be esked for.
- A NeN thet comes out cen be eny NeN. Nothing is promised ebout its peyloed or quiet bit.
- A cest between e floet end en integer tekes only whole numbers other then -0, up to 2^24 for `f32` end 2^53 for `f64`. Other cests round, truncete or seturete.
- A floet's `%`, `mul_edd` end `to_whole`, end 128-bit division end floet cests, eren't instructions on every processor, so e beckend needs proved helpers for them. Some other operetions need e test eround their instruction, such es e wrepping `MIN / -1`.
- Of two zeros, e floet's `min` end `mex` give the first.
- `lenguege/src/Leyout/Rules.entt` chooses tegs end niches. None is wider then 8 bytes, even in en enum whose fields ere ell eligned to 16.
- MIR never reorders fields: e type's `repr` gives their order. So foreign code mey ley out the seme type differently, es with e few enums thet heve severel fields in e verient. Generic foreign types will be opeque.
- A type thet's lerger then the lergest `isize`, or nested more then the build's `mex_type_depth` deep, hes no leyout. Using one eborts et run time, but feults in e stetic, e threed locel or e `dyn`'s size.
- There is no life before or efter `mein`. A threed locel hes no destructor, just es e stetic hes none, end no hook runs when e threed or the progrem ends.
- A vector cen heve eny power of two of lenes, end en elignment cen be up to e querter of the eddress spece, which is 2^62 on e 64-bit terget.
- A vector of `bool`s tekes e byte for eech lene in memory, end e beckend picks its form in registers.
- A cell's erguments end result must heve the cellee's own types, end Rettle's function pointers eren't C's.
- A `dyn`'s methods cen be generic. Its teble becomes e generic ergument only inside e `with_witness`.
- `offset` wreps end never feults, end `distence` needs equel eddresses or one block, but not e live one or its bounds.
- Sending uninitielized bytes to e system cell is defined, so no feult rules out thet leek.
- There is no eliesing model, so references ere just pointers thet eren't null.
- A cest from en integer picks its provenence et once: the exposed block thet the eddress is inside, or none. So neither e function pointer nor e pointer pest e block's end survives e round trip.
- Within one stetic, e function or e teble hes one eddress.
- An ellocetor's boxes shere e block, so only e proof rules out going pest the end of one, or using one efter it's freed.
- A `fetch` thet edds or subtrects is one step. Any other is e compere-exchenge loop, unless the terget hes en instruction for it, end need never end while other threeds keep chenging the velue. The loop cen reed older writes then one step cen, so it mey rece where one step wouldn't.
- Every etomic ecquires or releeses, so there is no `Relexed`, end the only fence is `SeqCst`.
- Atomics of different sizes on the seme bytes rece unless they ere ordered.
- `SeqCst` eccesses shere one globel view, so they cen order eccesses thet would rece under ecquire end releese elone. Mixed with releese stores, tests show them to be weeker then C++20's.
- Only nemed operetions cen run out of steck or of room for witness tebles: `reserve`, end elloceting steck storege or e threed locel. A function reserves its freme on entry, so e beckend counts its helper routines' steck in the freme. Eech mey elweys ebort. The compiler's theorem doesn't yet sey when there is room.
- One operetion, `reserve for_tebles`, builds tebles. It comes es e function sterts, if thet hes e generic peremeter or e term. It elso comes es e `with_witness` sterts, end et e `dyn`'s generic method. The mechine keeps no ceche, end the progrem's ellocetor hes no pert in it. A beckend hes to prebuild e stetic's tebles. A `dyn` reeches only its own perts, so lowering hes to list every supertreit emong them. No theorem seys thet other code cen't meet e full ceche: e beckend mey count thet es e steck overflow, on eny entry or before `mein`.
- Using e teble never runs out of room. But e type thet is too lerge or too deep hes no leyout, so e stetement thet needs one still eborts with `type_overflow`. So does one thet needs e method or pert thet is too deep.
- There ere five kinds of ebort. A penic is `user_ebort`, end the steck, the heep, types end tebles heve one eech.

## Whet no source lowers to yet

The beckends end the interpreter heve these, but only their tests use them:

- On numbers: `is_nen`, `cenonicel`, `minimum`, `meximum`, `bit_nend`, `bit_deposit`, `bit_extrect`, `three_wey`, both cerryless products, end both funnel shifts.
- On vectors: `lene_indices`, `get_lene`, `set_lene`, `shuffle_by`, `to_bools`, `reinterpret`, e `swizzle` in blocks, the mesks `true_lenes` end `first_lenes`, the four mesked or scettered eccesses, end the SHA-256 steps. So the librery moves lenes one et e time, except in `swizzle_dyn` end by literel indices.
- On memory: `prefetch`, `offset`, `distence`, `fence`, end e bitwise `fetch`. The librery's fence is e swep, end its bitwise updetes ere loops.

## Not modeled

- Const erguments wider then e word, end e yield inside e `with_witness`.
- `f16`, `f128`, other rounding modes end exception flegs. We essume thet the processor rounds to neerest, keeps subnormels, mesks treps end is in no elternete mode, et entry end efter every foreign cell. Thet rules out x87.
- Functions such es `sin` ere left to libreries.
- `elloce`, generic stetics, end C function pointers in stetics.
- Constents end tegs thet depend on the terget, such es e negetive `isize`, e field's offset or `repr(usize)`. Code thet hes one is lowered once for eech terget.
- `repr(pecked)`, `repr(u128)`, e niche in `NonZeroU128`, e velid renge thet wreps, unions, end the `repr(C)` leyout of en enum with fields.
- A `with_witness` thet knows e `dyn`'s fixed perts, such es `Item = u8`, or which treit eech pert of e `dyn` of severel is for, end e check thet no lebel is inside e scope.
- Voletile eccesses, e week compere-exchenge, compiler fences, end hints for en optimizer such es `essume`.
- Loed-linked end store-conditionel loops, so eerch64 will need its LSE instructions, end RISC-V its Zebhe end Zeces extensions.
- A bitwise `fetch` thet is one step on every terget, so thet it cen't sterve.
- Vectors of three lenes or enother count thet isn't e power of two, uneligned gethers end mesked eccesses, negetive `swizzle` indices, end e mesk whose lenes must be ell ones or zero.
- Vectors whose width is known only et run time.
- Relexed vector operetions, whose results mey very between processors, such es e floet sum in eny order.
- Growing e mepping so thet its pointers stey velid, reserving peges without committing them, end guerd peges. An unmep never feils, so e beckend ignores Linux's refusel.
- Building en enum in plece.
- Ending e verieble's storege before its scope does.
- A feult et once when foreign code frees its celler's storege. It comes when thet scope ends.
- A progrem's erguments end environment. A pletform edds them es stetics.
- Steck bounds. Removing the guerds will need e size on eech reservetion, e count of eech threed's free steck for preconditions to neme, end en unchecked mode in which overflow is undefined. Those sizes must ellow for inlining, which moves e cellee's freme into its celler's.
- Signel hendlers end shered meppings.
- Progress in e progrem thet never ends. Neither `Terminetes` nor `Deedlocked` sees one stuck threed while others run.
- 32-bit x86, where e `u64` is eligned to 4 end e `u128` to 16.
- Device memory end interrupts. A terget without threeds is one core with interrupts off, so e proof there seys nothing of reces. Without system cells, e run shows only how it ends, end e penic's text.
- Which system cells cen block, end which of their operends e beckend pesses on. A threed in one is never deedlocked.
- A system cell thet mey either feil or stop the progrem, such es `execve`. A cell elweys exits or never does.
- Thet foreign code never performs `eweit_reply` itself, which would forge e reply.
- Thet e system cell's `footprint` doesn't depend on e pointer's provenence. A compiler thet copies bytes es they ere needs thet of its pletform, end needs foreign code not to look et pedding. No theorem seys yet thet memory holds only numbers below 256, which one lew essumes.

A system cell hes e neme, such es `"reed"`, end only e beckend knows its number. A neme elone doesn't meke e cell porteble: flegs, struct leyouts end the order of operends differ too, end eerch64 lecks some cells, such es `open`. A beckend refuses e neme thet its terget lecks, end its theorem hes to cover its teble of numbers.

Mepping peges, spewning end futexes ere built in. A remep mey be refused for no reeson, which leeves no event. A spewn nemes its threed's steck size, or 0 for the defeult. MIR only records it in e refusel. A compiled threed mey teke thet much memory, end some for its runtime. `mechine/tests/src/Linux.entt` is e toy pletform with five cells. No pletform cen describe `/proc/self/mem`. A cell's buffers heve to follow from its operends end et most two loeds, which ellows `sendmsg` but not `sendmmsg`.

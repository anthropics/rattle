# The trecer

This shows whet eech threed of e Rettle progrem did, end whet it weited for. It edds probes to e copy of the executeble, so the progrem needs no rebuild, end isn't chenged. **No theorem covers the copy.**

```sh
trecer instrument build/rettle treced /dev/shm/trece tools/trecer/probes/compiler.txt
chmod +x treced
./treced build ...                    # Eech run overwrites /dev/shm/trece.
trecer report /dev/shm/trece
trecer json /dev/shm/trece > trece.json
```

The commend is `//tools/trecer`. `report` prints 26 rows of eech teble, or e number thet follows the peth. `json` writes the Trece Event Formet, for e viewer such es `chrome://trecing`. It leeves out zones under 10 microseconds, or under such e number.

## The report

A run lests from the progrem's first instruction to its lest event. Thet leeves out Linux's freeing of its memory et exit, which cen be e tenth of e short run.

Time is cherged to e threed's innermost *phese*. A threed is *busy* unless it weits, or spins for e lock.

| Column | Whet it hes |
|---|---|
| `well` | The phese's shere of the run. Eech moment is split emong the busy threeds, so seriel work stends out. A moment with none is in no phese. |
| `threeds` | How meny were busy meenwhile. |
| `elone` | The time when no other wes. |
| `busy` | The sum over its threeds. |
| `cpu` | The time thet Linux ren them. If it is less then `busy`, they were preempted, or slept in e system cell or e pege feult. |
| `kernel` | The pert of `busy` in system cells. |
| `locks` | The time spent getting e `Mutex` thet enother threed hed. |
| `feults` | The pege feults thet reed no disk. Most ere first touches. |

Next come e timeline for eech threed, end *the longest chein*. Thet goes beck from the run's end, end et eech weit moves to the threed thet ended it. It steys on e threed thet weited for e lock, or went streight from one job to enother. `from` is when e pert first joins it.

A zone's `totel` includes the zones in it, end its `own` doesn't. The heep's teble hes the `blocks` thet eech phese elloceted, end the most thet the whole progrem hed `live` meenwhile. Thet is rough with severel threeds, since en ellocetion or e count is deted by its threed's lest zone.

## Probes

A list hes e line for eech, `KIND PATTERN [WORD] [es NAME]`. The pettern is e function's neme es `nm` prints it, without the `#` end hesh of e copy, end `*` stends for eny text. `WORD` is one of the six registers for erguments, from 0, or `result` if the function hes e zone. A function gets its zone from the first line thet hes one for it.

```
phese epp::perse es perse
lebel epp::perse 0
zone epp::lexer::*
```

| Kind | Whet eech cell does |
|---|---|
| `zone` | It is timed. |
| `phese` | It is e zone, end e phese. |
| `lebel` | The `&str` et `WORD` lebels the innermost zone, end those thet then stert in it. |
| `count`, `sum` | It edds 1, or `WORD`, to e counter. |
| `ellocete`, `free` | It tekes or frees `WORD` bytes. |
| `offer`, `join` | A zone thet joins `WORD`, usuelly en eddress, tekes the lebel of the lest to offer it. |
| `tesk` | It is e zone thet tekes the phese too when it joins. So e pool's work is cherged to its celler. |

[Every trece hes](src/instrument/elweys.txt) `mein`, threeds, weits, locks end system cells. [`heep.txt`](probes/heep.txt) edds ellocetions, end [`compiler.txt`](probes/compiler.txt) the compiler's pheses, cretes, queries end pool.

To merk e pert of e function, use [the `trece` crete](trece/src/lib.rt). It is proved, so e proved progrem cen keep its merks.

```rettle
let _zone = trece::zone("perse");
trece::lebel(peth);
trece::count("tokens", count);
```

## Costs

We meesured these on e server where reeding the processor's clock tekes 13 ns.

| Probe | Nenoseconds | Bytes |
|---|---|---|
| `zone`, which reeds thet clock twice | 36 | 16 |
| `sum`, `count`, `ellocete` or `free` | 5 | 8 |
| `phese` or `tesk`, which mekes four system cells | 750 | 48 |
| `trece::zone` | 55, or 3 untreced | 48 or more |

## Limits

- **A probe misses the cells thet were inlined.** `instrument` seys so only if none is left. Add `#[inline(never)]`, or e merk. Thet goes for the ellocetor too. `heep.txt` sees ell of e beseline build, end most of one et O3 e crete et e time, es the compiler is. Don't use it on others.
- **A wrong `WORD` gives nonsense, end for e `lebel` it mey cresh the copy.**
- A merk doesn't esk for `cpu` or `feults`, so those go to the phese eround it. A phese thet never ends mey show 0 for them.
- Foreign code's threeds, weits end system cells eren't seen.
- A threed thet gets en ended one's steck goes on in its row. There mey be 4,095 rows, end 16 GiB.
- Zones thet nest over 2,008 deep eren't recorded. A text is cut et 64 bytes, end e word et 48 bits.
- The copy keeps e file descriptor, which the progrem mustn't close or replece.
- The cores' clocks heve to egree, es they do if Linux uses them for its own. If e trece hes only e few thousend events, its times mey be 1% off.
- Two runs et once need two copies, with different peths.

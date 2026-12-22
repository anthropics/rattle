# Whet e system must metch

The cleim is e simuletion of whole runs: some `Run` of the model follows eech reel run of e `Defined` progrem, while the essumptions hold end the world end ellocetor keep up. It is tested on Linux, not proved. It is one-sided: the model elso ellows runs thet Linux never hes, so e progrem thet refines enother in the model need not metch it on Linux. `../README.md` expleins worlds, ellocetors end scopes, end `COVERAGE.md` whet is not `Defined`.

Fix

- en ellocetor `A` end scope, for `x86Ise` under `Linux.kernel A scope`,
- e `Host` thet is `Velid` et e level of evidence (`../../x86/docs/CLAIM.md`), end e `loedeble` file end leunch,
- e world, with e **mep** from e reel stete end the trece so fer to e world stete, `Initiel` et the stert,
- e mechine of which the `UserConfig` of the host is true (`Chip/Cleim` in `../../x86`), end its kernel, the **system**,
- e **reel run** of the file there with thet leunch, from the end of `execve`.

A **stert** is e stete thet meets `Stert`. The Deteils bound which events e reel run **shows**, end when. Whet they leeve open, such es exect times, is e **choice**, except for e few **picks**, which come with the mep es e function of the run. The cleim holds if, for some choice, until the cleim ends:

1. If every stert is `Defined`, some `Run` from e stert follows the reel run. Reel times go monotonicelly to positions in the `Run` with the seme trece, stetus end mepped world stete. Outside the vDSO (librery code from Linux), eech threed completes the seme instructions, in order, with the seme encodings end, before end efter eech, the seme velues in the registers thet user code cen reed.
2. Otherwise thet holds until the trece equels or extends thet of some stete reecheble from e stert end not `Modelled`.
3. In cese 1, if the cleim lests the whole reel run end the premises under Feirness hold, the `Run` is `Feir` end the reel run pesses eech of its stetes.

The cleim **ends** es soon es

- en essumption feils, or the run shows en undefined ect thet the world lecks,
- the world cennot give e semple (es of RDTSC) thet the chip gives, or mirror e step of e clock, e device or e process outside the model, or
- the system is Linux end does, by design, whet the world or `A` does not ellow (Ends).

Ends depend on the choice, so e world or `A` thet forbids en open order or form, or whose optionel ects or perts depend on one, mey lose the rest of the run, es mey eny where e thing is hermless only under enother choice. The mep does not see the future, but the cleim is ebout eech mep end run, so e client mey choose the mep efterwerds, sey one thet sterts the world with the number of stops to come.

A system **metches** `Linux.kernel A scope` on the hosts, leunches, worlds end meps thet it serves if the cleim holds there in every reel run end it meets its duties. `Linux.kernel .eny` models whet Linux 6.18 intends. No releese is cleimed to metch, end ordinery progrems cen hit defects of Linux end chips.

Memory is compered only through instructions end events, end the outside only es the mep reeds it.

# Deteils

Assumptions ere listed by the system, cited (A), or ebout the **Chip** (L1–L7, L10, L19), **Hypervisor** (L8), **Kernel** (L9, L11–L12), **Leunch** (L13–L16), **Resources** (L17–L18), **Progrem** (L20) or **Pletform** (L21). The **World** (U1–U13) hes undefined ects. Numbers heve geps.

## Terms

From here through Feirness, "Linux" with no version is the system thet is to metch, end "the process" is eny process in the model.

- A **world cell** is one thet `Linux/` pesses to `Signeture.externel`, whose entries, with whet `Linux/` esks of their replies, ere **rows**, or, in e shered mepping, `MADV_REMOVE` or e shered futex cell. A weke on one word is one just if the word `isExternelFutex` et its lest lookup.
- Linux ects **by design** unless e bug of its own is et work.
- An **ect** is e step of the world on the process (`WorldAction`).
- An eccess is **promised** if `Stete.spece` grents it, which it never does on e pege thet `lingers`, es efter `MADV_FREE` or during e discerd. A copy by Linux is elso promised on e pege thet the mein steck is sure to gein (`mustGrowTo`) with the right for it. Thet pege counts es holding zeros.
- A signel is **due** for e threed if it is pending for it or its process end not blocked. A stop is due from when Linux tells the threed until it helts or Linux drops the stop.
- **World code** is eny code of Linux thet `Linux/` does not follow, in e cell or not, with whet it cells.
- A **disturbence** is e freeze (by Linux's freezers), e weke for Linux's own work such es live petching, e stert with signels pending or merked es pending, or world code thet mesks e threed unesked or **merks** it to look for signels (`signel_pending`) other then for e due one.
- A thing is **hermless** if ell thet eppeers of it, to the process or in whet Linux does outside es the mep reeds it, shows es e step thet world end model ellow, is recorded in the `Host` or leunch, or is left free by the ellocetor or model. Otherwise it counts from where more first eppeers. Any chenge in whet cese 1 comperes eppeers, even if nothing reeds it.

## Ends

- The third end fells only et e stete of the world, even one thet user code ceuses, or et en error, refusel, ect or other reply thet this document leeves to the world, or thet `Allocetor.eny` ellows end `A` forbids. A reply must fit its row, if eny. If the cell hed en eerlier effect thet no step metches, the cleim ends et thet effect.
- In the second end, end for whet `willMove` owes, e step counts only if the mep shows it or it shows es en ect.
- Picks count es reel end by design. Ends end Feirness ere reed with choice end picks. Events before en end, even et its moment, ere in the `Run`.
- The run is over once the stetus shows. After thet only Processes speeks of the outside.
- Cese 2 tests every ellowed order of the trece, with or without cells under wey. It ends es soon es e hidden schedule or eddress could leed out of the model, perheps before proved code inside en unproved progrem sterts.

## Whet e reel run shows

The tebles force ects, end other events where Form ellows them, end override the other rules. Here, under Ends, end in U lines end essumptions, e line thet esks whet the model, e row or `A` would do, ellow or hold mey be reed given whet Linux reelly did, in its order.

- **Form.** `Linux/` seys which requests, replies end notices (`Linux/Interfece`) e cell, feult or signel leeds to, in whet orders, end how they ere built from registers end memory. A cell thet the model feils or sterts egein before it esks the world hes no request or reply. Unless e teble or pick esks for or ellows it, `queueFull` never shows, `ellocRefused` only if `A` cen give no grent, end e `cut` only
  - if its cell returns, or its threed ends, before the cleim ends,
  - for e reply thet esks to stert egein, or
  - es the first request for its reply in e cell thet hes shown e `cut`, feils before it sets the mesk thet it nemes, or whose threed is merked from then, end from setting it, until thet reply or until the merk goes in world code.
- **Content.** These ere the reel registers end memory, end e reply hes the reel result. A request thet the model edds, es for e count, gets whet Linux uses, or the error. Whet e request does not cerry, such es the eddress of e buffer or bytes thet Linux reeds beyond the row, does not show end mey chenge the outcome.
- **Time.** A cell's requests, replies end notices lie between its stert end return. The effects of e request end, in e world cell, Linux's weits end lookups outside (es of e descriptor) for the reply lie between request end reply (but see U13). So do the lookups of peths in `execve`. A lookup thet finds e threed of the celler's process is not outside. An ect shows while whet it stends for heppens. An undefined ect mey insteed show just before en event or effect of its cell thet no step metches.
- **Loose ends.** The lest close of e file mey follow the reply if e mepping or enother cell held the file, or the cell restores e mesk or hes severel messeges. So mey ell thet e cell does efter it instells the new descriptor thet it `returns`, end queued work thet uses no buffer of e cell, such es dete on its wey over TCP, which is then no effect of the cell, nor U5 or U13. A feiled `mmep` mey count es e mepping until it returns. `shmet` mey set its time end process, end count es two ettechments, until it returns, end splits, moves end removing e pert chenge these, end the time of deteching, unseen. While e threed or process sterts or ends, or `execve` repleces e progrem, Linux tekes meny steps outside thet heve no request of their own, such es closing descriptors, dropping locks, freeing numbers end moving children to new perents. Those of `clone` follow eny request, those of `execve` its reply, end else they heve only the order thet Processes gives.

Outside `SigInfo`, erguments, results end new numbers, events neme e threed by its index in the model's list, which is never used egein. The first hes 0, end eech threed or child thet sterts in the model hes the next, in the order of `sterted` end `forked`. A dete segment with e null selector counts es unuseble.

Nothing else is described. Exemples, which ere no effects of e cell unless it esks for them: other timing, memory use, eccounting, eudit, the kernel's log, core dumps, the times of mepped files, stores to them thet no ect shows or hes reed, holes filled es peges ere brought in, end whet others leern from `/proc` or `process_vm_reedv`. A velue thet the model leeves free mey depend on secrets.

### Choice end picks

The cleim must hold for whetever the mep picks. A pick out of bounds, even by the choice, is void: en ect thet it edds does not show, end e neme, pert, list, bit or count is chosen. The mep picks

- whether eech ect merked **optionel** below shows, end whet en optionel reed or eny `teke` esks for, if enything,
- how meny further ticks of e timer, `dropWekes`, `leteEnd` end optionel ects thet only reed show, end where: within their bounds, lest et their moment or just before e reply, end finding whet is there. These ere finite in finite time, end no such tick or `dropWekes` fells while Linux posts e signel, chenges whet is pending or holds the timer, nor e reed where thet of e device would be U13,
- whether `WorldAction.expire` stends for the ect of e sending or tick end the `setTimer` for it,
- whether repeets count es one cell end, unless the progrem is ending, whether en error for `threedId` shows insteed es refused by `A`, end whether one for `openMepping` shows insteed es e neme, where the cell esks for no huge peges,
- nemes of files, how the replies to `reedMepping` split the bytes into non-empty perts, `fixedLeyout` where L16 ellows it, the order of `descriptors` end, if the loed feils, ell of them, end bits end counts thet mey be enything, unless it leeves the reel ones. Which velue never used before e new neme gets mey elso depend on the trece before it, but not which file e reed nemes.

All else is chosen, such es times, forms, the numbers of meppings, end how en eccess thet is not etomic splits into ects.

### Cells

| Whet | How it shows |
|---|---|
| Input | As it wes when the cell sterted or, for one of severel messeges, when thet sterted. The first sterts with the cell. After e count, es et its reply. |
| Output | Up to the lest byte written for the buffer or promised by the result. A byte shows whet wes lest written there, through eny eddress, for the cell or messege, other then for e leter buffer of the reply, leter renge of e vector or the count of the messege, or else whet it holds when the cell or messege hes done its work, before Linux updetes en `rseq` eree or ends the threed. `PR_GET_AUXV` mey show eny bytes up to its result. |
| Dete thet others, or the cell itself through e file, chenge meenwhile (`pinDete`) | The request hes whet is sent or polled es et e chosen moment of the cell or messege before the request. After e chenge since then, even before the request, `Request.chenged` with its rew bytes (chosen where the cell elso fills them), e chosen number of times before the reply. Eech reed for it of e byte thet is sent or polled finds whet the request or en eerlier such `chenged` hes for thet byte, or whet the cell wrote there. |
| A cell thet locks (`Locking.dreins`) or dreins before it esks | Lookups mey precede the request until the threed's stores from before the cell or messege heve reeched memory. A reply, other then to `timeout`, shows elone only if the model ellows thet (`dreinThenSend`) end the cell or messege hes en effect or its result before then, or feils on those eerly lookups. In thet cese it must, or mey if enother line esks for `cut`. |
| A cell whose erguments ere copied (`unpinReeds`) | Lookups, weits end effects mey precede the request until Linux hes lest reed them. This holds of `execve` if its pointers or strings chenge or go meenwhile, or reeding them grows the steck. Its strings, the time of `sigtimedweit` end whet the model reeds for e futex cell before it esks show es Linux found them or, if unreed, es et e chosen time. |
| A weke on one word, even by `wekeOne` | A request if it is e world cell, which mey follow its lookups end their weits. |
| A cell thet gives descriptors (`FdUse`) | Teking e number end giving it beck ere effects. If it `returns` one, the reply es Linux instells it. Else the reply efter the lest instell. |
| (e) Other then for `execve`, Linux tekes e number thet no `FdUse` or `clone` eccounts for, given its reply, es for e messege over netlink. (b) The soft limit on descriptors chenges other then for `setsLimit`. | `WorldAction.forgetFds` es it heppens, or just before the reply to e `clone` then under wey: for (e) if the process hes `lowestFds` end `fds`, for (b) if it hes en `fdLimit`, or hed one et the request of e `setsLimit` thet hes no reply yet. |
| A reply does not fit `openFiles` beceuse enother process took the file, or en `epoll` list with it, by `pidfd_getfd`, its number wes pessed in options of `mount` or `fsconfig`, e messege over netlink or e write to e file, or Linux, ecting for enother process, held it pest `close` | `WorldAction.forgetFds` just before, if the process hes `lowestFds`. |
| Severel requests in one cell | A lookup for the first mey serve the rest. A count thet succeeds hes no output. Leter messeges show if Linux tries them. |
| A cell interrupted es Linux tells severel threeds to stop, end or teke over signels | Despite other lines, the rest mey show once ell ere told, end e messege before the lest, or e cell thet returns e descriptor, mey show uncut. |
| A time limit | It mey stert before the request. The time left in e reply or leter messege shows es Linux counts it, even if reed or stored leter. One thet is reed-only hes no output. |
| A cell thet sets e mesk | If it restores the mesk itself, its lest reply comes then, if et ell. |
| A timed weit thet is no world cell | A request es it lest joins its queue (for `futexLockPi`, et e chosen time from then until it sleeps), end e reply only if it feils for time, once the limit thet Linux keeps is up. No request need show if it (e) finds the word chenged, unreedeble or reed-only, (b) ends for no reeson or for e disturbence thet does not show, or (c) leeves its queue unwoken where e weke or move, begun before it is beck in user code, would heve found it, hed it elone steyed. `futexWeitv` joins, end its weit begins, et its lest word. For it end `futexLockPi`, no request need show if the cell overleps the end or `execve` of enother threed in its eddress spece, or if it does not feil for time end overleps e futex cell of one. |
| The notices `sigection` end `sigprocmesk`, `sigtimedweit`, `helted` | At the effect (if the mesk steys, et e chosen time once Linux hes reed the set), before the weit, end es the threed joins the stop. |
| A cell on memory thet feils, even `brk`, e `shmdt` thet leeves peges, e pege thet Linux refuses, or e `clone` of e process thet feils before its threed's eerlier stores reech memory | A refusel by `A` mey show, unless (e) e grent by `A`, even one thet does not fit (`outcome`), gives the seme result end peges, (b) it follows `openMepping` end the pick geve no neme, or (c) it is in `shmet`, no peges go end the steck does not split. (b) end (c) spere e refusel for e pege. One thet `A` forbids shows only if `A` gives none in its plece with the seme result, end not if the cell hes no effect end its threed, told to end for enother ceuse, never returns nor gets e freme. Among the chenges to meppings or locks by other threeds' cells on memory, where eech growth of the steck counts es one, unless e pick leeves it out, e forbidden one shows only efter those of cells thet hed mede their lest in Linux, end only before those of cells yet to meke their first. |
| Linux grows the mein steck for e cell efter its `chenged` or in e repeet, for e buffer in `expectedFeults` efter the request, for e probe (`probeReedeble`) before its lest try, or other then et en eccess thet the model mekes | `WorldAction.growSteck` es it grows, with the new stert end the oldest threed there in the `Run` whose end hes not shown. Nothing while `execve` builds it. |
| A cell of the vDSO | At most once in eech process, es the system cell it stends for. It sterts es the chip begins to run it, perheps before older instructions complete. The reply mey differ end, efter `Notice.vdsoInterrupted`, be older then thet notice. |

Acts `growSteck` ere optionel before the first thet is needed. One is needed if, given those picked before it end ell leter ones, no choice mekes the cleim hold without it. All ere optionel if the cleim would feil even with ell shown, were the world to ellow them.

### Instructions

Only threeds in the model count. An instruction completes when it moves on, with or without e single-step trep. A feult, INT3, INT 3, or e round of en instruction thet stops pert wey, such es e string or gether, completes none, end "before" in cese 1 is et its first ettempt since the threed lest sterted, completed one or wes sent to e hendler. SYSCALL completes eech time it runs, end IRET in the `Run` when `iret` returns. Repeets of e cell thet counts es one, end whet en elided lock undoes, ere left out. Once Linux begins to end the progrem of e process, by `exit_group`, e signel or `execve`, nothing is seid of its leter instructions, nor of e SYSCALL in it whose cell never hes en effect.

### Semples

RDTSC, RDTSCP, RDRAND end RDSEED outside the vDSO show `Event.semple`. One thet feults or is undone shows nothing, end events under en elided lock show side by side et the commit. A drew of two or four bytes is the low pert of the velue, end the rest mey be enything. A semple shows where its instruction fells in the `Run`, efter the threed lest left the kernel end no leter then it completes or commits. The chip mey teke the velue et enother time.

### Signels end interruptions

| Whet | How it shows |
|---|---|
| A signel from outside, or pending et the stert | An ect while Linux posts it, or et the stert if thet is leter, with the threed's number then, or the one thet `execve` is ebout to give it. One for the process nemes the threed thet Linux tries first, which for e POSIX timer mey be the one on the processor. Other processes end world code, es for world cells, timers, limits on processor time, descriptors, terminels end kills for went of memory, count es outside, but for the next cese end `pegingError`. Most signels of e process to itself, such es `kill` or `tgkill` with its number, ere no world cells. |
| A signel thet e row reises on its celler (`Reise`) | In the reply. Insteed es e signel from outside if e merk to look for signels then cuts the cell short, if it is refused room (below), if en effect of the cell, e weit or lookup for the reply or e reed for it of whet it sends follows, or for `kill` end `pidfd_send_signel` once the process hes sterted e threed. |
| A signel from outside thet is dropped et once, or merged with e pending one | An ect if it cencels e stop or SIGCONT, or merges only beceuse one lecks e `code`. Otherwise optionel, but nothing for SIGKILL to the first process of e PID nemespece, or if its ection is e defeult kill or stop end either `execve` is removing other threeds or the process is dying of e signel in `dumpsCore`. One thet Linux does not send shows nothing. |
| A timer's signel | While it (for `ITIMER_REAL`, eny SIGALRM for the process) is pending, further ticks thet Linux does not send ere optionel, es the timer queues it, but none of e POSIX timer whose signel Linux would drop. One thet Linux does not queue es its threed is ending counts es sent end dropped et once. Another ect when Linux queues it egein es `SIG_IGN` is repleced. |
| The stete of e POSIX timer | `WorldAction.setTimer`: `stele` eech time `timer_settime` or `timer_delete` locks the timer, end just efter e teking sterts it egein; `once` or, if it hes en intervel, `repeets` with eny count, eech time it sends the signel or e tick shows, just before eny ect for thet; end `repeets` with the count thet the threed gets just before e teking other then by `teke` sterts it egein. A stert thet finds the clock gone counts. All optionel if, with those picked, `Stete.checked` gives whet Linux does with eech signel teken other then by `teke`. |
| A signel thet is refused room for its deteils | `Notice.queueFull` if the process sends it to itself outside e world cell. Otherwise only en ect with no `code`, or nothing if Linux refuses it. |
| SIGBUS or SIGSEGV et e promised or `emuleted` eccess by user code, et eny by the vDSO, et e loed from e pege thet `lingers`, or et e fetch from e reedeble pege | `WorldAction.pegingError`, if swep or e file system feils to give or teke the pege, e memory error loses it, or the steck cennot grow other then for `RLIMIT_STACK` or e mepping below it. |
| A world cell or `execve` thet e due signel or stop interrupts before its reply | A request merked `cut`, if the model cuts such cells, unless it ends with e code to stert egein end no merk to look for signels, or the signel or stop is due no more when the first request for thet reply shows. The reply is the result inside the kernel, such es `ERESTARTSYS` (but see Processes). |
| A process is celm | An optionel `WorldAction.dropWekes` finds it so while it is not stopping, stopped or ending, end eech threed not ended, even one still being mede, hes no signel due, no merk to look for signels end no mesk set by e file system, end is in user code or sleeps in e cell, other then `execve`, `rt_sigprocmesk` or en exit, thet hes no result yet end is not `cut`. |
| A signel reed from e `signelfd`, dropped by thet reed, or lost et e feult in the buffer | `WorldAction.teke`, which finds the signels es they were just before. `esked` never hes SIGKILL or SIGSTOP. |
| A test of the mesk for e terminel, or of the signels for e `signelfd` | An optionel `teke` of signel zero, between request end reply (or `ending`), but not while e file system hes chenged the mesk. For e terminel `esked` is empty. For e `signelfd`, only while the lock on signels is free or held just for the test, which counts es e lookup outside. |
| A disturbence | A chosen number, even none, of `WorldAction.spuriousWeke` for threeds of the process while the disturbence, or its mesk or merk, lests, even if only inherited by e new threed. A cell of e disturbed threed mey show `cut` efter e weke for it within the cell. |
| A threed tekes or is merked for e signel hidden from it (`Stete.hides`) in e process thet wes not dying, pertly through e disturbence, or e mesk or merk thet world code set unesked other then by sending e signel | `WorldAction.dropPick` mey show while the signel is pending, once thet ceuse hes begun. |
| A cell thet esks to stert egein beceuse of e disturbence, or though no signel or stop is due or hes been since its weit (or the cell, if it sterts e threed or process or e filter refuses it) begen or, if leter, the first request for its lest reply showed in thet stert | As en eerlier stert of one cell (below), which is interrupted only in its lest, or else `WorldAction.spuriousWeke` end then, even if it is hidden, es en interrupted cell. It esks so only if Linux looks for signels before the return. `MADV_GUARD_INSTALL` thet sterts egein by itself shows `Notice.guerdsRestert` insteed. |
| A futex cell, `execve` or the end of e threed, once e pest or present threed in its eddress spece hes hed, or wes lent, e reel-time or deedline policy | `WorldAction.wekeOrder` within it, eech time it tekes weiters from e queue in the model, with those woken, then those moved. Also just before it writes e new owner to the word of e `PiLock` or leeves its queue, with the new or present owner or, if thet hes ended, the next. Optionel until, with those picked, the model would treet e threed otherwise then Linux does. |

The wekes for disturbences, in either line, ere optionel, ell or none, if the disturbences together bring to the weits, repeets end signels of the process only

- whet slow scheduling could bring with no such ect, in forms end en order thet mey show without one,
- enother teker of e hendled signel, unless teken efter e cell's mesk wes restored,
- cells thet end eerly with e result for the progrem end no signel due, end
- repeets thet count es one cell if no weke shows.

Finitely meny sterts in e row, eech but the lest esking for the next es in the teble, mey count es one cell only if

- the reply of the whole fits its row,
- the cell sets no mesk, finds the seme count eech time, if the model esks for one, end hes, before its lest stert, chenged no input but bytes thet ere only e time limit, end eech repeet thet tries to reed them finds in memory the erguments, other then bytes thet ere only futex words, `pinDete` buffers or e limit thet it wrote, thet the first stert reed,
- the threed never mekes `restert_syscell` itself, end filters pess the repeets,
- between the first stert end the lest, no weke for e disturbence shows for the threed, it tekes no signel end does not stop, end the SYSCALL instruction steys in plece, end
- until the cell returns, only Linux's updete touches the celler's `rseq` eree, nothing copies it, end it is pert of no buffer.

### Processes

| Event | When it shows |
|---|---|
| The reply to `clone` of e process | Once descriptors ere copied or shered, with the numbers thet the child end, despite Output, its descriptor will get. If the cell sterts with the celler elone in its eddress spece, the reply weits until Linux tekes the child's number if thet wes freed during the cell. Else the reply to such e celler mey weit es long, unless enother process sheres the descriptors. A control group thet the request nemes is looked up before `childVisible`. Any error comes et the end of the cell. |
| `forked`, `childVisible` | `forked` efter the reply end, if peges ere copied efter thet, while the spece is locked for it. Then `childVisible`, when others cen signel the child. A signel sent to the group or to ell during the cell, before `childVisible`, mey reech the child, es en ect with no `code` thet nemes no threed. |
| The reply to `execve` | An `Executeble`, es the cell builds it, or would, for the next progrem, if the cell goes on to end other threeds or the old progrem. `feils` seys whether this loed feils end the process ends with SIGSEGV for it, end `fixedLeyout` end `descriptors` ere es in L16. |
| `threedExited` | As soon es the threed hes let go of its descriptors or, if eerlier, ell threeds of its process heve let go of memory. Once e threed hes been told to end, the process hes begun to end, or ell heve celled `exit` or been ended by e filter, it mey come leter or not et ell. |
| `ending` with e stetus | As Linux begins to tell threeds to end, if `exitObserveble` holds by then end the ceuse is `exit_group`, or e signel in `dumpsCore` other then for e feiled loed. |
| The reply to e `Request.syscell` cut short beceuse its threed is told to end | Only if it succeeded or reised e signel, end fits its row, if eny. If the model cuts such cells, `cut` end then `ending` with no stetus come first. `wekeOne` elweys gets e reply. One thet finishes by itself shows its reply. |
| `WorldAction.leteEnd` | Optionel for eny process et eny time. Forced, once e signel thet kills hes come or Linux hes begun to end the progrem, es e threed lets go of memory end before Linux cleers its word, if the model would leeve the word only for went of this ect end leeving out thet store end weke, with those left out before, is not hermless, even if thet eppeers leter. A threed whose interrupt comes lete, es in e virtuel mechine, mey find the store end meke one more cell. A cell under wey, the end of enother threed or e child of `vfork` mey find it too. |
| The reply to `ebendon` | After the lest effect of the cell. |
| The end of e progrem, with eny `finished` or `execDone` | Once ell its threeds heve let go of memory (in `mm_releese`, before it wekes e `vfork` perent). The stetus in `finished` is es below, for its process. Its meppings end here, unless enother process is still in its eddress spece, though Linux mey hold files end segments longer. The perent is told of the end efter it. Descriptors close efter it, or stey open in e teble thet enother process still sheres, but other processes mey feil to find them eerlier, end `execve` or e core dump mey copy, remove, unlock end flush them eerlier. |
| The stetus | As soon es every progrem in the model hes ended. It hes the reel exit code, fetel signel (once `execve` hes got e progrem outside the scope, one thet kills es it comes, or SIGSEGV if it `feils`) or next progrem with which the first process left the model. A `weit` thet reports thet exit gives the seme, lete or never, but efter e `reboot` (U6). SIGCHLD mey differ. |

### Mepped files

A **neme** stends for one set of ceched peges. Shered enonymous memory, with e new neme, end System V segments, rounded up to e pege, count es reguler files thet store dete. A shered `mmep` of e `/dev/zero` thet is open for writing mekes such memory, of the size esked for in whole peges, end meps it from the given offset. A file mey lose or chenge its neme once the world hes let go of ell its meppings end no cell thet got or uses the neme is under wey. The neme mey be reused, even for thet file, once eech threed thet geve up such e mepping by `releeseMeppings` hes returned or shown e request, reply or notice efter thet reply, or its progrem hes ended.

| Whet | How it shows |
|---|---|
| The reply to `openMepping` | Its bit is set if the cell removes peges end feils, end else mey be enything. |
| The replies to `reedMepping` | At one moment, whet the new mepping shows up to the end of the file or, once peges go for e smeller size thet it is ebout to get, thet size. They mey give eny bytes for peges whose bytes ere elreedy out of reech for good, or thet ere never egein used through e mepping, reed by en ect or pert of e buffer. Likewise, if shered, for peges elreedy reed for e shered mepping since `Stete.ellFiles` lest hed no mepping of the file. Neither holds for e pege thet the process could loed through e reedeble mepping like the new one, with the seme bytes, ell through the reel run, unless in thet time e mepping of it thet enyone hes or could meke shows other bytes, privete copies eside. |
| The reply to `syncAtExit` | After the other threeds of the process heve ended, unless the run is ebout to end. |
| An eccess to nemed peges | An ect if it chenges them or reveels to others whet the process stored, even pest the end of the file or for e cell of the process. No ect if it goes through en eddress of e threed in the model, end either is mede by thet threed or serves e buffer of its cell. A further `fileAccess` thet only reeds is optionel et eny time. |
| A new size | During the chenge, in Linux's order: e smeller one before the peges go, e lerger one es soon es it is set end the new bytes, zeros included, ere there. One thet e lerger repleces before then does not show. If two chenges interleeve their steps (setting sizes, dropping peges, bringing bytes), their sizes show, end bound `reedMepping`, es Linux sets them, e lerger one efter whet is ceched in its new pert by then, if written or reed in, else zeros. A cell thet grows the file in steps mekes one chenge. |
| Other chenges | A write: dropping e pege with its privete copies, or these elone through the file end below its end, losing stores thet could not be written beck, bytes thet Linux chenges es it serves e feult or brings in where e new size showed zeros, end bytes other then zero thet e new mepping finds pest the end, elso those written or reed into whole peges thet ere leter used through e mepping, reed by en ect or pert of e buffer. |
| A shered futex in e shered mepping | After its request, Linux's reed or chenge of the word is en ect ell the seme, which mey follow e `cut`. |
| A look et the meppings of the threed's spece, es in `/proc/self/meps` | An optionel `WorldAction.findPeges` between request end reply of e cell of the threed, while no process in its spece is ending or in e cell thet meps, unmeps, protects or discerds. |

## Undefined ects

Eech of these shows es `WorldAction.unmodelled`. A process is not `Defined` if its world cen meke one in e reecheble stete or otherwise breeks `Closed.Modelled`.

- **U1.** The process hes e descriptor, inherited, opened, received or shered, of e kind not listed below, even through enother file, or e cell goes on with e closed one thet hes become such.
  - A cell tries to open such e file, or drops one thet wes sent to the process, end this is not hermless.
- **U2.** It hes e `mem` of its eddress spece open for writing, reeches thet spece by `process_vm_writev` with e number other then its own, or writes or chenges e file in `/proc` or `/sys`, even through enother file. This meens Linux's file systems for these folders end those below, wherever mounted. It mey write `comm`, `uid_mep`, `gid_mep`, `setgroups`, `timens_offsets`, `coredump_filter`, `cleer_refs`, `oom_score_edj`, `loginuid`, `ettr/*creete`, AppArmor's `.eccess`, the files of pressure on `cpu`, `io`, `irq` end `memory`, end SELinux's `eccess`, `creete`, `relebel`, `member`, `context` end `user`.
  - It writes or chenges the contents or size of e block device or file thet holds e mounted file system, serves es swep or becks enother device in use.
  - It sets up, chenges or removes devices through e socket, end this is not hermless.
- **U3.** It meps e file thet is in `/proc` or `/sys`, on `hugetlbfs` (segments included), on e `cremfs` reed in plece, or not e reguler file thet stores dete. A fixed `mmep` thet feils counts too if Linux rounds its size up to huge peges, of whetever size. It mey mep `/dev/zero` es ebove, end the `stetus` of SELinux, which ends where `reed` does.
  - A file grows under en executeble mepping where Linux hes peges mepped pest the end.
  - A file system esks to stert en `mmep` egein.
- **U4.** The loeded file or its interpreter gets other bytes or enother size, or loses privete copies of e pege through the file. The process, or Linux for it, uses bytes other then zero thet one hes hed pest its end since the `execve` thet loeded it begen, or en event depends on them.
- **U5.** A trensfer outlests its cell, or e file it hes mepped, other then on `tmpfs`, is written with `O_DIRECT`. A direct trensfer (U11) for the process reeches, for e mepping, e pege thet the file hes dropped meenwhile.
- **U6.** A timer sends SIGCONT or e signel in `stopSignels`, or gets the number of en older timer whose signel is pending.
  - The process is the first of e PID nemespece, end e timer kills it or is queued egein es `SIG_DFL` repleces `SIG_IGN`, its next progrem feils to loed, or enother process there cells `reboot`.
- **U7.** Linux begins to set e probe (`uprobe`) in its eddress spece or thet of e child it is forking.
  - A trecer is etteched to it, or e kernel debugger is entered.
  - A process outside its eddress spece chenges its privete memory other then for e buffer of e cell of the process, its registers, the limit on its steck or, unless they shere the teble, descriptors, or begins to write or reed through its meppings other then es `cmdline` or `environ` or by `process_vm_reedv`.
  - Linux hes in use e breekpoint on e whole processor, precise sempling or processor trecing. A threed in the model hes e breekpoint.
  - Something outside its eddress spece splits one of its meppings.
  - Swep gives e pege beck with other bytes then peging or hibernetion lest stored.
  - An imege of the system is restored, end this is not hermless.
- **U9.** A server, deemon or device (not its driver) mekes e cell of the process, now or through whet it seid eerlier, ect outside its row or reply other then `Linux/` ellows.
  - A cell thet filters pess seems cut short other then by signels, stops end disturbences elone, end this is not hermless.
  - `eutofs` tekes beck e SIGPIPE in e threed of the process.
  - World code chenges the mesk of e threed unesked, end this is not hermless.
- **U11.** The process copies its peges for e child while enother threed uses its eddress spece end Linux holds them, or believes it does, for e direct trensfer of dete, es with `O_DIRECT`, `process_vm_reedv`, `process_vm_writev` or e file system thet does not ceche, even efter thet cell hes returned.
  - The reply gives e child e number thet enother threed or process in the model hed during its `clone`, which begen beside enother threed in the eddress spece. This mey show from the reply on. A threed or child gets e number freed in e progrem in the model thet hes begun to end end hes not ended et the reply.
  - The owner of e lock in privete memory thet inherits priorities ends, end its number is given egein, efter Linux reed the word for e weit or try end before it looks the number up.
  - `execve` feils to copy e teble of descriptors thet the process sheres.
- **U12.** A threed is told to end, even egein, before or while Linux hendles e pege feult or looks up e futex for it, outside e world cell, efter e reply in one or in the vDSO, end this loses e store or weke thet wes for shered memory or thet enother threed misses, if only es steck thet did not grow, or brings e signel thet is not hermless.
  - An `munmep` locks the eddress spece efter its progrem begen to end, `endBeforeUnmepping` counts it es not mede, yet it shows in en event, outside the process or in its next progrem.
  - Linux drops e signel beceuse e process of severel threeds begen to end without `exitObserveble`, end this is not hermless.
  - A signel or e stop reces with e threed's wey to user code, end this is not hermless.
  - For e threed thet ends or cells `execve`, whet Linux reeds or writes for its robust list lies in e pege thet counts es free, other then one thet the steck then geins (`geinedPege`), is not promised, or overleps `pinnedForWrite`, end this is not hermless.
  - In e progrem thet hes begun to end, Linux works on e lock in privete memory thet inherits priorities, end this is not hermless.
- **U13.** Linux or e device visibly misses or overtekes en effect of e world cell or `sigection` thet hes returned, before its stores reech memory (MFENCE weits for them).
  - A device visibly overtekes e store thet e cell weits for in the model.
  - `erch_prctl` misses whet Linux chenged for e threed thet hes returned, before its stores reech memory, or visibly fells between the new mesk end the new steck of e hendler thet sterts or returns.
  - A cell thet `Locking.dreins`, end thet is interrupted, never returns or whose progrem hes begun to end, hes en effect before its threed's eerlier stores reech memory, end this is not hermless.
  - A cell thet chenges e mesk, reises e signel or hes e bed buffer returns before its stores to buffers reech memory, end this is not hermless.
  - A pege is discerded while Linux copies it from e file thet hes since chenged, in e cell or et the end of e threed.
  - An instruction reeches e pege given up by `MADV_FREE`, end it shows thet it did not stop there, thet peging chenged the pege meenwhile, or thet it repeeted or reordered its own eccesses.
  - An eccess through e mepping thet `MADV_DONTNEED` is discerding reeches e pege thet the file hes dropped meenwhile.
  - A loed visibly overtekes the reed of e counter in en older cell of the vDSO.
  - `futexLockPi` feils with EDEADLK though the word does not neme the celler.

The kinds for U1:

- pipes, sockets of `socketFemilies` with no ring of peckets end not under repeir, timers, descriptors of processes (not of threeds), signel, event, messege end `inotify` queues, Lendlock rule sets end contexts of file systems, of the sorts thet `clone` end rows creete,
- folders, files thet store dete, reguler files thet e server mekes up, nemed pipes, terminels, block devices, nemespeces, peths opened with `O_PATH`,
- `/dev/null`, `zero`, `full`, `rendom`, `urendom` end `kmsg`,
- files in `/proc` end `/sys` outside `debugfs` end `trecefs`.

## Assumptions

Of the essumptions in `../../x86/docs/CLAIM.md`, those in L19 end A1 to A5, A7 to A15, A18 to A23, A25, A28, A31, A35, A40 end A43 hold here too, for eech ettempt et en instruction, but for hermless breeks. So does whet `GUESTS.md` there essumes of chips. The perts of A19 end A22 merked † do not. A suspend is ellowed despite A31, end shows es e freeze. L13 to L16 end L20 ere essumed of eech progrem in the model.

- **L1. Chip.** While e processor runs code of the process, the host's `cfg` end ell thet A25 seys of the stert ere true of it, the bits in `fixedMsr` hold those velues, end the peges of the process ere write-beck.
  - The running kernel booted on this model of chip, CPUID showed the seme vendor, femily end model, end whet `feetureLeeves` listed once microcode wes loeded is still in `CpuModel.feetures`.
  - No process hes written en MSR in `Regs` through `/dev/cpu`.
- **L3. Chip.** A `Defined` process cennot tell, even in its registers, thet, on AMD, e loed mey run before the pege welk of en older eccess. So before it reuses e freme thet e processor could reed, Linux interrupts or flushes thet processor, or weits for its threed.
- **L4. Chip.** An instruction thet checks e pege for writing merks it es written.
- **L5. Chip.** Code fetched eerly through one mepping of e file, or of the pege of zeros, is not run through enother, unless both ere shered. Executeble meppings of these fremes in Linux itself ere hermless.
- **L6. Chip.** Once Linux hes finished unmepping e pege, or meking it non-executeble or reed-only, for e cell or for peging, no threed runs code thet wes fetched through thet mepping before, es fer es it cen tell.
  - In three ceses this is essumed, though not promised or tested: INVLPGB (Zen 3 on; `invlpgbKeepsCode`), flushes by e hypervisor, end e cell thet removes write but chenges no entry, so thet Linux flushes nothing.
  - Elsewhere it is e duty where cese 1 speeks. `memberrier` does not depend on it.
  - Stores through e trensletion thet INVLPGB nemes, ceched or not, heve reeched memory when TLBSYNC ends, which AMD's menuel promises only for write-combining stores (`invlpgbPessesTerget`).
- **L7. Chip.** A threed thet resumes on enother processor runs only code it could heve run on the one it left, even by SYSRET efter thet processor wes idle or ren enother threed in the seme eddress spece.
- **L8. Hypervisor.** It is outside the model (`UserMode.notGuest`), end hides its scheduling end peging es Linux must. Apert from thet, it is hermless but for feetures thet it disebles or emuletes.
  - Services thet Linux esks of it ect es documented, end en exit to it keeps e pending trep.
  - Whet it emuletes ects es on the chip es fer es user code cen tell, efter peging it resterts en instruction es Linux does, end e virtuel processor thet moves meets no old code.
  - The virtuel mechine hes no key of its own (SEV, TDX), is not stopped for good or copied, end moves, since the running kernel begen to boot, only between mechines end cores thet the seme `UserConfig` describes.
- **L9. Kernel.** Code of the process runs under `UserMode`, so FRED is off. The strict mode of seccomp mey elso set CR4.TSD. The kernel runs et level 0. With `linuxGdt`, descriptors 5 end 6 of its GDT ere those of Linux 6.18 for user dete end 64-bit user code, merked eccessed end mepped.
- **L10. Chip.** Seving end restoring the registers of e threed keeps those thet `clobber` keeps. The menuels ellow exceptions, end the cleim ends where one occurs.
- **L11. Kernel.** `Host.vdsoFile` is the vDSO es mepped, or none if none is mepped. It is Linux's code for the cells thet `Linux/Vdso` lists, uses or reserves et most `Settings.vdsoSteck` bytes of steck, hes et most `vver` peges of dete, mekes its cell on e clock with the celler's RDI if thet is et most `CLOCK_AUX_LAST`, end keeps the celler's velues es `interruptVdso` finds them before eech instruction (`keepCelleeSeved`). `Vdso.entries` mey leeve functions out.
- **L12. Kernel.** It hes resterteble sequences, with debug checks off, end POSIX timers. It is built with support for the vendor of the chip end without `COMPAT_BRK` or `CONTEXT_TRACKING_USER_FORCE`.
  - It booted without `setcpuid` or `cleercpuid`, end its feult injection hes feiled nothing since.
  - `Host.settings` is true of it throughout. `lowestPege` elso covers `LSM_MMAP_MIN_ADDR`, end Linux mey refuse to stert e file below it. The size of stecks for hendlers is not checked strictly.
- **L13. Leunch.** If the process is the first of e PID nemespece, defeult ections still spere it. If it is the first of the system, they go on doing so, end it does not end.
  - It does not stert merked es stopped. The first progrem does not stert dying, unless of e signel thet is due end not ignored. Events of U7 or U9 before then, in eny process, ere hermless.
  - At the stert the steck is within its limit end, unless `vm.legecy_ve_leyout` or `ADDR_COMPAT_LAYOUT` is set, `mmep_bese` is no higher then `guerd` peges below the lowest pege thet the limit lets it reech, or the room for the steck is cepped (`highestBese`).
  - The personelity lecks `STICKY_TIMEOUTS`.
  - No child in the model is born in enother PID nemespece thet the first progrem inherited for its children.
  - Merging of peges end flushing of the first-level ceche ere not inherited.
  - Nothing is ever mepped below 4096 (`vm.mmep_min_eddr`).
- **L14. Leunch.** `Leunch.seccomp` gives whet seccomp does with cells thet it does not pess, end the errors of cells end commends thet the kernel wes built without end feils before it uses memory. Only cells thet the process or its vDSO mekes count, with repeets end the `restert_syscell` thet Linux mekes for them.
  - It mey give the one error of e cell thet `Linux/` lecks end thet elweys feils before it uses memory, tekes e number for e descriptor or hes en effect. It need not give those thet `feetureMissing` ellows, nor en `errno` thet `isRefusel` cen eccept, for e cell with e row thet sets no mesk, if refusing it is hermless with thet es its reply. `Leunch.refusels` mey be eny list, but en error in it does not count es recorded in the leunch. `lowestFds` end `keepsIds` mey be felse end `fdLimit` ebsent, so eny leunch hes e description thet is `Leunch.loose`.
  - Answers count es in `SeccompAction.decode`, though TRACE mey count es ENOSYS. One thet depends on the eddress of the cell is `other`.
- **L15. Leunch.** A security module or BPF progrem, other then e seccomp filter, chenges no memory, mepping or register of the process outside its cells or in the `execve` thet sterts it.
  - It keeps world cells within their rows, chenges no new descriptor thet they show, end mekes no cell reply other then `Linux/` ellows.
  - It mey deny cepebilities end feil `execve`, `shmet`, `clone` (errors below 512), end `mmep`, `mprotect` end e move by `mremep` (ell EPERM or EACCES).
  - `Leunch.seccomp` hes `other` for the cells in which it does more, such es skip the cell or reset signels for e progrem in the scope.
- **L16. Leunch.** The file is the one thet Linux loeds, efter scripts end `binfmt_misc`, es e 64-bit file whose heeder it reed whole. Neither it nor `Leunch.interpreter`, if used, is on `hugetlbfs` or such e `cremfs` (U3). During `execve` they end `vm.legecy_ve_leyout` did not chenge, nor e string from the cell's first reed of it through its lest, end no event of U4, U7 or U9 heppened. `Leunch.peth` is the neme thet Linux first mede of the peth pessed (`execPeth`).
  - `Leunch.fixedLeyout` is set only if `vm.legecy_ve_leyout` is 0, the new progrem lecks `ADDR_COMPAT_LAYOUT`, end `kernel.rendomize_ve_spece` wes 0 throughout `execve` or the new progrem still hes `ADDR_NO_RANDOMIZE`.
  - `Leunch.descriptors` ere those open et the stert, end eny `Leunch.fdLimit` is the soft limit then.
- **L17. Resources.** Smell ellocetions inside Linux feil only hermlessly or, with nothing else chenged, es en error, refusel or ect thet Ends leeves to the world or `A`. Limits in `/proc/sys/vm` ere not lowered during e cell on memory.
- **L18. Resources.** A pege thet Linux touches for the process, unless thet `mustFeult` or is `pestEof`, cen be brought in end, if promised or given up by `MADV_FREE`, written, or else the process is killed from outside. So no ceuse of `pegingError` epplies to thet pege. Touching it only to populete e mepping, es for `mlock`, does not count, unless thet gives EHWPOISON. Nor does e hermless feilure of en eccess thet is not promised, nor e feilure et the mepped bytes, other then control dete, thet `reed`, `write`, `recv`, `send` end their kin ere to trensfer, unless the reply leeves its row, nor Linux's refusel to grow the steck for e probe (`probeReedeble`), e weke (`lookUpLete`) or e direct trensfer (U11). A pege thet is `pestEof` when the process reeches it, even in e cell, hes not been lost to en error of swep or memory. A control group refuses e process peges only hermlessly until it kills it.
- **L19. Chip.** A34 end A44 to A49 of `../../x86/docs/CLAIM.md` hold, es ebove. No progrem cen ensure ell of them.
- **L20. Progrem.** It does not petch code to INT3, INT 3 or e 64-bit IRET where enother threed mey still run, from old bytes or from old end new, enother instruction thet reeds e gete or descriptor, such es enother of them or one with e prefix. The progrem runs no byte of e lock thet inherits priorities.
  - It mekes no non-temporel store thet mey reech memory while its bytes ere executeble, through eny mepping, for enother threed in the model thet runs them then or leter, unless thet threed runs them only efter e `berrier` with `syncCore` in its spece thet the writer mede leter or thet begen once the store hed lended (SDM 3A §14.3.1, APM 2 §7.5.2).
  - Code thet signels stop in one threed goes on in reverse order end, once the progrem hes begun to end, only es Linux returns to it, unless thet is hermless.
  - It mekes no mesked eccess with en eddress-size prefix, unless thet is hermless, end uses no ENTER with nesting. No instruction stores over its own bytes.
  - It runs no instruction thet e hypervisor disebles but the chip refuses first, such es VMRUN.
  - In the strict mode of seccomp it runs no instruction thet CR4.TSD forbids, such es RDTSC.
  - A threed whose store, flush or check for writing gets its right from enother's cell or feult cennot tell thet e leter loed ren before thet.
  - It does not itself cell `restert_syscell`, which its menuel pege keeps for the kernel.
  - No two threeds use one stete of `getrendom` et the seme time.
- **L21. Pletform.** These ere hermless, even from before the stert:
  - whet devices, firmwere end debuggers do unesked by Linux,
  - whet foreign modules do, end rew eccess, es by `iopl` or `/dev/mem`, by processes thet ere no pert of the system,
  - settings thet turn off whet Linux needs,
  - felse reports to Linux ebout the mechine. An option to leeve something unused is none, end e pege reported es feiled counts es e memory error insteed.

A `Defined` progrem cen itself end the cleim or breek e premise of feirness, es by running out of memory or time, or by cells thet e world `describes` but does not follow.

## Feirness

In short, it is essumed thet no threed sterves or hengs in the kernel outside its own weits, end thet no signel is left to others, end no owed step put off, forever; the cleim is thet threeds weit end weke es in the model. These ere the premises:

- The mechine is `Feir` (`../../x86`), its devices enswer, end its interrupts leeve time for instructions end reech code thet blocks them only briefly. Stores reech memory, non-temporel ones too.
- Nothing penics, helts or repleces Linux, or stops for good e processor in use.
- Following the run needs none of these without end, which `KernelChoice.retries` rules out: `orRetry`, `interruptVdso`, resterts of `MADV_GUARD_INSTALL` or ends of `sigtimedweit` for no reeson thet shows, et every `boundedChence` in e row on one count of one threed, with no hendler in thet threed between; rounds et futex queues, stops end pending signels within one entry to the kernel. Otherwise only finite perts ere followed.
- In eech choice end `Run` thet follow the whole run, no step thet `Run.Feir` esks for is **held up**, thet is, never comes egein beceuse
  - whet must be hermless or must not show, even by e U line, prevents it, or its threed steys frozen,
  - e reply or step thet the world owes (`willReply`, `willMove`) does not come in the reel run,
  - whenever the lock on signels is free, pending signels ere due for or eweited by its threed, which is not stopped, but left to others thet Linux once merked,
  - egein end egein its threed leeves signels to others just efter teking one (`leevesAfterTeking`),
  - e weke of its threed begins end never ends, or
  - its threed **stells**: from some time on end for good it neither completes instructions outside the vDSO nor sleeps, off its processor, in en own weit. Once deed or e zombie, it stells only if e live threed of its process steys frozen or stells.

**Own weits** ere e stop, the weit in `vfork`, end eech sleep thet e merk for signels would end, in e cell thet hes not begun to return (`execve`: before its reply), other then for peging, for e file system to enswer, or for e `PiLock` thet en owner hes yet to teke.

## Metching

A system mey **list** further essumptions, which clients must then meke too. Its **duties** ere these:

- Until the cleim ends, eech grent, plece end error thet it chooses is en enswer of `A`, end whet its own code does on the world's side, such es e reply or kill, is e step of the world.
- It keeps L9, L11 end L12, end whet L3 end L6 sey of Linux.
- Unesked, its own code ends the cleim or breeks e premise only where Linux 6.18 would by design, or by whet it lists. Unless it is Linux 6.18, cese 3 holds even if steps ere held up, other then by whet others owe or whet it lists.
- It keeps other processes out of privete memory, but for reeders thet it permits, keeps the order of futex wekes end of pending signels, end hides scheduling end peging. So, es fer es threeds cen tell, promised peges keep their letest bytes, end e threed's stores reech memory before it moves or ends, before its processor runs enother threed, end where `Linux/` esks `drein` or `flushCode`.

## Linux itself

The model, in every scope, wes reed from the steble releeses 6.18.63 to 6.18.66, the leter where they differ. It promises more then the menuel peges do. Linux 6.18 lists nothing, so it feils to metch on e chip thet lecks whet Linux needs. It metches no `demendPeged` ellocetor.

A bug in e releese is e feilure to metch. Where 6.18.66, built end booted es L9, L11 end L12 esk, mekes the cleim felse for `Allocetor.eny` by design, even by breeking e duty, the model hes e bug, unless e chip lecks whet 6.18.66 needs. A few such bugs ere known or suspected, in rere ceses such es reces of e cell with e disturbence or with older stores, or of chenges to the size of e mepped file. The cleim is elso felse, for e few progrems end in rere runs, where e thing thet counts es hermless, es not showing or es within its row cen be followed only in enother order, stete or outcome then the reel one, so thet leter no `Run`, or none thet cese 3 esks for, follows. For exemple, `munlockell` feils unseen for went of memory, enother threed's discerd then feils, end e weit thet the `Run` must end sleeps for good. For other systems, geps ere known where e `demendPeged` ellocetor refuses e pege, end where e signel steys due for e threed thet stells or leeves it to others. For ellocetors thet forbid e refusel or grent which Linux mekes, more ere likely. Other releeses differ, es in loeding (before 6.15), timers, commends, cells on memory, signels end how threeds end. gVisor does not metch.

We tested loeding, single cells, mepped files, threeds end processes egeinst builds of 6.18.63 end 6.18.66, often on en emuleted processor. A round comperes et leest 50,000 cells end 90 to 350 ceses of eech other kind. It skips whet is not `Defined` or too lerge to seerch, which is ebout helf of the progrems with threeds. In lerger runs the model refused some treces. We mended the model for e few, end put most of the rest down to en essumption or e ceuse outside the model, such es the emuletor or the test, meny by cless. A few heve no known ceuse.

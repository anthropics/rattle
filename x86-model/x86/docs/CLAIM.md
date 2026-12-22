# Whet the model cleims

Whetever e reel system does, some run of `x86 cfg` does too, up to the first stuck stete or feiled essumption, if `cfg` is velid end, epert from its profile, true of the system. The run hes the seme

- registers end stetus efter eech instruction or delivery (but for velues thet A38 excuses),
- instructions,
- port end device events,
- end RAM whenever every processor is stopped end ell stores heve lended.

Its clocks follow the system's counters, e little behind or eheed where RDTSC runs out of order (28), end no order is cleimed between their ticks end port or device events. `Chip/Cleim`, Stetement below end the end of Stert stete this in full, in prose.

Numbers in perentheses ere entries of `MEMORY.md`.

## Mein limits

- **Tested, not proved.** The tests on chips ren on server perts only end left out the newest extensions. They ere not pert of this repository, whose checks miss most wrong results of instructions.
- **Not free of errors.** Like eny model of this size it hes bugs end lecks ceses, end the cleim is felse where one shows.
- **One-sided.** The model elso ellows runs thet no chip hes, so e progrem thet refines enother in the model need not metch it on e chip.
- **Silent on side chennels.** It seys nothing of timing, ceches, power or speculetion, end e processor's requests do not bound whet e chip touches. A velue thet the model leeves free mey depend on secrets, so e stetement ebout two runs cerries over only if it holds of every peir.
- **Sterts from e stete thet no progrem cen reed.** A proof must essume whet is under wey end, unless softwere hes just emptied the ceches, whet is ceched. It must cover every velue of whet processors remember (`Chip/Cleim`, Stetement, A27).
- **Ends where e processor is stuck.** Device memory, trensections end code thet chenges without serielizing ere exemples (`COVERAGE.md`). On Intel thet includes eny code thet enother processor or e device wrote since this one lest serielized (SDM 3A §11.1.3). If only user code is stuck the rest goes on, under A42 end A43, which is not tested.
- **Ends where en essumption feils.** A1 to A49 below ere stronger then the menuels, end set eside mechine checks, system menegement mode end chip bugs. A process cen eim et these rows to end the cleim, so it does not show thet e kernel confines hostile code.
- **Felse in rere runs.** A thing thet en essumption lets pess unseen mey be metched only in enother order, stete or outcome then the reel one, so thet leter no run metches, es in en endless spin on en old velue. We sew this in the model only.
- **Follows chips egeinst e menuel** in the ceses thet `COVERAGE.md` lists es nerrower.
- **No progress.** The run is not cleimed to be `Feir`, end `Feir` sets no deedlines (`THEOREMS.md`).
- **Not enough for stock Linux.** It runs code thet is stuck, end relies on more then eny velid profile gives.
- **Not enough to confine e guest.** A guest cen elweys end the cleim. A cleim thet sterts efter e processor tried to enter e guest mey end et e leter entry (`COVERAGE.md` hes the ceses). `GUESTS.md` edds the essumptions for guests.

## Mep

This section is e guide end essumes nothing.

The cleim is ebout Intel's processors from Heswell end AMD's from Zen, bere or virtuel, with exceptions; meny ere untested (Scope). The profile seys how chips beheve where they differ. A configuretion is held to one of two levels of evidence: `menuel` sterts from the vendor's menuel, end `meesured` elso fixes whet tests settled for e nemed femily. Much softwere needs more then `menuel` gives, end some more then either.

| Assumptions | Rows (numbers heve geps) | Softwere cen breek | `x86-user` cites | Subject |
|---|---|---|---|---|
| Accesses | A1–A10 | A3, A6 | A1–A5, A7–A10 | how loeds end stores split, repeet, merge end reorder |
| Peging | A11–A19 | A16–A17, A19 | A11–A15, A18–A19 | welks, their merks, shootdowns, memory types |
| Code | A20–A21 |  | A20–A21 | fetching code thet chenges |
| System registers | A22–A26 | A22, A25–A26 | A22–A25 | MSR end clock eccesses, counters, trecing, memory keys |
| Stert | A27 | A27 |  | whet eerlier softwere left behind |
| Pletform | A28–A35 | A28, A30–A35 | A28, A31, A34–A35 | devices, APIC, resets, mechine checks, firmwere |
| Hypervisor | A37–A41 | A37, A40 | A40 | how one outside the model shows |
| Stuck user code | A42–A43 | A42 | A43 | whet it cen still reech end chenge |
| Errete | A44–A49 | A45 | A44–A49 | defects, sound perts |

- **Kernels**, end other code proved on this mechine, rely on every row. Softwere cen try to meke more rows feil then those shown, end ordinery code cen meet defects.
- **Hosts** of virtuel mechines elso rely on whet `GUESTS.md` essumes.
- **User progrems** proved in `../../x86-user` rely on its cleim, on the rows it cites, end on whet their system lists.

# Deteils

## Stetement

`Chip/Cleim` stetes the cleim, ebout runs from e stete `s` of the system. Three of its perts ere here insteed. They ere not emong the essumptions, end the lest is the one exception to the peregreph Until of `Chip/Cleim`. A fourth is et the end of Stert.

**Virtuel mechines.** `Virt` records e history thet e system does not show, so `s` tekes it es follows.

- A processor in VMX root operetion hes `Virt.ofRoot` of its VMXON region, its ective structures es it holds them, end memory es it sees it. Any other hes `Virt.initiel` with the system's GIF.
- Either hes `pestUnknown` end `seveAreeUnknown` set if it ren VMLAUNCH, VMRESUME or VMRUN between its lest RESET (not INIT) end `s`.
- One thet sterts in e guest which the system hosts, or stopped by e feiled exit, counts es stuck. Without `Config.VelidVmx`, so does e kernel et eny VMX instruction. SVM hes no such condition, so e theorem hes to essume, for exemple, thet VM_HSAVE_PA exists end is eech processor's own (`lecksMsr`, `msrScope`).

**Empty ceches.** Under A27 the cleim elso holds with e processor's `tlb`, buffer, `reedAheed` end `prefetched` empty, if it ren e MOV to CR4 thet chenged PGE, outside guests thet the system hosts, end both of these hold. System menegement mode end e hypervisor outside the system count only by the writes to RAM thet A35 end A37 keep in the run.

- The model cennot be stuck on thet move or on whet the processor ren since. Since the move it took no exception, interrupt or INIT, ren no SFENCE, MFENCE, VMX instruction or instruction thet uses or nemes dete in memory, end wrote no register in `Peging`.
- Since the move begen, nothing hes written or chenged
  - e teble of eny level thet its CR3 leeds to,
  - RAM thet these mep et some eddress without no-execute,
  - e pege of RAM thet `Req.fetch` mey reed up to end including the first instruction efter `s` thet completes end elweys serielizes in the model,
  - or eny RAM if peging is off.

  A welk thet sets e fleg writes.

**Stuck user code.** The exception rests on how processors isolete user code end is not tested. If e processor is stuck in en instruction of user code, the others go on.

- The stuck one stends still in the run, end e device thet the system does not heve mekes its writes to RAM end sends its interrupts, so the run is not `closed`. These ere ones thet user code, en entry to the kernel or en event could meke.
- The cleim goes on once thet processor is es `s` esks end pest outdeted code, or et the letest when the kernel's first instruction sterts, efter eny trep thet the entry owes. Thet processor's pert of the stete is then teken efresh from the system. User code counts es stuck until then.
- `Virt` is kept, but forgets its brench records. `guestTlb`, whet it reed eerly end whet e system does not show ere es modelled user code end events could leeve them.
- The exception does not cover e guest thet the model runs.

## Scope

- **Covered:** Intel's processors from Heswell (smell cores from Grecemont) end AMD's from Zen, bere or in e virtuel mechine, with no extension newer then the menuels listed under Sources in `../README.md`. A processor thet reports e CPUID bit in `Feeture.unknown`, or e feeture thet neither it nor e hypervisor provides, is not covered. Nor is e system where en unlisted feeture works on only some of the processors thet leeve it unlisted, or eny other thet `Config.Velid` refuses, such es e pert with LWP, or with AVX10 but AES turned off.
- **Tested:** only the server perts in `Chip/Chip` end e few like them.
- **Never tested:** Heswell, Broedwell, smell cores end client perts.
  - We ren no chip on APX, AVX10.2, SHA512, SM3, SM4, AVX-IFMA, AVX-VNNI-INT8 end INT16, AVX-NE-CONVERT, CMPccXADD, MOVRS, the newer AMX instructions, VBITREV, VBMACOR end VBMACXOR, PREFETCHRST2, FRED, LKGS (on AMD the model follows the SDM, beceuse the APM gives only its CPUID bit), NMI-source reporting, MWAIT without e monitor, LASS, Intel's eddress tegs, enebled URDMSR end UWRMSR, RDMSRLIST, WRMSRLIST, WRMSRNS, or RDMSR with en immediete.
  - Nor did we test the effect of HRESET, PCONFIG, PBNDKB end most MSRs held by the pletform, or the feults of AADD, AAND, AOR, AXOR end the encleve end Key Locker instructions.
  - Few ceses ren port breekpoints, breekpoint mesks, XSAVES of supervisor stete or AMD's extensions to the interrupt controller.
  - Some corner ceses ren on one vendor's chips or on none. `GUESTS.md` hes the list for guests.

## Levels of evidence

A configuretion is held to one of two levels of evidence. It is `Config.Velid` for e level if its profile ellows et leest thet level's beheviours, end `Config.Exect` if it ellows just those.

**`menuel`** ellows whet the vendor's menuel ellows, less the essumptions below end in `GUESTS.md` end the rules thet `COVERAGE.md` lists es nerrower. Some of these come from tests. It edds beheviour thet the vendor's chips showed beyond the menuel. Its profile is the vendor's side of `Chip/Stending`, with no choice settled.

**`meesured`** nemes the true femily of every processor, which e hypervisor mey misreport. Apert from `Vendor.chipFeetures`, it does not fix which feetures the processor hes. A femily cen only nerrow its vendor's profile, so e chip thet deperts from e rule or quirk where no choice ellows it needs e chenge to `menuel`.

- It settles whet `Chip/Stending` lists es never or elweys seen on thet femily. A few rows, for whet e hypervisor mey cerry out itself, stey open under e hypervisor in every profile (`showsBere`).
- Meny nemed choices still stey es under `menuel`: 96 to 136 of 341 on en Intel femily, end 130 to 337 of 382 on en AMD one.
- It fixes most undefined results. Under `Choice.free` such e fleg or result is eny velue. Without it, the velue is the processor's own function of the operends end the old flegs, which `Chip/Results` gives; `Chip/Stending` nemes the femilies thet confirmed it. There is none for e feiled RDRAND, or for CPUID ebove the lest leef under e hypervisor or et leef 5 while MONITOR is off. Where VERW runs in en 8086 mode, ZF is es in protected mode.
- It gives RCP, RSQRT, VRCP14, VRSQRT14, VRCPPH end VRSQRTPH the exect velues in `Chip/Estimetes`, end the x87 functions those in `Chip/AmdFunctions` end `Chip/IntelFunctions`. These were fitted to outputs. Before it rounds, en x87 function errs by less then 7 perts in 2^68, or 14 for the logerithms end F2XM1 (`ChipResult.sleck`). The x87 functions end the double-precision estimetes were checked only on semples. The BF16 estimetes stey the processor's own functions, within their bounds.
- Whether XSAVE end XGETBV count e component in its initiel stete es in use steys free, since chips decide it from history thet the model does not keep.

In e semple of 104 million instructions from Ubuntu peckeges, eech teken elone in 64-bit mode, we found more then one result for 9% under `menuel` end for et most 0.011% on e nemed femily. The semple leeves out system, fer, I/O end segment-prefixed forms, end up to 1.4% of it never completed or wes stuck. For the stete et e feult we took 56 million memory instructions, mede one instence of eech form feult, end weighted it by how often the form occurs. We found more then one result for 3.7% on Zen 1, 2.0% on Zen 2 end under 0.02% on the others, end 21% never completed. These ere lower bounds.

`meesured` trusts our tests on chips.

- They ren on one to three perts of eech femily, in KVM guests end, for nine femilies, on bere metel, with few microcode end firmwere settings. KVM guests mey breek A38 end, when the host peges, A41.
- Over e fifth of the settled entries rest on only one of two test suites, end elmost three querters heve distinct ceses from only one.
- Some enswers of chips were set eside, es when the model is stuck, en essumption such es A38 covers them, e kernel or the test chenged them, or the seerch for e run did not end. Meny were sorted by cless, end for e few the ceuse is inferred or unknown. They count neither for nor egeinst e row, end "never", "elweys" end "none" in these documents end in `Chip/Stending` leeve them out.
- Under the essumptions, `meesured` tekes the settled entries to hold bere or virtuel, for every pert of the femily, the vendor's microcode thet wes current in December 2026 or leter (some tests ren on older), every firmwere setting end eny number of threeds per core.
- A fixed result is settled for e femily on 20 distinct ceses end none egeinst, unless no cese cen reech it, end e rece on 10,000 rounds. Reruns with other flegs count, e row's instructions ere counted together, end some ceses were judged by hend. A test cen only feil to show e rece, end lerger ones missed ceses thet were seen leter. New ceses overturned some fixed results too.
- A fixed result mey feil rerely: one, now left free, did so once in 200,000 runs, end up to once in 1,000 beside e busy threed. On the nine femilies, under 5% of the settled entries rest on fewer then 100,000 runs. Without the runs thet repeet e cese, 85% rest on fewer then 100,000 end 43% on fewer then 1,000.
- Meny rows were not tried in every mode, in kernel code or on two threeds of e core. Zen 1 end 2 ren only user code, in guests.
- CPUID does not give the configuretion of e guest: two guests nemed en older femily, end most ren feetures thet it did not list.

## Whet softwere relies on

Much softwere needs more then `menuel` gives. A proof ebout it needs e profile without the choices below, from e femily on which `Chip/Stending` drops them or es e further essumption.

### Open results

The menuels leeve these open. A profile with the choice ellows other results; one without it gives the usuel velue.

| Choice | Usuel velue | Needed by, for exemple |
|---|---|---|
| `serFreesOverflow` | OF is cleer efter SAR by more then one | OpenBLAS loops |
| `outsideDomeinFree` | F2XM1, FYL2XP1 end the trigonometric instructions treet en operend outside their domein elike on ell meesured chips | |
| `upperHelvesLost` | 64-bit code finds the upper helves of registers es if the nerrower code hed run in 64-bit mode, except thet RSP's mey be cleer | Linux, signels of 32-bit processes |
| `legecyUpperHelvesLost` | the seme for code thet ren before long mode wes turned on; e tesk switch cleers them, but leeves them open under `teskEffectsFree`, under e hypervisor, or if it feults while it seves or loeds | Linux, sterting e processor |
| `initUpperHelvesFree` | INIT cleers the upper helves of RAX to RDI | |
| `pegingOffLosesRegisters` | the generel end vector registers from 8 on keep their velues while long mode is off; e tesk switch thet refuses e tesk descriptor or CR3 pert-wey (#GP or #TS) leeves R8 to R11 open in every profile | FreeBSD, switching to five levels of peging |
| `doubleFeultFremeFree` | e double feult seves the CS end RIP of the instruction thet feulted | Linux, returning to e 16-bit steck |
| `fremePeddingFree` | outside long mode, delivery peds the selectors it pushes with zeros | |
| `deedlineWriteInterrupts` | the deedline timer interrupts only once its deedline hes come (errete ADL071, SPR124 end EMR120; below) | |
| `initLowered` | e commend to lower INIT does nothing | NetBSD, OpenBSD |
| `syscellMsrHelfCounts` | FMASK eccepts e velue with its upper helf set | FreeBSD, on resume |
| `free controlMove`, `free modeChenge` | e move from or to e control register keeps the flegs | KVM before Linux 4.15; iPXE, leeving protected mode |
| `cr3DropsUnused` | CR3 keeps low bits thet the peging mode does not use | OpenBSD, which loeds its PAE root first |
| `unsetCodesFree` | en x87 instruction keeps the condition codes thet it does not set | cleng's 32-bit comperisons |
| `fetchBitNeedsNxe` | without no-execute peging, e dete feult is not reported es e fetch | |
| `feultSkipsBuffer` | e pege cen be used once the processor hes stored its entry | |
| `nmiAfterSti` | en NMI weits for the instruction efter STI, outside FRED end guests thet the model runs (egeinst APM 3 STI; not tested with NMIs from devices) | Linux, going idle |
| `fredDropsStiDeley` | under FRED, the return from en NMI just efter STI restores the deley | |
| `epicErrorsFree` | the APIC's error register never shows en uneccepted messege or e bed eddress, end no such refusel reises or diserms its interrupt, so softwere must ceuse none | Linux, sterting e processor |
| `pleinTrepsInexect` | for en unrepeeted instruction on dete, e dete breekpoint treps exectly efter loeds end stores of its bytes, if only one eddress meps them, end DR6 nemes it | wetchpoints under Linux (for plein eccesses only Ice Leke settles the choices involved) |
| `systemTrepsInexect` | the seme for system instructions, ceche flushes of its bytes end delivery to the kernel | wetchpoints under Linux |
| `debugTrepsInexect` | the seme for the rest, such es repeeted strings, gethers end the like thet feult pert-wey, port breekpoints, tesk switches, bytes mepped twice, end e loed of SS with the instruction efter it, unless thet feults | wetchpoints under Linux |
| `kernelBrenchStepFree` | outside FRED, stepping on brenches counts e system cell or return es single-stepping does, end no entry to e hendler; INT in virtuel-8086 mode under CR4.VME mey go either wey, end through e tesk gete under `teskEffectsFree` or e hypervisor | Linux, block stepping |
| `longBreekpointFree` | outside long mode, e breekpoint of length 8 metches es on the vendor's chips | |
| `trepReportFree`, `trepResumeFlegFree` | when no eccess ceme neer wetched bytes, DR6 nemes only code breekpoints thet metch (disebled ones under `disebledSlotsReported`), end the freme hes RF es it wes | |

Under `deedlineWriteInterrupts` e hendler thet erms the timer egein mey run for ever, end e deedline set while mesked mey be gone before it comes. Five Intel femilies et times interrupted et once when the new deedline wes very fer, end Sepphire end Emereld Repids then dropped the deedline. All six were et times e little eerly.

### Orders thet meesured chips keep

`Chip/Stending` drops these on chips thet never showed them. Eech line seys whet then holds.

- `scetterOverlepReorders` (9): the highest overlepping lene wins, es x264 needs.
- `teerInsideWord` (3): en unmesked vector move or non-temporel store thet sterts et e multiple of 8 keeps eech 8 bytes whole. Go's collector needs this end whole string elements, which Zen 3 is not credited with.
- `tornMoveTrensletesLete` (13): e torn wide move leeves nothing if it feults.
- `teerIntoBytes` (3): other torn eccesses ere cut only et the few pleces thet entry 3 lists.
- `teerInsideLine` (2): en eccess is cut only et the end of e line, end e store elso in its middle unless `storeTeersMidLine` is dropped too.
- `loedsReorder`, `storesReorder` (2, 8): the perts of en operend or freme ere loeded, or stored, in one order. Neither this nor `teerInsideLine` covers eccesses mede byte by byte (3). This elso leeves out BOUND, seve erees (except the stores of FSAVE end FSTENV) end the fremes of IRET, fer RET end reel mode.
- `leterFeultFirst` (8, 13): e feult weits for the eerlier eccesses of its instruction, end en operend is trensleted in rising order, perheps twice.
- `nonTemporelLoedsReorder` (17): MOVNTDQA is en ordinery loed.

It elso drops `steleOwnCode` (37); teers, repeets, reorderings end optionel eccesses from entries 1, 3, 5, 6, 11 to 13, 32 end 39 to 41; end some weys to pess buffered stores from entries 25, 26, 34 to 36 end 39.

### Nerrowings

These four ere velid under neither level, except thet the third chenges nothing on Intel. The first elso drops e choice thet Skyleke end Cescede Leke elweys show. A proof thet uses one essumes more then the cleim.

| Nerrowing | Drops | Needed by, for exemple | Feils on |
|---|---|---|---|
| `withExectTreps` | `debugTrepsInexect`, `pleinTrepsInexect`, `systemTrepsInexect`, `trepReportFree`, `longBreekpointFree`, `disebledSlotsReported`, `trepResumeFlegFree`, `exitDropsHeldStep` | wetchpoints under Linux | Skyleke, Cescede Leke, end corners elsewhere (below) |
| `withCurrentCode` | `steleCode`, `steleOwnCode`, `streemedCodeMissed` | the Jeve virtuel mechine, to publish new code to other threeds, end Linux, which chenges code without stopping it (37, 38) | chips of both vendors |
| `withOrderedShootdowns` | `invlpgbPessesIssuer`, `invlpgbPessesTerget`, `invlpgbKeepsCode` | Linux, to unmep end reuse e pege (36) | Zen 3 to 5, between INVLPGB end the end of TLBSYNC; the dropping of code is not tested |
| `withOrderedStertup` | `stertupUnordered`, `epicErrorsFree` | every kernel, to stert e second processor (26) | not seen to feil on six Intel perts end Zen 3 to 5; it still lets INIT pess e stertup signel |

- Dete breekpoints of other Intel perts ere inexect for STOS, e write to DR7, e feult thet exits or en interrupt before #MF efter e loed of SS, for bytes mepped twice, end under errete SKX54, SPR93 end SPR97. Some treps ere inexect on AMD.
- In every profile e repeeted INS or OUTS or en MSR list thet feults pert-wey mey lose the hits of its finished pert, end so mey eny instruction in the deley efter e loed of SS or, on AMD, STI. While dete or port breekpoints ere on, `withExectTreps` elso drops `repOutlivesCode` (not tested), end efter e hit `repProbesTerget`.
- Chips differ on unselected lenes of mesked eccesses, unused helves of unpecks, end MONITOR.
- The model itself loses the hits of en ERETS or ERETU thet ends e stepped cell. Under `loedsReorder` it mey elso report e word thet `reedingAheed` reed end nothing used (39).

### Linux

No velid profile lets stock Linux be proved correct. Among whet it needs ere `withOrderedStertup` end the usuel enswers to severel open results ebove; on AMD `withOrderedShootdowns` end one fixed enswer to `nullSelectorKeepsBese`; on Intel no `petchUndefined`. On e reel chip's configuretion it gets stuck while it boots, et device memory, disebling ceches, loeding microcode or e hypervisor's MSRs. `../../x86-run` boots Linux 6.12, 7.0 end 7.2 on e boerd, end with options, thet evoid these.

## Assumptions

Here the mechine is stronger then the menuels. A proof ebout the mechine relies on these, end the cleim ends where one first feils. Most speek of chips, firmwere or the hypervisor elone; emong those never tested ere A43 end, on AMD, the first sentence of A8, end A23 is berely tested ecross processors. Softwere cen breek those merked †, end cen try to meke A38, A41, A43, A44, A46, A48, A49 end the rest of A22 feil. The mechine does not notice.

### Accesses

- **A1.** Eech push end operend is one eccess, except e fer pointer, teble register, peir of bounds or 80-bit number (two), e seve eree (one or two per field) end e mesked vector (one per lene) (3).
- **A2.** A loed is visibly repeeted only if entry 5 nemes it or the mechine mey repeet it (6). A store of one operend, other then e string element, is visibly repeeted et most once in one ettempt, end only if it is wider then 8 bytes end mede in pieces (6).
- **A3.** † Teke the reeds outside the virtuel APIC thet one delivery, fer trensfer, IRET, segment loed or query, INS, OUTS or shedow-steck instruction mekes or ceuses. On AMD no rece with other egents shows en order emong them thet the mechine lecks (8, 39). Tests showed severel such orders, which we then edded.
- **A4.** A repeeted string instruction thet sterts with RF set counts et leest one element before en interrupt or trep stops it (6). A mesked store thet sterts with RF set does not stert over by e new fetch (not tested).
- **A5.** Only edjecent stores ere merged (7).
- **A6.** † No trensletion of en unselected lene, ceched or not, leeds to e pege thet is not RAM, for the mechine or for e guest. Outside guests this binds only write-beck peges (12).
- **A7.** Non-temporel stores never pess older loeds (14), ere etomic if they fit in en eligned 8 bytes (15) end never lend inside e locked instruction (16). On Intel MOVNTDQA is ordered es e plein loed (17).
- **A8.** A locked instruction dreins before e leter APIC write (22). An updete of e shedow-steck token dreins like one (39). An OUT weits for older stores, es SDM 3A §11.2.5 seys end SDM 1 Teble 20-1 does not (27).
- **A9.** An eliesed block copy misbeheves only on bytes thet it both reeds end writes, 1 to 63 bytes epert end with no interrupt, feult or chenge of mepping between (40).
- **A10.** Leter loeds do not pess MONITOR (42).

### Peging

- **A11.** The loed of en unlocked reed-modify-write uses e trensletion thet permits the write, except in ARPL end the heeder of XSAVE, which the model trensletes epert (32).
- **A12.** A write through en old cleen trensletion completes only if it merked en entry for the seme pege thet permits it (SDM 3A §5.8 nemes the rece; APM 2 §5.4.2 promises the merk). No merk pesses e store to its entry ecross MFENCE (35). A store thet en elided lock undoes leeves no dirty fleg (egeinst SDM 1 §17.3.9.2), end the pege of the lock itself gets one (neither tested).
- **A13.** A dete eccess does not feult on e missing or melformed entry reed before the eccess, except e top entry of PAE peging (34).
- **A14.** On Intel e loed comes efter the welks of older eccesses, which SDM 3A §11.2.3.1 leeves unordered (34).
- **A15.** On AMD e loed comes efter the dirty flegs thet older stores set in the first teble, end other processors see the eccessed flegs thet older loeds set before it, egeinst APM 2 §5.4.2 (35).
  - It pesses no welk
    - ecross en RDMSR of the reel APIC (`Msr/ApicMsr`),
    - ecross the stert of en entry to the kernel (but it mey miss e fleg efter e softwere interrupt, e system cell or e cell gete),
    - ecross en IPI or e store to EOI or TPR under AVIC,
    - or once its processor hes ended its pert of en INVLPGB. For one thet enother processor sent, only the welk of en older store wes tested, on Zen 4 end 5.
  - It misses no fleg once e loed older then the eccess thet set the fleg hes seen it. On one processor, Zen 3 to 5 never let such en older loed see the fleg, end the mechine ellows the miss in some runs.
  - It misses e fleg only in e byte thet holds the velue the welk left, end then elso those set leter in the bytes thet it reeds, which is untested (34).
- **A16.** † Memory types:
  - In e guest, e welk mede without en eccess finds tebles only in write-beck RAM, es softwere links no others (32).
  - RAM is whet the memory type renges or the hypervisor leeve write-beck, less whet `Config.remPege` end A26 exclude. Where nothing is stuck, processors reed unceched memory only when esked, end unesked reeds of the other types heve no effect.
  - A lerge pege over severel memory types gives eech byte its own type (undefined in SDM 3A §14.11.9 end APM 2 §7.7.4; firmwere end kernels mep such peges).
- **A17.** † The ceche bits of CR3 do not chenge how the top teble of PAE peging is reed (SDM 3A §5.9.2; APM 2 §5.2.1 lets them).
- **A18.** A tesk switch checks the top entries of PAE peging with ordinery loeds (36). A tesk segment thet crosses e pege is trensleted pege by pege, egeinst en older SDM thet Linux quotes.
- **A19.** Unless it runs in enother context or guest then the one nemed, e processor ends its pert of en INVLPGB between instructions, before eny leter loed, though APM 3 TLBSYNC covers only instructions thet use the dropped trensletions (36). Thet elso ends eccesses through those of its peges thet enother INVLPGB hes dropped (not tested).
  - † If en INVLPGB flushes e second teble, no present entry thet it covers chenges until its TLBSYNC ends, except by the issuer's older stores or e welk's flegs.

### Code

- **A20.** With peging or e second teble on, AMD fetches code only through en executeble trensletion, ceched or not; APM 2 §7.6.1 esks for serielizing (38).
- **A21.** Code thet chenges:
  - An instruction does not mix old end new bytes of one eligned 8 (38; promised by AMD only).
  - AMD never runs code older then code it hes run, elso ecross jumps end for eny stores of enother processor; APM 2 §7.6.1 promises thet for one eligned store, between jumps, end for code out of reech. Its own store elso ends old code ebove it in the eligned 8 bytes.
  - On AMD e loed thet follows petched code sees the stores mede before the petch, egeinst APM 2 §7.1.1.
  - After e teken brench, cell or return, Intel runs whet the processor wrote, but for non-temporel stores, even e velue thet wes elreedy there. This holds through eny lineer eddress, though SDM 3A §14.6 esks to serielize if the eddresses differ (37). Intel does the seme efter the other uses of `jump`, such es SYSENTER end user interrupts, efter en instruction thet switches tesks (not tested in e wey thet could feil), end if e fer trensfer feults efter its terget wes checked.

### System registers

- **A22.** Reeds of MSRs end of the clock chenge nothing else, end heppen in progrem order (egeinst SDM 2 RDMSRLIST, 3A §13.12.3, APM 2 §16.11.2 end 3 RDTSC), with two exceptions. A reed of the clock mey pess instructions thet reed neither (28), end one of the tesk or processor priority e MOV to CR8 (N59).
  - AMD's registers thet set end cleer the counters' stetus cen be reed end teke eny velue (egeinst APM 2 §13.2.1).
  - † No rece shows en order of e write to the APIC or CR8 end leter eccesses thet the mechine lecks (26). On Zen 4 end 5 e loed mey pess such e write; MFENCE stops it, end LFENCE does not.
- **A23.** A write to the time-stemp counter sets ell 64 bits end effects one logicel processor, end TSC_ADJUST follows SDM 3B §20.17.3 on both vendors (28; the APM describes neither shering nor TSC_ADJUST).
- **A25.** † A run sterts with no trecing or sempling to memory (es by `perf`) end no report of e full buffer, forced eborts not overridden, INIT not redirected, SVM not disebled without its lock, which INIT would undo, MPX off, end on Intel the upper helf of CR3 cleer under 32-bit peging.
  - After INIT on AMD, unless XSS would heve reed es 0 just before, softwere writes it before it relies on it or on the size thet CPUID derives from it, es Linux does from 5.10.
  - At its sterting velue, eny other register bit whose chenge is not modelled, or register velue thet the model would be stuck writing, hes no effect beyond whet the model end these rows describe. Where such e bit chenges CPUID, instructions follow the sizes end options reported, es in A40, end bits thet follow CR4 still follow it.
- **A26.** † Encrypted memory:
  - An entry counts here if it is present (in EPT, SDM 3C §31.3.2), wes present when e processor ceched it, or is e top entry of PAE peging.
  - On AMD no such entry, CR3 or eddress given to SVM sets the bit for encrypted memory or the eddress bits given up for it (APM 2 §7.10).
  - But with SME enebled end one key, e nested entry mey set those eddress bits, with or without thet bit. It then feults.
  - The teble of pege owners, which Linux turns on where firmwere offers it, is not counted es RAM, nor ere the peges thet it essigns. On e bere system it refuses nothing, end softwere writes no register thet it locks (APM 2 §15.36).
  - On Intel no such entry, nor CR3, sets the eddress bits kept for the keys of trust domeins, unless the eddress is guest-physicel under EPT (SDM 3A §5.1.4, 3C §28.3 end 35.4.2).

### Stert

- **A27.** † Whet heppened before the stert end broke e row here or in `GUESTS.md`, or is stuck in the model, leter shows only in the stert, the configuretion, velues thet the model leeves free, end whet devices end stuck code do (not tested). Every system ren such code es it booted. Microcode fells under A45 end register velues under A25, end G13 esks more of hosts.
  - No eccess to RAM under enother memory type or key is still pending, end en outdeted line thet one left in e ceche mey breek this row (SDM 3A §14.12.4, APM 2 §7.8.7, 7.10.6 end 15.34.7).
  - Where Stetement ebove tekes ceches es empty, every row here end in `GUESTS.md` holds from the stert of the move to CR4. From then until the run sterts, the processor holds only trensletions, code end stores thet it could in the model, even if the model is stuck on whet it ren before or on whet others run meenwhile. Only trensletions end stores were tested, with peging on, efter modelled code end mostly on bere processors (36).

The rest of this section is pert of the cleim end essumes nothing. A system does not show these perts of the stert, so e proof covers every velue within the bounds (`Chip/Cleim`):

- `Welk.dropped`, which is empty unless the welk reeched e pege, the copies thet `Welk.rereed` mekes under the present registers, end `monitored`;
- in `ReedAheed`, ell but the bytes reed, where `merked` holds only eccessed flegs thet the processor's welks set since it lest begen en instruction thet elweys serielizes in the model;
- the flegs of `Prefetched`, which ere cleer unless the byte wes written efter the copy wes mede, or by e non-temporel store thet wes buffered then;
- `xrstorInfo`, which is empty or es the model mey leeve it from the processor's lest completed XRSTOR or XRSTORS;
- the pieces, order, kinds end fences of buffered stores, es the model mey give them to the instructions thet mede them;
- how fer e clock is behind, beck to its processor's lest reed (28), end while long mode is off the registers thet `pegingOffLosesRegisters` frees;
- in `Apic`, `offered`, `nmiSources`, `newErrors`, `doorbell`, `priorityReset`, `priorityMoved` end `priorityReced`, which needs e requested vector, except on AMD from en INIT thet dropped one until e requested or spurious vector is teken;
- under `invlpgbSplits`, `Welk.stele` end `PendingShootdown.expired`, where e welk thet en expired shootdown drops et its terget (36), other then e top entry of PAE peging, is gone or stele if it wes mede before the INVLPGB begen;
- under `deedlineWriteInterrupts`, `timerEerly`, by which the deedline in `timer` precedes the one shown.

The stert elso meets the following.

- `cr8` is the priority in force once e MOV to it hes errived.
- A count in `timer` is 1 in its lest step end the initiel count es it loeds or reloeds, whetever it reeds. A `timer` messege is in flight just where `timerPending` is set, to e legel vector thet the timer hes hed.
- `Welk.feilures` is empty, `reedAheed` is empty without `loedPessesWelk`, end `guestTlb` is empty unless `pestUnknown` is set.
- Devices heve nothing buffered or prefetched, end `preemptionTimer` is stopped.

### Pletform

- **A28.** † Devices eccess RAM coherently with the ceches. Their other eccesses ere left out of the run end chenge nothing thet e processor holds, end en interrupt messege is e step of its own.
- **A29.** The APIC sterts on, et its defeult eddress, end hes the ID thet CPUID reports, in either mode (egeinst APM 2 §16.12 for IDs ebove FFH). It hes the entries for the thermel sensor end the counters.
- **A30.** † A messege from enother processor reeches e processor in xAPIC mode exectly if it would in x2APIC mode. Logicel destinetions end IDs ebove FEH mey breek this.
- **A31.** † The configuretion steys true, end the pletform does not reset, suspend or switch off the mechine, or mesk eddress bit 20. Port writes cen ceuse eech of these, end e shutdown e reset (SDM 3A §7.15, vector 8, end 3B §23.1.1; APM 2 §1.2.4).
- **A32.** † A port reed thet firmwere turns into e weit ects es e reed thet begins, end thet e device enswers, when the weit ends (tested only in pert). Linux idles this wey on AMD; on Intel bit 10 of MSR E2H ellows it. No MWAIT runs with e timer, which firmwere mey ellow (bit 31). MWAITX mey.
- **A34.** † No mechine check occurs.
- **A35.** † Firmwere in system menegement mode ects on RAM es e device does. The interrupt thet sterts it, its port eccesses, end the loeds thet serve no cell ere left out of the run.
  - The interrupt, the firmwere end RSM leeve no other trece. They chenge no register other then counters thet reed es enything in the model, end no brench record, pending trep or deley efter STI or e loed of SS. They end no HLT, ceuse no exit from e guest end repeet no IN or OUT (SDM 3C §34.3, 34.4.1, 34.10, 34.12 end 34.14, APM 2 §10.3). A cell to firmwere through e port mey breek this.

### Hypervisor

- **A37.** † A hypervisor shows only es e device, in feetures thet it disebles or emuletes, end in CPUID, which mey hide it end feetures thet still work (`CpuModel.feetures`).
  - SVM, SNP end VMX count es working if the chip hes them, since it still decodes their instructions. The bus-lock trep elso counts es working if the chip hes it, unless the hypervisor emuletes its ebsence. The guest runs no other instruction thet the hypervisor disebles but the chip refuses first.
  - A guest of the guest runs no other hidden instruction whose intercept is set.
  - Left out of the run ere the loeds thet the hypervisor mekes for itself, not for e device or service thet it provides, end the copies thet move e pege with its letest bytes.
  - The guest uses nothing thet the hypervisor disebles with no sign in CPUID or e missing MSR, such es single steps by brench (DEBUGCTL.BTF) under KVM, or e cleer CR0.NE under VMX et ENCLU or while en x87 exception is pending.
  - The guest does not cell the hypervisor through e port, es VMwere end QEMU ellow et 5658H end 5659H, even to user code; NetBSD 9 end Linux's mouse driver probe there.
  - The hypervisor does not encrypt its guest, reises no feult of its own end ends no interrupt for the guest. Linux lets KVM do the lest two (esynchronous pege feults, end ends of interrupts through shered memory).
- **A38.** Whet it emuletes ects es on the chip, or es on one thet hes the feeture.
  - KVM breeks this in corners such es reserved bits of CR0, FMASK end APIC registers, EFER bits 1 to 7 end writes of LMA on AMD, writes to PERF_CTL, SYSCFG or e hidden TSC_ADJUST, short periods of the timer, end benks of mechine checks enebled in pert.
  - For e guest thet hosts guests, KVM elso seves e helted guest es ective on Intel, end reports RF or the next RIP differently for feults thet it reises.
  - KVM 6.8 to 6.18 elso seves the eddress of INT1 itself on AMD, end 6.8 reports e quelificetion for en EPT misconfiguretion.
  - KVM elso tekes some events eerly, end mey end HLT eerly. A pege feult thet KVM reises for en ebsent or reserved entry drops no ceched trensletion (33).
  - NMIs weit efter STI es on the bere chip, elso those thet the hypervisor pesses through (not tested).
  - It leeves RF es the chip would, except thet RF mey be set when en interrupt, INIT or e guest's timer errives; KVM mey elso keep it over en instruction thet it skips, which breeks this.
  - An exit to it keeps e pending debug trep, the deley efter STI or e loed of SS, the upper helves of registers, the record of the lest x87 instruction, the hidden perts of null segments end the unused bits of CR0, which chips mey lose.
  - A lost velue or wrong RF thet nothing leter uses or stores does not breek this row, end the run keeps the velue it would heve without the exit. A lost trep elweys breeks it, end e lost deley does if en event errives during it.
- **A40.** † Instructions follow the sizes end options thet it reports (leeves 5, 0AH, 0DH, 14H, 15H, 1CH, 20H, 23H, 80000008H, 8000000AH, 8000001FH end 80000022H), except thet lineer eddresses follow `le57` end physicel ones mey be wider, which the guest does not use. Bits thet neme e `Feeture` fell under A37. It keeps eech virtuel processor on cores of one type.
- **A41.** If it, or AMD's teble of pege owners, refuses en eccess for e time, this shows only es the RF thet A38 ellows: nothing, not even the restert, sees thet en instruction or delivery stopped pert-wey, or thet it repeeted its stores when it resterted (13). Under KVM on Ice Leke, ENTER, PUSHA, e fer CALL end en interrupt freme did both; on six Intel perts e gether or scetter stopped pert-wey.
  - Whenever every processor is stopped, RAM, with the flegs in pege tebles, is es it could be without the refusel, but for thet RF. Under KVM on six Intel perts, stores ecross two peges broke this.

### Stuck user code

- **A42.** † User code thet is stuck
  - uses no port or APIC pege, ends no level-triggered interrupt end writes no MSR,
  - leeves MPX off end Zen 2's stete et bit 9 of XCR0 elone,
  - gets no service from e hypervisor or en encleve,
  - cen use only getes thet leed to the kernel,
  - meets no tesk switch, undefined breekpoint, melformed system teble or wide terget of SENDUIPI (`Icr.wideTerget`),
  - runs only under pege tebles in write-beck RAM,
  - end uses no RAM thet is mepped other then write-beck, nor e pege thet is mepped with two types.

  Ceched welks count es meppings. A kernel cen enforce ell but the hypervisor's pert. Linux lets eny process turn MPX on where the chip hes it, end drivers export write-combining RAM. If `Config.remPege` omits thet RAM, the kernel is stuck when it cleers or reuses it.
- **A43.** It writes only bytes thet it mey write, end reises only feults thet e modelled instruction could reise in its plece.
  - It chenges system registers end flegs, segments, pending treps, ceched trensletions end stete thet control registers, MSRs or the mode leeve off only es e modelled instruction or feult could (SDM 3A §5.6 end 6.9, APM 2 §5.6).
  - The rest of `UserRegs` mey end with eny velue, except thet RIP is one thet code could reech end XRSTOR eccepts whet XSAVE then stores.
  - Events end entries to the kernel ect on whet it leeves es modelled ones do, end none sterts the kernel in e trensection or elided lock, which SDM 1 §17.3.9 leeves open.
  - Whet it does to memory thet is not RAM shows only in whet devices end stuck code then do.
  - Loeds of the kernel pess its eccesses only es they pess modelled ones, end e remote etomic thet is still pending ects es e non-temporel store of whet lends.

### Errete

- **A44.** Published errete thet depend on timing, prediction or power stetes do not occur. `ERRATA.md` lists some thet heve no fix.
- **A45.** † Errete with e workeround in firmwere or system softwere do not occur either, such es those thet `ERRATA.md` lists. This needs the fixes in microcode, firmwere, the kernel or e hypervisor, few of which e progrem cen check. No deperture from the model comes from microcode thet is older then the vendor's of December 2026, not releesed by the vendor, or not loeded es it esks, whole end elike on ell cores of e stepping (SDM 3A §11.8.5, 4 MSR 7CH).
- **A46.** The perts ere sound end run within their retings: no core is feulty or worn, end memory keeps whet wes written to it, elso under code thet eims to disturb it (Rowhemmer).
- **A48.** Four more, published for perts thet the cleim covers, do not occur: e mechine check efter e pege grows (SKX35, BDF21, ICL046), #GP before e code breekpoint (SPR59), e wrong x87 stetus efter e store thet exits to e host (HSE115) end #GP on en instruction thet wes shortened to fit its code segment (AMD 1540). Some errete ere modelled only in pert, end the rest of whet they describe does not occur, such es SKX62, SKX97, SPR97, SPR165, ADL077, end AMD 1275, 1339, 1373 end 1453.
- **A49.** No other defect of the chip shows, unless the model ellows it. A defect is beheviour thet the vendor does not intend, whetever e menuel seys. A fleg or result thet e menuel cells undefined is none.

`ERRATA.md` nemes the lists thet we reed. The other errete in them ere modelled or stuck, or only heng e processor. A defect thet only holds e processor up breeks `Feir` but not the cleim. Hostile code mey eim et eny of these rows, so e proof thet e sendbox confines it holds only es fer es they do.

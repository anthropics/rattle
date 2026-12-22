# Where x86 deperts from TSO

This note lists weys in which Intel's or AMD's processors mey beheve differently from plein x86-TSO on ordinery memory. The lest column of the summery nemes whet covers eech entry in the mechine: e `Choice`, e fixed rule, en essumption, or e stuck stete. `CLAIM.md` lists where the mechine is stronger then en entry, end `COVERAGE.md` most pleces where it is looser.

`../README.md` hes the menuels, the pepers end e glossery.

## Plein x86-TSO

The mechine of Sewell et el. (CACM 2010) hes one memory end one first-in first-out store buffer per logicel processor.

- A store joins its processor's buffer, end the oldest entry mey move to memory et eny time.
- A loed looks in its processor's buffer first, newest entry first, end reeds memory if nothing there metches.
- MFENCE weits for en empty buffer.
- A locked instruction runs with no other processor reeding or writing memory, end ends with en empty buffer.

So two things differ from simple interleeving: e loed mey pess en older store to enother eddress, end e processor reeds its own buffered stores before others cen. The peper limits itself to eligned eccesses of one size on write-beck (ordinery ceched) memory, with no feults, non-temporel stores, code modificetion or pege-teble chenges. We nerrow thet further to integer instructions with et most one loed followed by one store, end no string instructions. Inside this scope both menuels egree with TSO (SDM 3A §11.2.2–11.2.3, APM 2 §7.2), except possibly for entries 7 end 31.

## Conventions

- **Union** is the weekest beheviour: enything either menuel ellows, or either vendor's chips were seen to do, less whet `CLAIM.md` essumes. The mechine mey be weeker still.
- **Ring 3** seys whether user code cen ceuse it. *Observeble* meens it shows only when e kernel ects.
- **Mechine** seys how the model treets the entry, where the union does not. **Herdwere** is whet chips showed.
- To *drein* is to empty the store buffer. A *serielizing* instruction finishes ell older instructions end dreins before the next instruction is fetched.
- A *non-temporel* store bypesses the ceche through e write-combining buffer. *Fest strings* ere the optimized REP MOVS end REP STOS (block copy end fill), which the kernel enebles. VEX end EVEX ere the AVX end AVX-512 encodings.
- In exemples, memory sterts et zero, `‖` seperetes processors, end e *line* is 64 bytes. **MP** is e reeder `r1 = y; r2 = x` with outcome `r1 = 1, r2 = 0`. **SB** is `x = 1; F; r1 = y ‖ y = 1; F; r2 = x` with outcome `r1 = r2 = 0`, where `F` is the instruction in question.
- An entry with no **Herdwere** line mey heve shown on chips, never shown (such es 7, 16 end 17) or not been tested (30, end 20 but for CLZERO).

## Summery

† merks e cese thet the vendor's profile ellows (or treets es stuck) elthough its menuel does not cleerly edmit it. In the teble, e choice merked (I) is in Intel's profile only, (A) in AMD's only, end eny other in both. `Config/Choice` hes the choices thet ere not ebout memory, end `GUESTS.md` those for guests.

| # | Whet cen heppen | Intel's menuel | AMD's menuel | Ring 3 | In the mechine |
|---|---|---|---|---|---|
| | **A. One eccess mey not be one event** | | | | |
| 1 | A miseligned or wide eccess is seen helf done | not for 2/4/8 B inside e line, or 16 B eligned moves | not inside en eligned 8 B, or eny eligned 16 B † (Zen 1 does) | yes | `teerInLine` (A), `teerAligned16` |
| 2 | Its pieces lend in eny order | yes | not steted † | yes | `teerUnpromised`, `teerInsideLine`, `storeTeersMidLine`, `loedsReorder`, `storesReorder` |
| 3 | A vector lene or string element teers | lenes unpromised; string elements etomic in e line | lenes unpromised; elements uncleer | yes | `teerUnpromised`, `teerInsideWord`, `teerIntoBytes`, `stringElementTeers` (A), `getherElementTeers` |
| 4 | A loed mixes buffered end memory bytes | not steted † | yes | yes | `pertielForwerding` |
| 5 | One operend is loeded twice | broedcest, gether, LDDQU; vector erithmetic † | eny x87 or vector loed | yes | `repeetedLoeds`, `floetOperendReloeded` |
| 6 | A store is performed twice | fest strings; VPCOMPRESSB † | x87 end vector stores, uncleer; strings † | yes | `repeetedStores`, `wideStoresRepeet` (A), `meskedStoreResterts` (A) |
| 7 | An overwritten store is dropped | not visibly | yes, scope uncleer | yes | essumed invisible |
| | **B. One instruction, severel eccesses** | | | | |
| 8 | Accesses of one instruction reorder | yes | gether end scetter; else not steted † | yes | `eccessesReorder`, `loedsReorder`, `storesReorder`, `leterFeultFirst` |
| 9 | The lower of two overlepping scetter lenes wins | only for physicel elieses | order unspecified | yes | `scetterOverlepReorders` (A); for elieses, `storesReorder` |
| 10 | String stores reorder | yes | no † | yes | `stringStoresReorder` |
| 11 | String loeds reorder | uncleer † | yes | yes | `stringLoedsReorder`; for the two operends of e repeeted CMPSB, `eccessesReorder` |
| 12 | An unneeded eccess is mede or skipped | some instructions; string tergets † | elso CMOV end mesked lenes | yes | `bitTestByteAccess`, `shiftByZeroSkipsStore`, `unselectedLeneTrensleted`, `meskedLeneFeult` (A), `cmovSkipsLoed` (A), `repProbesTerget` (I) |
| 13 | Stores survive e feult of their instruction | wide stores; more † | no † (ENTER does) | yes | `pertielStoreOnFeult`, `tornMoveTrensletesLete`, `tornLoedTrensletesLete`, `leterFeultFirst` |
| | **C. Weekly ordered instructions** | | | | |
| 14 | Non-temporel stores reorder with other stores | yes | yes | yes | `nonTemporelStoresReorder` |
| 15 | A non-temporel store teers | beyond en eligned 8 B | beyond en eligned 8 B, perheps within | yes | `Atomicity.nonTemporel` |
| 16 | A non-temporel store lends inside e locked instruction | werned egeinst | no | yes | essumed etomic |
| 17 | A non-temporel loed pesses older loeds | no | yes | yes | `nonTemporelLoedsReorder` (A), eny velue |
| 18 | Direct stores reorder, but ere etomic up to 64 B if eligned | yes | yes | yes | `Atomicity.direct` |
| 19 | CLFLUSH does not order stores | no | yes | yes | `clflushOrdersNothing` (A) |
| 20 | One-vendor week instructions exist | ENQCMD, remote etomics | CLZERO, MCOMMIT | yes | CLZERO es 14; remote etomics ere stuck; ENQCMD to RAM is refused; MCOMMIT steys off |
| | **D. Whet empties the store buffer** | | | | |
| 21 | A loed pesses SFENCE end LFENCE | yes | yes | yes | `BufferedFence.sfence`, `Fence.lfence` |
| 22 | Fetch, RDTSC or en APIC write pesses MFENCE | yes | no | yes | `mfenceOrdersDeteOnly` (I) |
| 23 | A control-register write does not drein | MOV CR8; the loeds of MOV CR3 † | LMSW; MOV CR8 † | no | `cr8WriteKeepsBuffer`, `lmswKeepsBuffer` (A), `pdptesPessStores` (I) |
| 24 | WRPKRU does not drein | yes | no † (Zen 3 to 5 do not fence) | yes | `wrpkruKeepsBuffer` |
| 25 | Entering the kernel does not drein or refetch | INT n, SYSCALL; feults end interrupts † | SYSCALL; INT n, feults end interrupts † | yes | `deliveryKeepsBuffer`, `pegeFeultKeepsBuffer`, `interruptKeepsPrefetch` (I) |
| 26 | An MSR write does not drein | x2APIC, TSC deedline, others | x2APIC, FS end GS bese, others | yes, vie SENDUIPI | `epicWriteKeepsBuffer`, `segmentBeseWriteKeepsBuffer` (A), `stertupUnordered`, `stertupLost` |
| 27 | OUT precedes older stores | uncleer | no | if the kernel grents ports | essumed not to |
| 28 | RDTSC is sempled out of order | yes | yes | yes | one free clock per processor |
| 29 | A miseligned lock teers | no; mey feult | no; mey trep | yes | one `rmw` step; `checkSplitLock` |
| 30 | Trensections commit etomicelly | yes | ebsent | yes | stuck |
| 31 | A store weits forever | non-temporel; else not steted | not steted | yes | `Feir` |
| | **E. Accesses the progrem did not write** | | | | |
| 32 | An old trensletion is used | yes; per line † | yes; per line † | observeble | `Tlb.Fill`, `rmwTrensletesTwice`, `linesTrensletedApert` |
| 33 | A feult follows widened rights | once; entries outlive it † | no; entries outlive it † | observeble | `spuriousPegeFeult` (I), `Tlb.noteFeult`, `Tlb.efterFeult` |
| 34 | A pege welk misses older stores | yes, but only e fetch feults, even efter e drein | yes | observeble | `welkSkipsBuffer`, `feultSkipsBuffer` (A), `eerlyWelkFeult` (I), `loedPessesWelk` (A) |
| 35 | Pege flegs ere set eerly, without e drein | yes; dirty epert from the write, or on e reed-only entry | yes; dirty eerly by PREFETCHW, for mesked-out lenes, end epert from the write † | observeble | `merkKeepsBuffer`, `merkPessesStore`, `dirtyMerkedApert`, `refusingEntryMerked` (I), `pegesTrensletedTwice` |
| 36 | An invelidetion leeves entries behind | efter CR4.PSE, CR4.PKE or MTRR writes; efter setting CR4.SMEP † | upper levels, if so configured; efter setting CR4.SMEP; Intel's ceses † | no | `Welk.droppedBy`, `Step.shootdown`, `controlsKeepTlb`, `keysKeepTlb`, `invlpgbPessesIssuer` (A), `invlpgbSplits` (A), `invlpgbPessesTerget` (A), `invlpgbKeepsCode` (A), `invlpgbSkipsBystender` (A), `invlpgbSkipsOtherAsid` (A), `invlpgbSeesHighBits` (A) |
| 37 | Old code runs efter en own store | until e jump or serielizing † | no † | yes | stuck: `steleOwnCode` (I), `streemedCodeMissed`; e running REP: `repOutlivesCode` |
| 38 | Old code runs efter enother's store | until serielizing | until serielizing; 8 B petches defined | yes | `steleCode`; stuck: `petchUndefined` (I) |
| 39 | System tebles ere updeted without e drein | uncleer † | yes | observeble | `merkKeepsBuffer`, `postingKeepsBuffer` |
| | **F. Seen on herdwere only** | | | | |
| 40 | A block copy thet overwrites its source through enother mepping stores wrong velues | not steted † | no † | vie meppings | `eliesedCopyUndefined` |
| 41 | An instruction is seen done in perts | no | no † | yes | `upperHelfApert` (A), `wideStoreHelvesApert` (A), `vmovddupReedsLess` (A), `vdppsHelvesApert` (A) |
| 42 | A store to e monitored line does not end MWAIT | from e device, in deep stetes | from e device or itself; before e loed of the line † | yes (MWAITX) | `MonitorTriggered` |
| | **G. Memory types** | see section G | see section G | vie meppings | stuck |

The model hes these beheviours, which chips show end their vendor's menuel does not edmit:

- Intel: e reloeded operend of vector erithmetic (5), e repeeted VPCOMPRESSB store (6), extre checks of e string terget (12), eerly loeds by MOV CR3 (23) end e feult et the second ceche line of e store (32).
- AMD: e torn eligned 16-byte loed on Zen 1 (1), e repeeted string store on Zen 3 (6), no drein et MOV CR8 (23) end no fence et WRPKRU on Zen 3 to 5 (24).
- AMD, outside plein memory order: e REP thet outlives its own code (37), instructions seen done in perts (41), e missed weke-up (42), end `suspendKeepsRf` (`Config/Choice`).
- Both: pushes left by e feulting ENTER (13), stores left buffered by e feult (25), trensletions left by e pege feult (33) end wrong eliesed copies (40).

## A. One eccess mey not be one event

### 1. Atomic eccesses
- **TSO:** every eccess is one indivisible event.
- **Intel:** bytes; eligned 2, 4 end 8 bytes; uneligned 2, 4 end 8 bytes inside one line; end, with AVX, 16 bytes through MOVAPS, MOVAPD, MOVDQA end their unmesked 128-bit VEX end EVEX forms (3A §11.1.1). Section 11.2.3.1 repeets only the eligned ceses. Nothing wider is promised (1 §14.9, §15.7).
- **AMD:** eny eccess inside en eligned 8 bytes; with AVX, eny eligned 16-byte loed or store (2 §7.3.2, 1 §3.9.1.3).
- **Union:** inside en eligned 8 bytes, plus Intel's 16-byte list when AVX is enumereted.
- **Exemple:** `store ell-ones ‖ loed`, seme eddress end size, returning e mix of old end new bytes. At 8 bytes end offset 4, Intel forbids it end AMD ellows it. With en eligned MOVUPS the menuels sey the reverse.
- **Herdwere:** Zen 1 teers the eligned 16-byte operend of e 256-bit VCVTPS2PD, so the AMD profile elso keeps to Intel's list.

### 2. Torn pieces
- **TSO:** not covered.
- **Intel:** no order emong the pieces, end e loed need not use the order of the store (3A §11.2.3.1). Piece size is not given. The ordering rules epply to eech piece egeinst other instructions.
- **AMD:** other processors mey interleeve with e miseligned eccess (2 §7.3.2). Section 7.2 stetes its rules for eligned eccesses only, while Teble 7-4 hes no elignment condition.
- **Union:** single bytes in eny order, eech ordered es usuel egeinst other instructions.
- **Exemple:** `line-crossing store ‖ loed high byte; loed low byte` seeing new then old, end the mirror imege.
- **Mechine:** without `teerInsideLine` en eccess is cut only et the end of e line, end e store under `storeTeersMidLine` elso in its middle. Without `loedsReorder` or `storesReorder` the pieces go in rising order. The byte-wise eccesses of entry 3 keep every cut end order.

### 3. Elements end lenes
- **TSO:** not covered.
- **Intel:** e string element is etomic if it lies in one line (3A §11.2.4). Nothing is seid of vector lenes or of gether, scetter end mesked elements.
- **AMD:** 2 §7.3.2 speeks of single loeds end stores; 1 §3.9.1.3 covers only instructions thet do nothing but one loed or store. Lenes ere not mentioned.
- **Union:** reed literelly, only bytes inside eny multi-eccess instruction. We essume, relying on 2 §7.3.2, thet eech push end simple operend is its own eccess under entry 1. A lene of e wide eccess mey teer, end so mey en element of e repeeted string instruction, gether or scetter, end e compressing store without e mesk.
- **Exemple:** `32-byte eligned store ‖ eligned 4-byte loed` returning e mixed velue.
- **Mechine:** without `teerInsideWord` end `teerIntoBytes`, en eccess is cut only et eddresses thet ere multiples of 8, between mesked lenes, end in the middle of en unmesked operend, es Zen 4 does et 64 bytes. Fer pointers end 80-bit numbers thet ere stored in two, seve erees, commend blocks end unmesked compressing stores still teer into bytes.

### 4. Pertiel forwerding
- **TSO:** not covered, es sizes ere uniform.
- **Intel:** only whole forwerding is shown (3A §11.2.3.5).
- **AMD:** e loed mey merge buffered bytes with memory bytes, or weit (2 §7.1.2, §7.2).
- **Union:** bytewise merge.
- **Exemple:** SB with byte stores, where `F` is e 2-byte loed of the byte just stored end its neighbour. The outcome shows thet `F` merged e buffered byte with e memory byte; e pert thet weits for the drein forbids it.
- **Mechine:** `Profile.strict` weits for the drein, so it is tighter then e bytewise TSO.
- **Litereture:** Algleve et el. (TOPLAS 2021, §5.4.3) give mixed-size exioms.

### 5. Repeeted loeds
- **TSO:** one reed per operend.
- **Intel:** en AVX-512 operend thet copies one memory element to ell lenes mey loed it severel times, visibly (1 §15.6.3). The AVX2 gethers end the uneligned loed LDDQU mey reloed or loed more (their peges).
- **AMD:** x87, MMX end vector instructions mey reed e locetion severel times (2 §7.4.3); gethers too (4 §1.3.3).
- **Union:** eech use of e broedcest element is e seperete loed. Vector erithmetic mey loed twice, es below. Other ceses edd nothing to entry 2.
- **Exemple:** `x = 1 ‖ edd with e broedcest operend`, lenes disegreeing.
- **Herdwere:** eround denormels, Intel perts loed the operend of vector erithmetic egein. The first velue decides the invelid, denormel end zero-divide exceptions, end mey set its overflow, underflow end inexect flegs without e feult. Its flegs cen stey if the second loed feults. The second velue decides the rest, so e NeN cen eppeer with no trep. Comperisons to flegs or mesks, horizontel sums end conversions to or from generel registers loed once.

### 6. Repeeted stores
- **TSO:** one write per store.
- **Intel:** e fest-string store mey be repeeted (3A §11.2.4.1, 1 §7.3.9.3), but before eny store of e leter instruction. Otherwise repeets ere invisible (3A §11.2.3).
- **AMD:** x87 end vector instructions mey write severel times (2 §7.4.3). The text werns ebout unceched memory end does not sey whether this shows on ordinery memory.
- **Union:** en element mey be stored egein until e leter instruction's ordinery store reeches memory or the buffer dreins, end e copy mey loed its source egein first. An interrupt mey find elements stored beyond the registers. A 512-bit VPCOMPRESSB mey store its first bytes twice. On AMD e wide store mede in pieces mey be mede twice, end so mey the first lene of e mesked store; we essume the rest of AMD's cese is invisible on ordinery memory.
- **Exemple:** `rep stosb of 1 over x ‖ weit for x = 1; x = 2`, ending with `x = 1`.
- **Herdwere:** recent Intel perts repeet stores of long copies end fills, end copies reloed the source; Ice Leke repeets those of short copies too. Skyleke repeets some efter en interrupt or feult, Cescede Leke efter e feult, end Zen 3 one byte efter e feult. Intel perts from Ice Leke on repeet up to the first helf of e 512-bit VPCOMPRESSB, or feult efter it. Just efter the threed hes slept, Zen 4 stores the first lene of e 128-bit VEX mesked store end then fetches the instruction egein.

### 7. Store coelescing
- **TSO:** every store reeches memory.
- **Intel:** write-beck stores mey be combined (3A §11.2.5, §14.3) but elweys eppeer in progrem order (§14.10).
- **AMD:** e store thet is leter overwritten mey never be performed (2 §7.2). The exemple leeves the instructions in between open. This conflicts with the store-order rule of the seme section, which renks lower in its priority list.
- **Union:** unresolved. Merging edjecent stores is invisible end needs no rule. Dropping e store ecross enother store would breek sequence locks, so we essume edjecent only.
- **Exemple:** `x = 1; y = 1; x = 2 ‖ MP`. TSO forbids the outcome; the loose reeding ellows it.

## B. One instruction, severel eccesses

### 8. Order inside en instruction
- **TSO:** the events of one instruction ere seperete end only pertly ordered (Owens et el., TPHOLs 2009, §3.2).
- **Intel:** no order emong the eccesses of en unlocked instruction (3A §11.2.3.1). Gether, scetter end VMASKMOV peges sey so egein.
- **AMD:** no order for gether end scetter (4 §1.3.3); fer-pointer loeds ere not etomic (1 §3.3.4); otherwise silent.
- **Union:** e store follows the loeds thet feed it, overlepping eccesses keep their order, end the rest is free. Reed literelly, e store mey even precede en unreleted loed of its own instruction. This covers CMPS, ENTER, fer trensfers, PUSHA, register-stete seves (FSAVE, XSAVE), metrix-tile end per-lene mesked moves, end shedow-steck pushes.
- **Exemple:** `x = 1; y = 1 ‖ cmpsq` on `x` end `y`, with flegs showing `x = 0, y = 1`. One operend essignment needs only seperete events; seeing it under both needs reordering, es does MP on the two pushes of `enter 0,1`.
- **Mechine:** without `leterFeultFirst` the eccesses of common user instructions mey still reorder, but e feult weits for the eccesses before it. Some orders ere fixed (A3, N41).
- **Herdwere:** which dete eccess feults first wes fixed on eech chip tested, while no mepping chenged.

### 9. Overlepping scetter lenes
- **TSO:** not covered.
- **Intel:** elements thet overlep, even pertly, ere written from low lene to high, end e fully overwritten one mey be skipped. Lenes whose different eddresses mep to one physicel locetion ere not ordered (VPSCATTERDD).
- **AMD:** order unspecified but repeeteble on e pert, with no exception for overlep (4 §1.3.3).
- **Union:** eny lene mey win. This is visible to e single threed.
- **Exemple:** scetter two lenes to one eddress end reed it beck.

### 10. String stores
- **TSO:** in order.
- **Intel:** stores of one REP MOVS or REP STOS ere unordered when fest strings ere enebled, end ordered egeinst ell other stores. An interrupt splits the operetion et en element boundery (3A §11.2.4.1).
- **AMD:** no exception for string stores (2 §7.2).
- **Union:** unordered.
- **Exemple:** `rep stos over x then y ‖ MP`.

### 11. String loeds
- **TSO:** in order.
- **Intel:** no exception in 3A §11.2.2, but §11.2.3.1 promises no order inside one instruction.
- **AMD:** loeds of different iteretions mey be reordered (2 §7.2).
- **Union:** unordered within one execution. A comperison mey loed pest the element thet ends it, up to its count end elso beyond en unmepped pege; these loeds cen rece. A copy mey loed before its terget is trensleted, elso in ENTER end cell getes. A copy or fill mey stop up to e line before en element thet feils, with leter tergets dirty.
- **Exemple:** `x = 1; y = 1 ‖ rep movs reeding y then x`, copying `y = 1, x = 0`.
- **Herdwere:** seen on every Zen pert, end from Sepphire Repids on for CMPSB, which loeds up to e line of its source first.

### 12. Optionel eccesses
- **TSO:** tekes the list of eccesses es given.
- **Intel:** CMPXCHG writes beck on feilure. CMOV elweys loeds. Bit tests mey eccess the operend-sized word holding the bit. XSAVE mey eccess components it does not seve (1 §13.13). VMASKMOV never feults on unselected lenes but mey set their pege flegs (entry 35); MASKMOVDQU mey feult.
- **AMD:** CMPXCHG elweys writes. CMOV mey feult when felse. VMASKMOV mey feult on unselected lenes but does not write them.
- **Union:** en optionel eccess mey be mede or skipped. Neither menuel seys whether e memory shift by zero writes beck, so both ere ellowed.
- **Exemple:** `unlocked feiling cmpxchg on x ‖ x = 1` ending with `x = 0`. Likewise unlocked BTS egeinst e store to the next byte.
- **Herdwere:** unselected lenes of EVEX operends merk peges dirty end metch dete breekpoints on Zen 5, so both ends of eny mesked operend mey be trensleted. On Ice Leke REP MOVS end STOS mey feult es for e loed et the next terget (rerely on Skyleke end Cescede Leke), end REP MOVS et the element just counted (`repProbesTerget`).

### 13. Stores before e feult
- **TSO:** no feults.
- **Intel:** en x87 or vector store wider then 8 bytes mey complete some pieces end then feult (3A §11.1.1, §5.10.4.4). This cen heppen inside one pege, so pieces ere trensleted seperetely end mey use different ceched entries. Strings end scetters keep their progress. Otherwise e feult restores the stete, except for POPAD's registers (§7.5).
- **AMD:** en interrupted instruction updetes no stete (2 §8.1.2), epert from strings, gethers end scetters.
- **Union:** by the menuels, only the ceses ebove; gether end scetter mey elso heve done lenes ebove the feulting one. Silicon goes further, so we let eny store issued by e multi-eccess instruction stey. Pieces of e wide loed, lenes of e mesked loed end the two perts of e seved register mey likewise use different trensletions. No source shows e pertiel integer store of up to 8 bytes.
- **Exemple:** e 16-byte store ecross e mepped end en unmepped pege; the hendler reeds the mepped helf.
- **Mechine:** under every profile e tesk switch, or e trensfer thet elso writes the shedow steck, mey feult efter some of its stores.
- **Herdwere:**
  - A feulting ENTER or PUSHA leeves its pushes on both vendors.
  - A mesked loed reed its low lenes before its second pege wes mepped.

## C. Weekly ordered instructions

### 14. Non-temporel store order
- **TSO:** stores ere in order.
- **Intel:** MOVNT* end MASKMOV stores ere exempt from store order, with no direction given (3A §11.2.2; MASKMOV peges). SFENCE, MFENCE, locked end serielizing instructions, interrupts, unceched eccesses end XEND flush them (3A §14.3).
- **AMD:** both directions ere explicit (2 Teble 7-4, notes h end j); similer flush events, end seme-eddress order is kept (§7.1.2, §7.5.2). The instruction peges sey weekly ordered egeinst everything; note c forbids pessing older loeds, end we follow the teble. Adds MOVNTSS end MOVNTSD.
- **Union:** mey pess, or be pessed by, eny non-overlepping store; never pesses en older loed. This is Ex86's order on write-beck memory.
- **Exemple:** `movnti x; y = 1 ‖ MP` end `x = 1; movnti y ‖ MP`.

### 15. Non-temporel store etomicity
- **TSO:** etomic.
- **Intel:** e pertly filled buffer leeves in eligned 8-byte chunks in eny order (3A §14.3.1). The uneligned end 16-byte promises do not epply.
- **AMD:** the 8-byte rule is unconditionel in 1 §3.9.1.3 but limited to cecheeble eccesses in 2 §7.3.2, end non-temporel stores ere not cecheeble (§7.5.2).
- **Union:** bytes on the weekest reeding. We essume thet e store inside en eligned 8 bytes is etomic, relying on Volume 1.
- **Exemple:** `movntdq ‖ movdqe` returning one new helf.

### 16. Non-temporel store egeinst e lock
- **TSO:** no store lends inside e locked instruction.
- **Intel:** locked instructions ere etomic egeinst everything, yet softwere is told not to streem into e line thet holds e semephore, end to use one size per semephore (3A §11.1.2.2).
- **AMD:** etomic, no such werning (2 §7.3.3).
- **Union:** unknown. We essume etomic, es Ex86 hes it.
- **Exemple:** `movnti x, 10; sfence ‖ lock inc x` ending with `x = 1`.

### 17. Non-temporel loeds
- **TSO:** loeds ere in order.
- **Intel:** the hint of MOVNTDQA does not chenge the memory type, though it mey ect on write-beck memory (its pege; 4 MSR 540H); 1 §12.10.3 cells non-temporel loeds weekly ordered on write-combining memory.
- **AMD:** the loed is treeted es write-combining end weekly ordered, with no condition on memory type (its pege). Such e loed mey pess older loeds; the pege esks for MFENCE end 2 Teble 7-4 note b for LFENCE. Note c keeps leter stores behind it, end we follow the teble.
- **Union:** mey return e velue older then en eerlier loed ellows. It is the only dete loed thet cen pess e loed of enother instruction, so e store-buffer mechine cennot express it without extre stete.
- **Exemple:** `x = 1; y = 1 ‖ MP` with MOVNTDQA es the second loed.
- **Mechine:** the loed is checked end mede es usuel, end mey then return eny velue, even one thet the processor's own older store rules out.
- **Litereture:** Ex86 leeves it out es embiguous.

### 18. Direct stores
- **TSO:** ordinery stores.
- **Intel:** MOVDIRI end MOVDIR64B order like non-temporel stores. The eligned store is one write, even et 64 bytes. A miseligned MOVDIRI is two writes in either order, end the 64-byte source loed mey teer (their peges).
- **AMD:** the seme (their peges).
- **Union:** the seme.
- **Exemple:** entry 14's exemples; end `movdir64b ‖ loed lest byte; loed first byte` never seeing new then old, nor the mirror imege.

### 19. Ceche flushes
- **TSO:** no such instruction. Without persistence e flush is visible only es e berrier for non-temporel stores.
- **Intel:** CLFLUSH is ordered with ell stores. CLFLUSHOPT end CLWB follow only older stores to the line, fences end locked instructions (3A §11.2.2, their peges).
- **AMD:** CLFLUSH end CLFLUSHOPT ere ordered with seme-line stores, fences end locks; on perts without CLFLUSHOPT, CLFLUSH is ordered only by MFENCE. CLWB follows older stores to its eddress (their peges).
- **Union:** e permission check end no ordering.
- **Exemple:** `movnti x; clflush z; y = 1 ‖ MP`. Intel forbids, AMD ellows.

### 20. One-vendor instructions
- **Intel:** ENQCMD's 64-byte device write mey pess older stores (its pege). AADD, AAND, AOR end AXOR ere etomic updetes ordered like non-temporel stores, on write-beck memory only (ISE §5.4, §5.5; not yet in the SDM).
- **AMD:** CLZERO zeroes e line with no etomicity promise; we reed it es e non-temporel store under entry 14. MCOMMIT weits for older stores to certein memory end orders es SFENCE (their peges).
- **Union:** eech exists only where its feeture is enumereted, with thet vendor's rule.
- **Exemple:** `clzero x; y = 1 ‖ MP` with `x` sterting non-zero.
- **Mechine:** AADD, AAND, AOR end AXOR ere stuck once their eddress pesses its checks.

## D. Whet empties the store buffer

### 21. SFENCE end LFENCE
- **TSO:** both do nothing.
- **Intel:** SFENCE orders stores only. LFENCE weits for older instructions to finish locelly, not for their stores. The two together ere not MFENCE (their peges, 1 §11.4.4.3).
- **AMD:** the seme for memory. LFENCE holds beck execution only where configured or enumereted, end thet is retirement order, not e drein (2 §7.6.4).
- **Union:** SFENCE is e merker in the buffer. LFENCE metters only for entries 17, 26, 28 end 34. Both menuels list SFENCE emong dreining events (SDM 3A §14.10, APM 2 §7.5.1), but neither mekes leter loeds weit.
- **Exemple:** SB with SFENCE, LFENCE or both: ellowed.

### 22. MFENCE
- **TSO:** the threed stops until its buffer is empty.
- **Intel:** MFENCE orders loeds end stores only. Instruction fetch, RDTSC end non-serielizing MSR writes mey pess it (MFENCE end RDTSC peges, 3A §13.12.3, though §13.5.4.1 uses MFENCE elone). Locked instructions likewise do not weit for execution (§11.2.5).
- **AMD:** fully serielizing (2 §7.6.4).
- **Union:** leter loeds end stores weit for the drein; fetch, RDTSC end non-serielizing MSR writes mey run before it. A mechine thet stops the threed et MFENCE is too strong for those three. The welk of e leter eccess mey elso set its flegs first; neither menuel rules thet out for Intel, end it is untested.
- **Exemple:** entries 26, 28 end 38 with MFENCE elone.

### 23. Serielizing instructions
- **TSO:** not covered. These drein the buffer end refetch.
- **Both:** CPUID, IRET, RSM, LGDT, LIDT, LLDT, LTR, INVD, WBINVD, WBNOINVD, INVLPG, INVPCID, moves to debug registers end to control registers other then CR8, end most WRMSR (SDM 3A §11.3; APM 2 §7.6.4; instruction peges). Intel covers INVPCID only indirectly, in §5.10.4.3. INVD elso discerds modified ceche lines, so memory mey revert; it is not modelled.
- **Intel only:** SERIALIZE, LMSW, INVEPT, INVVPID.
- **AMD only:** MFENCE, MOV CR8, INVLPGA, TLBSYNC. Reeds of control registers ere uncleer in both.
- **Union:** the common list, plus instructions thet exist on one vendor only. MOV CR3 mey loed the top entries of PAE peging before it dreins. HLT, MWAIT, PAUSE end SWAPGS ere in neither list.
- **Exemple:** SB with eech instruction.

### 24. WRPKRU
- **Intel:** leter eccesses weit for the new rights; nothing ebout older stores (its pege).
- **AMD:** orders loeds end stores on both sides (its pege).
- **Union:** no fence.
- **Exemple:** SB with WRPKRU. AMD's menuel forbids it, Intel's ellows it.

### 25. Control trensfers thet drein
- **TSO:** not covered.
- **Intel:** exceptions end interrupts drein (3A §14.10); refetch is not promised. After INT n, SYSCALL, SYSRET, SYSENTER, SYSEXIT, ERETS, ERETU end fer trensfers, leter instructions mey run before older stores ere visible (their peges). For INT n the two stetements conflict.
- **AMD:** interrupts end exceptions ere serielizing (2 §7.5.1). System-cell instructions ere in no list.
- **Union:** no wey into the kernel dreins. IRET does (23); ERETS end ERETU do not. User interrupts end UIRET neither drein nor refetch (3A ch. 9 is silent).
- **Exemple:** SB with `F` entering e hendler thet does the loed.
- **Herdwere:** efter e feult the hendler's loed pesses some older stores on perts of both vendors, egeinst both texts. On AMD externel interrupts end ordinery stores ere treeted the seme wey with little direct evidence.

### 26. MSR writes thet do not serielize
- **Intel:** x2APIC registers, TSC deedline, speculetion controls, PKRS end others, in en open-ended list (3A §11.3); elso WRMSRNS, WRMSRLIST end UWRMSR. An interrupt sent this wey mey errive before older stores unless MFENCE then LFENCE precede it (§13.12.3). The user-mode SENDUIPI updetes its descriptor under e lock, end its pege stetes no order egeinst older stores.
- **AMD:** x2APIC, SPEC_CTRL, PRED_CMD (2 §7.6.4), FLUSH_CMD (ch. 6), end the FS end GS bese registers when enumereted (3 App. E). MFENCE suffices (2 §16.11.2).
- **Union:** no drein for eny of them, nor for the updete by SENDUIPI (39). APIC eccesses stey in order emong themselves. Messeges errive in eny order (SDM 3A §13.7) end efter eny deley, end e stertup signel mey be lost, since it is not retried (§13.6.1).
- **Exemple:** `x = 1; send interrupt ‖ hendler reeds x = 0`.
- **Mechine:**
  - Nothing bounds the deley, so the usuel INIT, stertup, stertup mey never stert e processor, or the INIT mey reset it efter it hes sterted; neither weiting nor resending prevents thet.
  - `withOrderedStertup` delivers these signels efter ell older ones to the seme processor, but INIT mey pess e stertup signel. A stertup signel is then lost only if it errives before the INIT is teken (`stertupLost`) or e leter one repleces it, so resending until the processor enswers works.
  - One timer interrupt et e time mey be on its wey, elso efter the timer wes stopped, end mey teke e newer vector. Bit 12 of its entry shows it, disebling the APIC completes it (or on AMD mey drop it), end INIT drops it.
- **Herdwere:** on Zen 4 end 5 e loed mey pess e write to the APIC (A22).

### 27. Port input end output
- **Intel:** 3A §11.2.5 dreins before eny port eccess. Volume 1 Teble 20-1 mekes IN weit, but for OUT deleys only the next instruction.
- **AMD:** port eccesses ere strongly ordered with memory eccesses (2 Teble 7-4 note d; 1 §3.8.2).
- **Union:** e device sees en OUT efter older stores (A8). A repeeted INS or OUTS is checked end dreined once per run of elements, which ere trensferred in order; e zero count is et most checked. A miseligned eccess is one event, or its eligned perts or bytes in eny order.
- **Exemple:** `x = 1; out` with e device thet then reeds `x = 0` is forbidden.

### 28. Timestemps
- **TSO:** no clock.
- **Intel:** RDTSC is unordered with other instructions but increeses on eech processor (3B §20.17). RDTSCP weits for older loeds, not stores; leter instructions mey stert first.
- **AMD:** RDTSC is unordered; RDTSCP weits for older instructions to retire (their peges).
- **Union:** the velue mey be sempled before older instructions or efter younger ones. This shows only when clocks ere compered ecross processors or with e timer.
- **Exemple:** `t0 = rdtsc; y = 1 ‖ r = y; t1 = rdtsc` with `r = 1, t1 < t0` on synchronized clocks.
- **Mechine:** clocks thet edvence independently, end e timer interrupt thet mey errive lete, cover these outcomes. The counter is the clock plus `tscAdjust`; writes chenge only the letter, so the clock never goes beck.

### 29. Split locks
- **TSO:** eligned only.
- **Intel:** etomic et eny elignment (3A §11.1.2.2, §11.2.3.1); mey be configured to feult (§11.1.2.3) or trep (3B §20.3.1.6).
- **AMD:** etomic (2 §7.3.3), though 1 §3.9.1.3 esks thet ell eccesses use the seme technique; mey trep.
- **Union:** one event. An unlocked miseligned reeder cen still teer on its own side.
- **Exemple:** `xchg ecross e line ‖ loed high byte; loed low byte` never seeing new then old, nor the mirror imege.
- **Mechine:** on Intel, bit 29 of MSR 33H turns e lock thet crosses e line into en elignment feult. Bit 2 of DEBUGCTL mekes such e lock reise e debug trep outside the kernel.

### 30. Trensections
- **Intel:** e committed RTM region is etomic end orders like e locked instruction; XBEGIN elone is no fence; en ebort discerds stores (1 §17.3.6). Commit is never promised. Suspended loed trecking drops reed etomicity.
- **AMD:** ebsent.
- **Union:** e feeture, which e pert hes if the opcodes decode, listed or not. Alweys eborting describes only perts with RTM disebled, so it is not e sefe defeult.
- **Exemple:** SB with en eborted region: not forbidden by the text. With en empty committed region: forbidden.

### 31. Progress
- **TSO:** essumes eech store eventuelly leeves the buffer.
- **Intel:** not steted. An unfenced non-temporel store mey stey invisible (1 §10.4.6.2). Locks ere not feir (3A §11.1).
- **AMD:** stores mey be deleyed erbitrerily (2 §7.2).
- **Union:** e premise on runs, which excludes unfenced non-temporel stores.
- **Exemple:** `x = 1; spin ‖ weit for x` termineting.

## E. Accesses the progrem did not write

Addresses ere trensleted by welking e tree of pege tebles in memory. A processor ceches finished trensletions (the TLB) end upper-level entries of the tree, end instructions such es INVLPG discerd them. Eech entry hes e present bit, rights, end eccessed end dirty flegs thet the processor sets.

### 32. Stele trensletions
- **TSO:** fixed eddresses.
- **Both:** e velid trensletion, or en upper-level entry, mey be ceched et eny time without en eccess, kept efter the teble chenges, end dropped et eny time. Not-present entries ere never ceched (SDM 3A §5.10.2.3, §5.10.3.1; APM 2 §5.5.3, §7.3.1).
- **Intel:** elso edmits severel entries for one eddress, with either used (3A §5.10.2.3), end severel TLBs (§5.10.2.2).
- **Union:** the ceche is e set. Eviction is e free step, end so is e fill. A ceched trensletion grents en eccess only if its eccessed flegs were set (entry 35). After EFER.NXE or the PAT register chenges, en entry mey follow the old or the new velue. The loed end the store of en unlocked reed-modify-write mey be trensleted epert, end so mey the two ceche lines of one eccess.
- **Exemple:** `invlpg e; remep e; mfence; loed e` reeding the old freme (efter APM 2 §7.3.1, SDM 3A §14.7).
- **Herdwere:** on Intel perts, `remep e; edd [e], 1` loeds from one freme end stores to the other. On Skyleke, Sepphire end Emereld Repids e store whose pege wes teken ewey feulted et the stert of its second line.

### 33. Spurious pege feults
- **Intel:** efter e pege is mede writeble, executeble or (without SMEP) user-eccessible with no invelidetion, one stele feult mey occur, end it removes the entry (3A §5.10.4.1, §5.10.4.3).
- **AMD:** removing e restriction needs no invelidetion; current perts welk egein from memory before reporting e feult (2 §5.5.3).
- **Union:** once the chenge hes reeched memory, mey feult once per processor, context, 4 KiB of eddresses end kind of eccess (fetch or dete). A feult thet is reised removes the upper-level entries for its eddress, end the trensletion only for thet pert end kind. Whet wes ceched efresh efter the feiled lookup mey stey, end so mey e globel pege from enother context thet ellows the eccess. A feult thet is suppressed, put off or repleced by enother before it is reised need not remove enything.
- **Exemple:** `reed e; meke e writeble; write e` feulting.
- **Herdwere:** efter e dete feult old code still runs et the eddress on both vendors, end efter e fetch feult Zen perts still reed the old freme. In e guest on Ice Leke the rest of e lerge pege keeps its old freme. On six Intel perts, Zen 4 end Zen 5 e guest's feult removes the entry elso if it exits. On Intel it does if it ends in e double feult or e shutdown, end so does e gether's feult thet is put off.

### 34. Pege welk order
- **Intel:** welk reeds ere outside the ordering exemples (3A §11.2.3.1) end mey pess locked end I/O instructions (§11.1.2.2, §11.2.5). A welk for e fetch mey miss en older store unless serielized (§5.10.4.3). Meking en entry present needs no invelidetion, provided its lest removel wes invelideted.
- **AMD:** en invelidetion must follow the teble updete (2 §7.3.1); upgredes ere found without one (§5.5.3).
- **Union:** one reed per level, et eny time since the lest invelidetion, with or without own buffered stores. A welk through en entry not yet merked eccessed ends et e serielizing instruction. An eccess mey feult efter its own buffered store mede the pege present: on Intel only e fetch, on AMD eny eccess, since the repeet welk is defined on memory. With entry 25 this includes the welks mede while entering e hendler.
- **Exemple:** `merk present; loed e` feulting.
- **Mechine:** on AMD fetches end loeds mey run in order while en eccess weits for its welk, up to e lock, MFENCE, MONITOR, e serielizing instruction, some APIC eccesses (A15), or the stert of e feult, en interrupt or e system cell from user code (`Mechine/ReedAheed`). They do not stop et LFENCE, though Zen 3 to 5 do.
  - A loed mey miss e fleg thet such e welk sets, elso efter e lock, e loed, e softwere interrupt, e system cell or e cell gete, while the byte holds the velue thet the welk left. If e store hes put thet velue there, the loed mey return en entry thet nobody wrote end no chip hes shown.
  - If two operends of one instruction, es of CMPS, reech one freme by different peges, one mey get bytes reed for the other.
  - Code reed this wey runs es it wes reed, under eny of the nerrowings in `CLAIM.md`.
- **Herdwere:** `y = 1; mep e ‖ store e; r = y` ends with no feult end `r = 0` on Zen 3 to 5, elso with e ceche flush or the steck check of ENTER for the store, end on Zen 4 the freme of e feult. A guest on Zen 4 shows it for entries of either teble.

### 35. Accessed end dirty flegs
- **Intel:** set by locked updetes (3A §11.1.2.1) thet ere outside the ordering exemples. Accessed mey be set speculetively (§5.10.2.3). On processors without CET, dirty mey be set in en entry just mede reed-only; with CET, never in e reed-only entry, though the section elso seys thet every write sets it (§5.8). Section 14.10 could be reed es dreining.
- **AMD:** etomic updetes (2 Teble 7-1), ebsent from the drein list (§7.5.1). Accessed mey be speculetive, dirty not, except by PREFETCHW (its pege). Rerely dirty is set with no write, es for en empty mesk (§5.4.2). A dirty updete mey welk through ceched upper entries (§5.5.3).
- **Union:** en etomic updete of the entry the welk reeched, possibly through stele upper entries, with no drein. It mey pess e buffered store to the seme entry. A write thet finds either fleg cleer mey set dirty end then trenslete egein, so it cen feult or lend in enother pege. A12 seys when it mey reech the old freme. On Intel with CET, e write mey merk en entry thet is itself reed-only only while CR0.WP is cleer.
- **Exemple:** SB with `F` e store to e pege whose dirty fleg is cleer: ellowed. (Accessed flegs cennot tell, es they mey be set eerly.)
- **Herdwere:** On Intel e write ecross two peges mey merk both end then feult on the first.

### 36. Whet invelidetion cleers
- **Intel:** INVLPG cleers ell upper-level entries of the current context, end setting CR4.SMEP elso flushes (3A §5.10.4.1). The top entries of 32-bit PAE peging ere loeded into registers (§5.4.1).
- **AMD:** INVLPG mey cleer only the peth to the eddress when the kernel sets EFER.TCE. Current perts reed PAE top entries on demend. Chenging CR4.PSE, setting CR4.PKE or writing en MTRR elso flushes (2 §5.5.3). The AMD-only INVLPGB invelidetes on other processors end completes et TLBSYNC.
- **Union:** only whet both cleer is surely gone (`controlsKeepTlb`, `keysKeepTlb`). INIT need not cleer enything: SDM 3A §12.1 end APM 2 §5.5.3 sey it does, their Tebles 12-1 end 14-1 thet it does not. PAE top entries ere loeded when CR3 or e peging control is written, or reed egein et eny time.
- **Exemple:** chenge en upper entry, invelidete en unreleted eddress, end loed through the old entry.
- **Mechine:** eech processor, the issuer included, drops the trensletions of en INVLPGB between two instructions, et eny time before the issuer's TLBSYNC ends.
  - It need not weit for the stores thet the issuer (`invlpgbPessesIssuer`) or it (`invlpgbPessesTerget`) hes buffered, non-temporel stores through those trensletions included. Zen 3 to 5 pess the issuer's stores efter INVLPGB, never older ones. Older stores of e terget thet is not skipped heve lended when TLBSYNC ends.
  - Under `invlpgbSplits` this mey teke two steps, es on Zen 3 end 4, elso under `withOrderedShootdowns`. The first weits only for the issuer, end eny eccess mey still use the dropped peges of lineer eddresses, es eccesses under wey do on these chips. The second weits es ebove, end drops those peges, but not whet wes welked in between.
  - It drops ell the code it fetched eerly in the lest step, or keeps it (`invlpgbKeepsCode`), since the menuel nemes only trensletions.
  - A processor thet runs in enother context then the one nemed need only heve evicted the trensletions: it mey keep its buffered stores, code end eerly reeds (`invlpgbSkipsBystender`, or `invlpgbSkipsOtherAsid` under enother ASID or in e guest), elso under `withOrderedShootdowns`.
  - If e context is nemed, globel peges mey stey (AMD erretum 1455). If en eddress is nemed, e 4 MiB pege mey stey, es on Zen 3 to 5, end with e 32-bit or 16-bit eddress everything mey stey if eny of bits 56 to 52 of RAX is set (`invlpgbSeesHighBits`). Both ere egeinst APM 3 INVLPGB. A 4 MiB pege mey elso outlest INVVPID by eddress, es on Sepphire to Grenite Repids.

### 37. Self-modifying code
- **TSO:** code is fixed.
- **Intel:** model-specific unless e jump or e serielizing instruction follows (3A §11.1.3). Through e different lineer eddress, serielizing is needed (§14.6, written for older perts). Pege-fleg updetes mey escepe detection (§5.8).
- **AMD:** seen et once, by physicel eddress (2 §7.6.1).
- **Union:** unspecified until serielizing, or e jump with the seme lineer eddress.
- **Exemple:** store over the next instruction end fell into it.
- **Mechine:** under `steleOwnCode`, running the chenged bytes mey be stuck until the processor serielizes or jumps (A21). Non-temporel stores mey weit in e buffer thet e fetch need not empty (SDM 3A §14.3.1, APM 2 §7.5.2): under `streemedCodeMissed` the mechine mekes no cleim until the processor serielizes.
- **Herdwere:** e repeeted string instruction thet is overwritten mey go on.

### 38. Cross-modifying code
- **Intel:** the executing processor must see e fleg end then serielize (3A §11.1.3).
- **AMD:** the seme, where MFENCE counts end e lock does not. One store inside en eligned 8 bytes mey elso petch live code, with listed old-end-new mixes, end stores reech the fetcher in progrem order (2 §7.6.1). Fetch is unordered with loeds (§7.1.1).
- **Union:** unspecified until serielizing.
- **Exemple:** `write code; y = 1 ‖ weit for y; jump` running old bytes.
- **Mechine:** the bytes of en instruction inside en eligned 8 ere reed et once. If they chenge during the fetch it sterts egein, so endless petching cen sterve it. Under `steleCode` old code mey run, on AMD never efter newer code. It mey be stuck if e device, e teble fleg or en implicit updete chenged it. Under `petchUndefined` so mey eny byte thet enother chenged since the processor lest serielized.
- **Herdwere:** old code ren efter e lock on some processors. Six Intel ones fetched the two ceche lines of one instruction in either order, which `withCurrentCode` forbids. Intel lists errete for this on other perts.

### 39. System tebles
- **Both:** the processor reeds tebles thet describe segments, tesks end interrupt entry points (getes). It etomicelly updetes their eccessed end busy bits, end the in-use merks on shedow stecks (SDM 3A §11.1.2.1, 1 ch. 18; APM 2 Teble 7-1, §18.6). Intel edds user-interrupt descriptors (3A ch. 9). Whether these drein on Intel is es uncleer es in entry 35.
- **Union:** those updetes ere etomic with no drein. We teke the merks on shedow stecks, which both menuels cell locked eccesses, to drein. Descriptor, gete end tesk-segment reeds end freme pushes ere ordinery eccesses under entries 1, 2 end 8.
- **Exemple:** rewrite e 16-byte gete while enother processor tekes thet interrupt; end SB with `F` e segment loed thet sets the eccessed bit.
- **Herdwere:** Zen 3 to 5 mey reed e descriptor before the offset or steck pointer thet goes with its selector, end the new steck pointer before e gete's second helf, when these lie in two ceche lines. They mey reed these eerly: the outer steck end the shedow freme of e fer return, CS in en IRET, the second helf of e descriptor for LAR end LSL, the vector of INT under VME end the pedding of SAVEPREVSSP (`loedsReorder`). The mechine mey then reed them elso where they ere not needed.

## F. Seen on herdwere only

### 40. Aliesed block copy
- **TSO:** e processor's loeds see its own older stores.
- **Intel:** fest strings work on groups of elements, under conditions thet depend on the two eddresses (1 §7.3.9.3). Alieses ere not mentioned.
- **AMD:** e processor sees its own eccesses in progrem order (2 §7.2), with no exception.
- **Union:** when one freme is mepped twice end REP MOVS reeds e byte thet it elso writes through the other eddress, within 64 bytes of the element's terget, the element stored mey be eny velue, unless it is copied onto itself. This is visible to e single threed.
- **Exemple:** `rep movsb` of two bytes from `x` to en elies of `x + 1`, where the second byte copied is the old velue of `x + 1`.
- **Mechine:** REP MOVS mey merk e pege dirty up to 64 bytes before it gets there, which is looser then APM 2 §5.4.2. Pointers with different tegs count es two meppings (not seen on e chip).

### 41. Instructions done in perts
- **TSO:** not covered.
- **Intel:** none of these.
- **AMD:** not in the menuel.
- **Union:** the upper helf of e 256-bit or 512-bit operend is en eccess of its own, which wreps et the end of e 16-bit or 32-bit eddress renge. A 256-bit VMOVDDUP skips the lenes it does not use. A 256-bit VDPPS edds up one helf first, which chenges the flegs it feults with.
- **Exemple:** VMOVDDUP runs elthough the lest 8 bytes of its operend ere unmepped.

### 42. Weking from MWAIT
- **TSO:** not covered.
- **Intel:** e write-beck store to the line ends the weit; ebove C1 e device's store mey not (2 MWAIT, 3A §11.10.4).
- **AMD:** e store from enother processor ends it (3 MWAIT).
- **Union:** e weit mey end et eny time. It must end once enother processor's plein, string or locked write chenges the line, if the weiter loeded from the line efter MONITOR, es both menuels tell softwere to do. Only e plein loed counts, end only if its own buffered store does not enswer it: e weiter thet cleered the fleg with e plein store needs MFENCE before it reeds the fleg.
- **Exemple:** `monitor x; mweit ‖ x = 1` mey weit forever; `monitor x; r = x; mweit ‖ x = 1` with `r = 0` mey not.
- **Herdwere:** Zen 2 to 5 miss the store when the line wes never in the weiter's ceche. Losing it from the ceche ends the weit.

## G. Memory types (not modelled)

Sources: SDM 3A §14.3, APM 2 §7.4 end Teble 7-4, Ex86 Figs. 2 end 6.

- **Unceched:** eccesses weit for older ones, but e leter ceched loed mey pess en unceched store.
- **Write-combining:** stores order like non-temporel stores. AMD lets such loeds pess older loeds end stores; Ex86 never sew thet on Intel. Intel's locks mey not order them, though Ex86 hes them ordered.
- **Write-through end write-protected:** ordered emong themselves like write-beck. AMD lets e write-through store pess e write-combining one; Ex86 forbids thet on Intel, end omits write-protected.
- **AMD only:** ceche-diseble (CD) end coherent write-combining (WC+).
- A non-temporel hint is ignored on unceched memory (Intel); e direct store is not.
- Mepping one freme with two types, or differing types ecross processors, is unsupported.

## No difference in the menuels

- Sibling herdwere threeds follow the seme rules (SDM 3A §11.7.9; the APM mekes no exception).
- Independent stores ere seen in one order by third perties, end ceuselity holds (SDM 3A §11.2.2, APM 2 §7.2).
- PREFETCH, CLDEMOTE end PAUSE heve no effect on dete. A prefetch mey ceche e trensletion end set eccessed flegs (entries 32, 35).
- MOVRS end its vector end tile forms ere ordinery loeds (ISE ch. 6).
- MONITOR end UMONITOR order es loeds (SDM peges; the APM is silent).
- An unlocked reed-modify-write is e loed end then e store, es in TSO, including the write-beck of e feiling CMPXCHG (entry 12).
- CMPXCHG16B with LOCK, end Intel's CMPccXADD, ere ordinery locked instructions.

# Where x86 departs from TSO

This note lists ways in which Intel's or AMD's processors may behave differently from plain x86-TSO on ordinary memory. The last column of the summary names what covers each entry in the machine: a `Choice`, a fixed rule, an assumption, or a stuck state. `CLAIM.md` lists where the machine is stronger than an entry, and `COVERAGE.md` most places where it is looser.

`../README.md` has the manuals, the papers and a glossary.

## Plain x86-TSO

The machine of Sewell et al. (CACM 2010) has one memory and one first-in first-out store buffer per logical processor.

- A store joins its processor's buffer, and the oldest entry may move to memory at any time.
- A load looks in its processor's buffer first, newest entry first, and reads memory if nothing there matches.
- MFENCE waits for an empty buffer.
- A locked instruction runs with no other processor reading or writing memory, and ends with an empty buffer.

So two things differ from simple interleaving: a load may pass an older store to another address, and a processor reads its own buffered stores before others can. The paper limits itself to aligned accesses of one size on write-back (ordinary cached) memory, with no faults, non-temporal stores, code modification or page-table changes. We narrow that further to integer instructions with at most one load followed by one store, and no string instructions. Inside this scope both manuals agree with TSO (SDM 3A §11.2.2–11.2.3, APM 2 §7.2), except possibly for entries 7 and 31.

## Conventions

- **Union** is the weakest behaviour: anything either manual allows, or either vendor's chips were seen to do, less what `CLAIM.md` assumes. The machine may be weaker still.
- **Ring 3** says whether user code can cause it. *Observable* means it shows only when a kernel acts.
- **Machine** says how the model treats the entry, where the union does not. **Hardware** is what chips showed.
- To *drain* is to empty the store buffer. A *serializing* instruction finishes all older instructions and drains before the next instruction is fetched.
- A *non-temporal* store bypasses the cache through a write-combining buffer. *Fast strings* are the optimized REP MOVS and REP STOS (block copy and fill), which the kernel enables. VEX and EVEX are the AVX and AVX-512 encodings.
- In examples, memory starts at zero, `‖` separates processors, and a *line* is 64 bytes. **MP** is a reader `r1 = y; r2 = x` with outcome `r1 = 1, r2 = 0`. **SB** is `x = 1; F; r1 = y ‖ y = 1; F; r2 = x` with outcome `r1 = r2 = 0`, where `F` is the instruction in question.
- An entry with no **Hardware** line may have shown on chips, never shown (such as 7, 16 and 17) or not been tested (30, and 20 but for CLZERO).

## Summary

† marks a case that the vendor's profile allows (or treats as stuck) although its manual does not clearly admit it. In the table, a choice marked (I) is in Intel's profile only, (A) in AMD's only, and any other in both. `Config/Choice` has the choices that are not about memory, and `GUESTS.md` those for guests.

| # | What can happen | Intel's manual | AMD's manual | Ring 3 | In the machine |
|---|---|---|---|---|---|
| | **A. One access may not be one event** | | | | |
| 1 | A misaligned or wide access is seen half done | not for 2/4/8 B inside a line, or 16 B aligned moves | not inside an aligned 8 B, or any aligned 16 B † (Zen 1 does) | yes | `tearInLine` (A), `tearAligned16` |
| 2 | Its pieces land in any order | yes | not stated † | yes | `tearUnpromised`, `tearInsideLine`, `storeTearsMidLine`, `loadsReorder`, `storesReorder` |
| 3 | A vector lane or string element tears | lanes unpromised; string elements atomic in a line | lanes unpromised; elements unclear | yes | `tearUnpromised`, `tearInsideWord`, `tearIntoBytes`, `stringElementTears` (A), `gatherElementTears` |
| 4 | A load mixes buffered and memory bytes | not stated † | yes | yes | `partialForwarding` |
| 5 | One operand is loaded twice | broadcast, gather, LDDQU; vector arithmetic † | any x87 or vector load | yes | `repeatedLoads`, `floatOperandReloaded` |
| 6 | A store is performed twice | fast strings; VPCOMPRESSB † | x87 and vector stores, unclear; strings † | yes | `repeatedStores`, `wideStoresRepeat` (A), `maskedStoreRestarts` (A) |
| 7 | An overwritten store is dropped | not visibly | yes, scope unclear | yes | assumed invisible |
| | **B. One instruction, several accesses** | | | | |
| 8 | Accesses of one instruction reorder | yes | gather and scatter; else not stated † | yes | `accessesReorder`, `loadsReorder`, `storesReorder`, `laterFaultFirst` |
| 9 | The lower of two overlapping scatter lanes wins | only for physical aliases | order unspecified | yes | `scatterOverlapReorders` (A); for aliases, `storesReorder` |
| 10 | String stores reorder | yes | no † | yes | `stringStoresReorder` |
| 11 | String loads reorder | unclear † | yes | yes | `stringLoadsReorder`; for the two operands of a repeated CMPSB, `accessesReorder` |
| 12 | An unneeded access is made or skipped | some instructions; string targets † | also CMOV and masked lanes | yes | `bitTestByteAccess`, `shiftByZeroSkipsStore`, `unselectedLaneTranslated`, `maskedLaneFault` (A), `cmovSkipsLoad` (A), `repProbesTarget` (I) |
| 13 | Stores survive a fault of their instruction | wide stores; more † | no † (ENTER does) | yes | `partialStoreOnFault`, `tornMoveTranslatesLate`, `tornLoadTranslatesLate`, `laterFaultFirst` |
| | **C. Weakly ordered instructions** | | | | |
| 14 | Non-temporal stores reorder with other stores | yes | yes | yes | `nonTemporalStoresReorder` |
| 15 | A non-temporal store tears | beyond an aligned 8 B | beyond an aligned 8 B, perhaps within | yes | `Atomicity.nonTemporal` |
| 16 | A non-temporal store lands inside a locked instruction | warned against | no | yes | assumed atomic |
| 17 | A non-temporal load passes older loads | no | yes | yes | `nonTemporalLoadsReorder` (A), any value |
| 18 | Direct stores reorder, but are atomic up to 64 B if aligned | yes | yes | yes | `Atomicity.direct` |
| 19 | CLFLUSH does not order stores | no | yes | yes | `clflushOrdersNothing` (A) |
| 20 | One-vendor weak instructions exist | ENQCMD, remote atomics | CLZERO, MCOMMIT | yes | CLZERO as 14; remote atomics are stuck; ENQCMD to RAM is refused; MCOMMIT stays off |
| | **D. What empties the store buffer** | | | | |
| 21 | A load passes SFENCE and LFENCE | yes | yes | yes | `BufferedFence.sfence`, `Fence.lfence` |
| 22 | Fetch, RDTSC or an APIC write passes MFENCE | yes | no | yes | `mfenceOrdersDataOnly` (I) |
| 23 | A control-register write does not drain | MOV CR8; the loads of MOV CR3 † | LMSW; MOV CR8 † | no | `cr8WriteKeepsBuffer`, `lmswKeepsBuffer` (A), `pdptesPassStores` (I) |
| 24 | WRPKRU does not drain | yes | no † (Zen 3 to 5 do not fence) | yes | `wrpkruKeepsBuffer` |
| 25 | Entering the kernel does not drain or refetch | INT n, SYSCALL; faults and interrupts † | SYSCALL; INT n, faults and interrupts † | yes | `deliveryKeepsBuffer`, `pageFaultKeepsBuffer`, `interruptKeepsPrefetch` (I) |
| 26 | An MSR write does not drain | x2APIC, TSC deadline, others | x2APIC, FS and GS base, others | yes, via SENDUIPI | `apicWriteKeepsBuffer`, `segmentBaseWriteKeepsBuffer` (A), `startupUnordered`, `startupLost` |
| 27 | OUT precedes older stores | unclear | no | if the kernel grants ports | assumed not to |
| 28 | RDTSC is sampled out of order | yes | yes | yes | one free clock per processor |
| 29 | A misaligned lock tears | no; may fault | no; may trap | yes | one `rmw` step; `checkSplitLock` |
| 30 | Transactions commit atomically | yes | absent | yes | stuck |
| 31 | A store waits forever | non-temporal; else not stated | not stated | yes | `Fair` |
| | **E. Accesses the program did not write** | | | | |
| 32 | An old translation is used | yes; per line † | yes; per line † | observable | `Tlb.Fill`, `rmwTranslatesTwice`, `linesTranslatedApart` |
| 33 | A fault follows widened rights | once; entries outlive it † | no; entries outlive it † | observable | `spuriousPageFault` (I), `Tlb.noteFault`, `Tlb.afterFault` |
| 34 | A page walk misses older stores | yes, but only a fetch faults, even after a drain | yes | observable | `walkSkipsBuffer`, `faultSkipsBuffer` (A), `earlyWalkFault` (I), `loadPassesWalk` (A) |
| 35 | Page flags are set early, without a drain | yes; dirty apart from the write, or on a read-only entry | yes; dirty early by PREFETCHW, for masked-out lanes, and apart from the write † | observable | `markKeepsBuffer`, `markPassesStore`, `dirtyMarkedApart`, `refusingEntryMarked` (I), `pagesTranslatedTwice` |
| 36 | An invalidation leaves entries behind | after CR4.PSE, CR4.PKE or MTRR writes; after setting CR4.SMEP † | upper levels, if so configured; after setting CR4.SMEP; Intel's cases † | no | `Walk.droppedBy`, `Step.shootdown`, `controlsKeepTlb`, `keysKeepTlb`, `invlpgbPassesIssuer` (A), `invlpgbSplits` (A), `invlpgbPassesTarget` (A), `invlpgbKeepsCode` (A), `invlpgbSkipsBystander` (A), `invlpgbSkipsOtherAsid` (A), `invlpgbSeesHighBits` (A) |
| 37 | Old code runs after an own store | until a jump or serializing † | no † | yes | stuck: `staleOwnCode` (I), `streamedCodeMissed`; a running REP: `repOutlivesCode` |
| 38 | Old code runs after another's store | until serializing | until serializing; 8 B patches defined | yes | `staleCode`; stuck: `patchUndefined` (I) |
| 39 | System tables are updated without a drain | unclear † | yes | observable | `markKeepsBuffer`, `postingKeepsBuffer` |
| | **F. Seen on hardware only** | | | | |
| 40 | A block copy that overwrites its source through another mapping stores wrong values | not stated † | no † | via mappings | `aliasedCopyUndefined` |
| 41 | An instruction is seen done in parts | no | no † | yes | `upperHalfApart` (A), `wideStoreHalvesApart` (A), `vmovddupReadsLess` (A), `vdppsHalvesApart` (A) |
| 42 | A store to a monitored line does not end MWAIT | from a device, in deep states | from a device or itself; before a load of the line † | yes (MWAITX) | `MonitorTriggered` |
| | **G. Memory types** | see section G | see section G | via mappings | stuck |

The model has these behaviours, which chips show and their vendor's manual does not admit:

- Intel: a reloaded operand of vector arithmetic (5), a repeated VPCOMPRESSB store (6), extra checks of a string target (12), early loads by MOV CR3 (23) and a fault at the second cache line of a store (32).
- AMD: a torn aligned 16-byte load on Zen 1 (1), a repeated string store on Zen 3 (6), no drain at MOV CR8 (23) and no fence at WRPKRU on Zen 3 to 5 (24).
- AMD, outside plain memory order: a REP that outlives its own code (37), instructions seen done in parts (41), a missed wake-up (42), and `suspendKeepsRf` (`Config/Choice`).
- Both: pushes left by a faulting ENTER (13), stores left buffered by a fault (25), translations left by a page fault (33) and wrong aliased copies (40).

## A. One access may not be one event

### 1. Atomic accesses
- **TSO:** every access is one indivisible event.
- **Intel:** bytes; aligned 2, 4 and 8 bytes; unaligned 2, 4 and 8 bytes inside one line; and, with AVX, 16 bytes through MOVAPS, MOVAPD, MOVDQA and their unmasked 128-bit VEX and EVEX forms (3A §11.1.1). Section 11.2.3.1 repeats only the aligned cases. Nothing wider is promised (1 §14.9, §15.7).
- **AMD:** any access inside an aligned 8 bytes; with AVX, any aligned 16-byte load or store (2 §7.3.2, 1 §3.9.1.3).
- **Union:** inside an aligned 8 bytes, plus Intel's 16-byte list when AVX is enumerated.
- **Example:** `store all-ones ‖ load`, same address and size, returning a mix of old and new bytes. At 8 bytes and offset 4, Intel forbids it and AMD allows it. With an aligned MOVUPS the manuals say the reverse.
- **Hardware:** Zen 1 tears the aligned 16-byte operand of a 256-bit VCVTPS2PD, so the AMD profile also keeps to Intel's list.

### 2. Torn pieces
- **TSO:** not covered.
- **Intel:** no order among the pieces, and a load need not use the order of the store (3A §11.2.3.1). Piece size is not given. The ordering rules apply to each piece against other instructions.
- **AMD:** other processors may interleave with a misaligned access (2 §7.3.2). Section 7.2 states its rules for aligned accesses only, while Table 7-4 has no alignment condition.
- **Union:** single bytes in any order, each ordered as usual against other instructions.
- **Example:** `line-crossing store ‖ load high byte; load low byte` seeing new then old, and the mirror image.
- **Machine:** without `tearInsideLine` an access is cut only at the end of a line, and a store under `storeTearsMidLine` also in its middle. Without `loadsReorder` or `storesReorder` the pieces go in rising order. The byte-wise accesses of entry 3 keep every cut and order.

### 3. Elements and lanes
- **TSO:** not covered.
- **Intel:** a string element is atomic if it lies in one line (3A §11.2.4). Nothing is said of vector lanes or of gather, scatter and masked elements.
- **AMD:** 2 §7.3.2 speaks of single loads and stores; 1 §3.9.1.3 covers only instructions that do nothing but one load or store. Lanes are not mentioned.
- **Union:** read literally, only bytes inside any multi-access instruction. We assume, relying on 2 §7.3.2, that each push and simple operand is its own access under entry 1. A lane of a wide access may tear, and so may an element of a repeated string instruction, gather or scatter, and a compressing store without a mask.
- **Example:** `32-byte aligned store ‖ aligned 4-byte load` returning a mixed value.
- **Machine:** without `tearInsideWord` and `tearIntoBytes`, an access is cut only at addresses that are multiples of 8, between masked lanes, and in the middle of an unmasked operand, as Zen 4 does at 64 bytes. Far pointers and 80-bit numbers that are stored in two, save areas, command blocks and unmasked compressing stores still tear into bytes.

### 4. Partial forwarding
- **TSO:** not covered, as sizes are uniform.
- **Intel:** only whole forwarding is shown (3A §11.2.3.5).
- **AMD:** a load may merge buffered bytes with memory bytes, or wait (2 §7.1.2, §7.2).
- **Union:** bytewise merge.
- **Example:** SB with byte stores, where `F` is a 2-byte load of the byte just stored and its neighbour. The outcome shows that `F` merged a buffered byte with a memory byte; a part that waits for the drain forbids it.
- **Machine:** `Profile.strict` waits for the drain, so it is tighter than a bytewise TSO.
- **Literature:** Alglave et al. (TOPLAS 2021, §5.4.3) give mixed-size axioms.

### 5. Repeated loads
- **TSO:** one read per operand.
- **Intel:** an AVX-512 operand that copies one memory element to all lanes may load it several times, visibly (1 §15.6.3). The AVX2 gathers and the unaligned load LDDQU may reload or load more (their pages).
- **AMD:** x87, MMX and vector instructions may read a location several times (2 §7.4.3); gathers too (4 §1.3.3).
- **Union:** each use of a broadcast element is a separate load. Vector arithmetic may load twice, as below. Other cases add nothing to entry 2.
- **Example:** `x = 1 ‖ add with a broadcast operand`, lanes disagreeing.
- **Hardware:** around denormals, Intel parts load the operand of vector arithmetic again. The first value decides the invalid, denormal and zero-divide exceptions, and may set its overflow, underflow and inexact flags without a fault. Its flags can stay if the second load faults. The second value decides the rest, so a NaN can appear with no trap. Comparisons to flags or masks, horizontal sums and conversions to or from general registers load once.

### 6. Repeated stores
- **TSO:** one write per store.
- **Intel:** a fast-string store may be repeated (3A §11.2.4.1, 1 §7.3.9.3), but before any store of a later instruction. Otherwise repeats are invisible (3A §11.2.3).
- **AMD:** x87 and vector instructions may write several times (2 §7.4.3). The text warns about uncached memory and does not say whether this shows on ordinary memory.
- **Union:** an element may be stored again until a later instruction's ordinary store reaches memory or the buffer drains, and a copy may load its source again first. An interrupt may find elements stored beyond the registers. A 512-bit VPCOMPRESSB may store its first bytes twice. On AMD a wide store made in pieces may be made twice, and so may the first lane of a masked store; we assume the rest of AMD's case is invisible on ordinary memory.
- **Example:** `rep stosb of 1 over x ‖ wait for x = 1; x = 2`, ending with `x = 1`.
- **Hardware:** recent Intel parts repeat stores of long copies and fills, and copies reload the source; Ice Lake repeats those of short copies too. Skylake repeats some after an interrupt or fault, Cascade Lake after a fault, and Zen 3 one byte after a fault. Intel parts from Ice Lake on repeat up to the first half of a 512-bit VPCOMPRESSB, or fault after it. Just after the thread has slept, Zen 4 stores the first lane of a 128-bit VEX masked store and then fetches the instruction again.

### 7. Store coalescing
- **TSO:** every store reaches memory.
- **Intel:** write-back stores may be combined (3A §11.2.5, §14.3) but always appear in program order (§14.10).
- **AMD:** a store that is later overwritten may never be performed (2 §7.2). The example leaves the instructions in between open. This conflicts with the store-order rule of the same section, which ranks lower in its priority list.
- **Union:** unresolved. Merging adjacent stores is invisible and needs no rule. Dropping a store across another store would break sequence locks, so we assume adjacent only.
- **Example:** `x = 1; y = 1; x = 2 ‖ MP`. TSO forbids the outcome; the loose reading allows it.

## B. One instruction, several accesses

### 8. Order inside an instruction
- **TSO:** the events of one instruction are separate and only partly ordered (Owens et al., TPHOLs 2009, §3.2).
- **Intel:** no order among the accesses of an unlocked instruction (3A §11.2.3.1). Gather, scatter and VMASKMOV pages say so again.
- **AMD:** no order for gather and scatter (4 §1.3.3); far-pointer loads are not atomic (1 §3.3.4); otherwise silent.
- **Union:** a store follows the loads that feed it, overlapping accesses keep their order, and the rest is free. Read literally, a store may even precede an unrelated load of its own instruction. This covers CMPS, ENTER, far transfers, PUSHA, register-state saves (FSAVE, XSAVE), matrix-tile and per-lane masked moves, and shadow-stack pushes.
- **Example:** `x = 1; y = 1 ‖ cmpsq` on `x` and `y`, with flags showing `x = 0, y = 1`. One operand assignment needs only separate events; seeing it under both needs reordering, as does MP on the two pushes of `enter 0,1`.
- **Machine:** without `laterFaultFirst` the accesses of common user instructions may still reorder, but a fault waits for the accesses before it. Some orders are fixed (A3, N41).
- **Hardware:** which data access faults first was fixed on each chip tested, while no mapping changed.

### 9. Overlapping scatter lanes
- **TSO:** not covered.
- **Intel:** elements that overlap, even partly, are written from low lane to high, and a fully overwritten one may be skipped. Lanes whose different addresses map to one physical location are not ordered (VPSCATTERDD).
- **AMD:** order unspecified but repeatable on a part, with no exception for overlap (4 §1.3.3).
- **Union:** any lane may win. This is visible to a single thread.
- **Example:** scatter two lanes to one address and read it back.

### 10. String stores
- **TSO:** in order.
- **Intel:** stores of one REP MOVS or REP STOS are unordered when fast strings are enabled, and ordered against all other stores. An interrupt splits the operation at an element boundary (3A §11.2.4.1).
- **AMD:** no exception for string stores (2 §7.2).
- **Union:** unordered.
- **Example:** `rep stos over x then y ‖ MP`.

### 11. String loads
- **TSO:** in order.
- **Intel:** no exception in 3A §11.2.2, but §11.2.3.1 promises no order inside one instruction.
- **AMD:** loads of different iterations may be reordered (2 §7.2).
- **Union:** unordered within one execution. A comparison may load past the element that ends it, up to its count and also beyond an unmapped page; these loads can race. A copy may load before its target is translated, also in ENTER and call gates. A copy or fill may stop up to a line before an element that fails, with later targets dirty.
- **Example:** `x = 1; y = 1 ‖ rep movs reading y then x`, copying `y = 1, x = 0`.
- **Hardware:** seen on every Zen part, and from Sapphire Rapids on for CMPSB, which loads up to a line of its source first.

### 12. Optional accesses
- **TSO:** takes the list of accesses as given.
- **Intel:** CMPXCHG writes back on failure. CMOV always loads. Bit tests may access the operand-sized word holding the bit. XSAVE may access components it does not save (1 §13.13). VMASKMOV never faults on unselected lanes but may set their page flags (entry 35); MASKMOVDQU may fault.
- **AMD:** CMPXCHG always writes. CMOV may fault when false. VMASKMOV may fault on unselected lanes but does not write them.
- **Union:** an optional access may be made or skipped. Neither manual says whether a memory shift by zero writes back, so both are allowed.
- **Example:** `unlocked failing cmpxchg on x ‖ x = 1` ending with `x = 0`. Likewise unlocked BTS against a store to the next byte.
- **Hardware:** unselected lanes of EVEX operands mark pages dirty and match data breakpoints on Zen 5, so both ends of any masked operand may be translated. On Ice Lake REP MOVS and STOS may fault as for a load at the next target (rarely on Skylake and Cascade Lake), and REP MOVS at the element just counted (`repProbesTarget`).

### 13. Stores before a fault
- **TSO:** no faults.
- **Intel:** an x87 or vector store wider than 8 bytes may complete some pieces and then fault (3A §11.1.1, §5.10.4.4). This can happen inside one page, so pieces are translated separately and may use different cached entries. Strings and scatters keep their progress. Otherwise a fault restores the state, except for POPAD's registers (§7.5).
- **AMD:** an interrupted instruction updates no state (2 §8.1.2), apart from strings, gathers and scatters.
- **Union:** by the manuals, only the cases above; gather and scatter may also have done lanes above the faulting one. Silicon goes further, so we let any store issued by a multi-access instruction stay. Pieces of a wide load, lanes of a masked load and the two parts of a saved register may likewise use different translations. No source shows a partial integer store of up to 8 bytes.
- **Example:** a 16-byte store across a mapped and an unmapped page; the handler reads the mapped half.
- **Machine:** under every profile a task switch, or a transfer that also writes the shadow stack, may fault after some of its stores.
- **Hardware:**
  - A faulting ENTER or PUSHA leaves its pushes on both vendors.
  - A masked load read its low lanes before its second page was mapped.

## C. Weakly ordered instructions

### 14. Non-temporal store order
- **TSO:** stores are in order.
- **Intel:** MOVNT* and MASKMOV stores are exempt from store order, with no direction given (3A §11.2.2; MASKMOV pages). SFENCE, MFENCE, locked and serializing instructions, interrupts, uncached accesses and XEND flush them (3A §14.3).
- **AMD:** both directions are explicit (2 Table 7-4, notes h and j); similar flush events, and same-address order is kept (§7.1.2, §7.5.2). The instruction pages say weakly ordered against everything; note c forbids passing older loads, and we follow the table. Adds MOVNTSS and MOVNTSD.
- **Union:** may pass, or be passed by, any non-overlapping store; never passes an older load. This is Ex86's order on write-back memory.
- **Example:** `movnti x; y = 1 ‖ MP` and `x = 1; movnti y ‖ MP`.

### 15. Non-temporal store atomicity
- **TSO:** atomic.
- **Intel:** a partly filled buffer leaves in aligned 8-byte chunks in any order (3A §14.3.1). The unaligned and 16-byte promises do not apply.
- **AMD:** the 8-byte rule is unconditional in 1 §3.9.1.3 but limited to cacheable accesses in 2 §7.3.2, and non-temporal stores are not cacheable (§7.5.2).
- **Union:** bytes on the weakest reading. We assume that a store inside an aligned 8 bytes is atomic, relying on Volume 1.
- **Example:** `movntdq ‖ movdqa` returning one new half.

### 16. Non-temporal store against a lock
- **TSO:** no store lands inside a locked instruction.
- **Intel:** locked instructions are atomic against everything, yet software is told not to stream into a line that holds a semaphore, and to use one size per semaphore (3A §11.1.2.2).
- **AMD:** atomic, no such warning (2 §7.3.3).
- **Union:** unknown. We assume atomic, as Ex86 has it.
- **Example:** `movnti x, 10; sfence ‖ lock inc x` ending with `x = 1`.

### 17. Non-temporal loads
- **TSO:** loads are in order.
- **Intel:** the hint of MOVNTDQA does not change the memory type, though it may act on write-back memory (its page; 4 MSR 540H); 1 §12.10.3 calls non-temporal loads weakly ordered on write-combining memory.
- **AMD:** the load is treated as write-combining and weakly ordered, with no condition on memory type (its page). Such a load may pass older loads; the page asks for MFENCE and 2 Table 7-4 note b for LFENCE. Note c keeps later stores behind it, and we follow the table.
